(** * Reduction from 3SAT

    [reduce f] builds a chart that can be APed iff [f] is satisfiable.

    Layout (following [Minimal]): time is split into batches of
    [batch_len] timesteps, and separator slides force one core loop per
    batch.  Each variable gets a selection window; each clause gets a
    clause window after every selection has finished.

    Every TODO below is a placeholder that compiles; fill them in, then
    use [check] at the bottom to test honest play on small formulas. *)

From Stdlib Require Import List Arith Bool Lia.
From NPSlides Require Import Sensor Slide Shapes Chart AP Build Autoplay SAT.
Import ListNotations.

(** ** Layout *)

Definition batch_len : nat := 100.

Definition batch_start (b : nat) : time := batch_len * b.

(** Variables are [0 .. num_vars f - 1]. *)
Definition num_vars (f : cnf) : nat :=
  S (fold_left Nat.max
       (flat_map (map (fun l => match l with Pos v | Neg v => v end)) f) 0).

Definition num_clauses (f : cnf) : nat := length f.

(** First batch of variable [v]'s selection window. *)
Definition var_batch (f : cnf) (v : var) : nat := v * 2 + 1.

(** First batch of clause [j]'s window. *)
Definition clause_batch (f : cnf) (j : nat) : nat := 2 * num_vars f + 2 + 2*j.

(** Number of batches the chart spans; separators cover all of them. *)
Definition num_batches (f : cnf) : nat := 2 * num_vars f + 2 * num_clauses f + 3.

(** ** Gadgets *)

(** Batch manager: [loop * n] from time 1 to [batch_start n], plus a
    touch on [A4] one timestep before it ends.

    A separator cannot skip its own final [A4], but longer separators
    can, by touching [A5].  Without the extra touch the player could
    "park" separator [n] on its final [A4] and run the others a loop
    ahead.  With it, a parked separator [n] would complete at
    [batch_start n - 1], too early.  The touch also forces the
    separators to be no further than [B6] in loop [n] at that time:
    from [C] or [B4] it would complete separator [n] early too. *)
Definition separators (f : cnf) : chart :=
  flat_map (fun n => [slide_of 1 (batch_start n) P4 (rep n loop);
                      touch_at (batch_start n - 1) A4])
           (seq 1 (num_batches f)).

(** Start of a literal's slide, by polarity: 1-4 for [Pos], 1^4 for
    [Neg].  Their second steps ([B2] / [A2]) are what 2v7 chooses
    between. *)
Definition literal_prefix (l : literal) : list (kind * pos) :=
  match l with
  | Pos _ => [(Straight, P4)]
  | Neg _ => [(EdgeCW, P4)]
  end.

(** End of a literal's slide, by its position [i] in the clause; the
    last step is the sensor the clause slide 8-2 offers for that
    position. *)
Definition literal_tail (i : nat) : list (kind * pos) :=
  match i with
  | 0 => [(EdgeCW, P8)]                   (** 4<8,    uses A8 *)
  | 1 => [(EdgeCW, P6); (Straight, P1)]   (** 4^6-1,  uses A1 *)
  | _ => [(EdgeCW, P7); (InnerCW, P3)]    (** 4^7q3,  uses B1 *)
  end.

(** The slide for literal [l] at position [i] of clause [j]. *)
Definition occurrence (f : cnf) (j i : nat) (l : literal) : note :=
  let var := match l with
    | Pos v => v
    | Neg v => v
  end in
  let vb := var_batch f var in
  let cb := clause_batch f j in
  let loop_count := cb - vb in
  let t_start := vb * batch_len + 10 in
  (* A true literal reaches its tail one batch after the clause. *)
  let t_end := (cb + 1) * batch_len + 50 in
  slide_of t_start t_end P1 (literal_prefix l ++ rep loop_count loop ++ literal_tail i).

Fixpoint touch_seq (start_time : nat) (ss : list sensor) : chart :=
  match ss with
  | [] => []
  | s :: ss' => (touch_at start_time s) :: touch_seq (S start_time) ss'
  end.

(** Variable [v]'s selection: 2v7, then touches that move the chosen
    literals' slides into the loop, then a flush for the rest.

    The [A5; A6; B6] after entering the loop keeps the new slides in
    step with the separators.  Without it, the player can advance the
    separators part-way through a loop before the [A4] at [b+40]; the
    chosen literals then enter behind and lose a whole loop, becoming
    "late" like the other polarity (see [desync_attack] below).

    The separators are at most at [B6] when the literals enter (the [A4]
    at [b+40] would complete a separator from [C] or [B4]), and still at
    most at [B6] at [b+99] (see [separators]), so after [B6] at [b+43]
    both are exactly at [B6].  Do not add [C]: it would push honest
    separators past [B6] before [b+99]. *)
Definition selection (f : cnf) (v : var) : chart :=
  let b := batch_len * (var_batch f v) in
  [slide_of (b+20) (b+30) P2 [(Center, P7)]; touch_at (b+40) A4]
  ++ touch_seq (b+41) [A5; A6; B6]
  ++ touch_seq (b+140) [A2; B2; A4].

(** Clause [j]'s gadget: touch notes moving active literal tails into
    place, the 8-2 slide, and the follow-up touch(es). *)
Definition clause_gadget (f : cnf) (j : nat) (c : clause) : chart :=
  let b := batch_len * clause_batch f j in
  (touch_seq (b+10) [A4; A5; A6; A7; B7; B8])
  ++ [slide_of (b+20) (b+30) P8 [(Straight, P2)]; touch_at (b+40) A3].

(** ** The reduction *)

Definition enumerate {X} (l : list X) : list (nat * X) :=
  combine (seq 0 (length l)) l.

Definition occurrences (f : cnf) : chart :=
  flat_map (fun '(j, c) => map (fun '(i, l) => occurrence f j i l) (enumerate c))
           (enumerate f).

Definition reduce (f : cnf) : chart :=
  separators f
  ++ occurrences f
  ++ flat_map (selection f) (seq 0 (num_vars f))
  ++ flat_map (fun '(j, c) => clause_gadget f j c) (enumerate f).

(** ** Correctness *)

Definition var_choice (f : cnf) (a : assignment) (v : nat) : list (time * list sensor) :=
  let b := batch_len * (var_batch f v) in
  [
    (b + 21, [if a v then A2 else B2]);
    (b + 22, [C])
  ].

Definition clause_choice (f : cnf) (a : assignment) (c : nat * clause) : time * list sensor :=
  let (n, c) := c in
  let eval := fun x => option_rect (fun _ => bool) (lit_eval a) false (nth_error c x) in
  let b := batch_len * (clause_batch f n) in (b+25, [
    if eval 0 then A8 else if eval 1 then A1 else B1
  ]).

(** The player's choices for assignment [a]: the 2v7 answer for each
    variable, and for each clause the sensor of a true literal. *)
Definition honest_choices (f : cnf) (a : assignment) : list (time * list sensor) :=
  flat_map (var_choice f a) (seq 0 (num_vars f))
  ++ map (clause_choice f a) (enumerate f).

(** *** Honest play in closed form

    Under honest play every touch happens at a fixed offset in a fixed
    batch, so the input [autoplay] produces can be written out gadget by
    gadget.  No two gadgets touch at the same time.

    What each slide-end touches follows from where the slide is:
    - Separators move in step with each other and with every looping
      literal, so all of them are at the same point of the loop.
    - Early (false) literals are at the last step of their tail from the
      clause's touches on.  Late (true) literals are one loop behind, so
      they finish their whole tail at the end; an [A6] or [B8] from an
      earlier late literal in the same clause moves them along first. *)

(** Touches at the end of separator [n], by where the separators are
    after batch [n - 1]:
    - a selection batch leaves them at [B6] (after [A5; A6; B6]);
    - a clause batch leaves them at [A6] (after [A4; A5; A6]), and so does
      the batch after it, where the clause's true literals touch [A6];
    - any other batch leaves them at the start of the loop.  (In batch
      0, the [A4] at 99 clears the first step.) *)
Definition separator_finish (f : cnf) (n : nat) : list sensor :=
  let k := n - 1 in
  if Nat.odd k && (k <? 2 * num_vars f) then [B4; A4]
  else if (2 * num_vars f + 2 <=? k) && (k <? 2 * num_vars f + 2 * num_clauses f + 2)
  then [C; A4]
  else [A6; C; A4].

Definition separator_events (f : cnf) (n : nat) : list (time * list sensor) :=
  [(batch_start n - 1, [A4]); (batch_start n, separator_finish f n)].

(** Variable [v]: the choice, the end of 2v7, the forced touches, and the
    flush. *)
Definition var_events (f : cnf) (a : assignment) (v : var) : list (time * list sensor) :=
  let b := batch_len * (var_batch f v) in
  var_choice f a v
  ++ [(b+30, [A7]); (b+40, [A4]); (b+41, [A5]); (b+42, [A6]); (b+43, [B6]);
      (b+140, [A2]); (b+141, [B2]); (b+142, [A4])].

(** Touches finishing the three literal slides of a satisfied clause, in
    chart order.  The remaining steps of each are:
    - position 0: early [A8]; late [A5; A6; A7; A8];
    - position 1: early [A1]; late [A5; A6; B7; B8; A1], or
      [B7; B8; A1] after an earlier [A6];
    - position 2: early [B1; B2; A3]; late [A5; A6; A7; B8; B1; B2; A3],
      or [A7; B8; ...] after an earlier [A6], or [B1; B2; A3] after an
      earlier [A6; B8] (from a late position 1). *)
Definition clause_finish (a : assignment) (c : clause) : list sensor :=
  match map (lit_eval a) c with
  | [l0; l1; l2] =>
      (if l0 then [A6; A8] else [A8])
      ++ (if l1 then (if l0 then [B8; A1] else [A6; B8; A1]) else [A1])
      ++ (if l2 && negb l1
          then (if l0 then [B8; B2; A3] else [A6; B8; B2; A3])
          else [B2; A3])
  | _ => []
  end.

(** Clause [j]: the touches moving early tails into place, the choice,
    the end of 8-2, the [A3], and the literals finishing a batch later. *)
Definition clause_events (f : cnf) (a : assignment) (jc : nat * clause)
    : list (time * list sensor) :=
  let (j, c) := jc in
  let b := batch_len * clause_batch f j in
  [(b+10, [A4]); (b+11, [A5]); (b+12, [A6]); (b+13, [A7]); (b+14, [B7]); (b+15, [B8]);
   clause_choice f a jc; (b+30, [A2]); (b+40, [A3]); (b+150, clause_finish a c)].

Definition honest_events (f : cnf) (a : assignment) : list (time * list sensor) :=
  flat_map (separator_events f) (seq 1 (num_batches f))
  ++ flat_map (var_events f a) (seq 0 (num_vars f))
  ++ flat_map (clause_events f a) (enumerate f).

Definition honest_autoplay (f : cnf) (a : assignment) : input :=
  choices_of (honest_events f a).

Lemma honest_autoplay_correct :
  forall f a t, is_3cnf f -> cnf_eval a f = true ->
  (autoplay (reduce f) (choices_of (honest_choices f a))) t = (honest_autoplay f a) t.
Abort.

Lemma touch_ok_app :
  forall t c1 c2,
    touch_ok t (choices_of (c1 ++ c2)) <-> touch_ok t (choices_of c1) \/ touch_ok t (choices_of c2).
Proof.
  intros.
  unfold touch_ok, choices_of.
  rewrite flat_map_app, in_app_iff.
  reflexivity.
Qed.

Lemma touch_ok_flat_map :
  forall T t (f : T -> _) (l : list T),
    touch_ok t (choices_of (flat_map f l)) <-> Exists (fun x => touch_ok t (choices_of (f x))) l.
Proof.
  intros.
  induction l as [| x xs IHx]; simpl.
  - split; intros.
    + contradiction H.
    + inversion H.
  - rewrite touch_ok_app, Exists_cons, IHx.
    reflexivity.
Qed.

Lemma touch_ok_in_choices :
  forall t s l1 l2, touch_ok (mkTouch t s) (choices_of (l1 ++ [(t, [s])] ++ l2)).
Proof.
  intros. repeat rewrite touch_ok_app. right. left.
  unfold touch_ok, touch_sensor, touch_time. simpl.
  rewrite Nat.eqb_refl. simpl. left. reflexivity.
Qed.

Lemma progress_end_independent :
  forall s e1 e2 p i t, progress (mkSlide s e1 p) i t = progress (mkSlide s e2 p) i t.
Proof.
  intros.
  induction t.
  - reflexivity.
  - simpl. rewrite IHt. reflexivity.
Qed.

Lemma advance_inflate :
  forall p k s, advance p k s >= k.
Proof.
  intros. unfold advance.
  repeat match goal with
  | |- context [match ?x with _ => _ end] =>
      destruct x eqn:?
  end; lia.
Qed.

Lemma trace_inflate :
  forall t k p, trace p k t >= k.
Proof.
  unfold trace.
  intros t. induction t; intros; simpl.
  - lia.
  - apply Nat.le_trans with (m := advance p k a).
    + apply advance_inflate.
    + apply IHt.
Qed.

Lemma progress_monotonic :
  forall s i t1 t2, t1 > t2 -> progress s i t1 >= progress s i t2.
Proof.
  intros. induction H.
  - simpl. destruct (slide_start s <=? t2).
    + apply trace_inflate.
    + lia.
  - simpl. apply Nat.le_trans with (m := progress s i m).
    + apply IHle.
    + destruct (slide_start s <=? m).
      * apply trace_inflate.
      * lia.
Qed.

(** *** Completeness: honest play in closed form, by batch

    The proof of [reduce_complete] uses [honest_input], which writes the
    honest strategy as a function of the batch [t / 100] and the offset
    [t mod 100].  It agrees with [honest_autoplay] (see
    [honest_input_agrees] below), but is easier to reason about.  Each
    batch is one of a few kinds ([classify]); the touches inside it
    ([body]) and at the start of the next batch ([batch_finish]) depend
    only on that kind.

    Every slide that is inside the loop at the start of a batch ends that
    batch exactly one loop further on ([classify_good]).  Because the loop
    repeats, a slide's progress can then be followed batch by batch
    ([looping]), and only a few batches per slide need checking by
    computation: separator 1's only batch and the last batch of the
    others, plus a literal's selection, flush, clause and finish batches. *)

Definition loop_steps : list step := [A5; A6; B6; C; B4; A4]%slide.

Inductive batch : Type :=
  | BIdle
  | BSel (s : sensor)
  | BFlush
  | BClause (s : sensor)
  | BFin (l : list sensor).

Definition clause_sensor (a : assignment) (c : clause) : sensor :=
  let eval := fun x => option_rect (fun _ => bool) (lit_eval a) false (nth_error c x) in
  if eval 0 then A8 else if eval 1 then A1 else B1.

Definition classify (f : cnf) (a : assignment) (k : nat) : batch :=
  if k =? 0 then BIdle
  else if k <=? 2 * num_vars f then
    (if Nat.odd k then BSel (if a (Nat.div2 k) then A2 else B2) else BFlush)
  else if (2 * num_vars f + 2 <=? k) && (k <? 2 * num_vars f + 2 + 2 * num_clauses f) then
    let c := nth (Nat.div2 (k - (2 * num_vars f + 2))) f [] in
    if Nat.even k then BClause (clause_sensor a c) else BFin (clause_finish a c)
  else BIdle.

Definition gadget_table (b : batch) : list (time * list sensor) :=
  match b with
  | BIdle => []
  | BSel s => [(21, [s]); (22, [C]); (30, [A7]); (40, [A4]); (41, [A5]); (42, [A6]); (43, [B6])]
  | BFlush => [(40, [A2]); (41, [B2]); (42, [A4])]
  | BClause s => [(10, [A4]); (11, [A5]); (12, [A6]); (13, [A7]); (14, [B7]); (15, [B8]);
                  (25, [s]); (30, [A2]); (40, [A3])]
  | BFin l => [(50, l)]
  end.

Definition batch_finish (b : batch) : list sensor :=
  match b with
  | BSel _ => [B4; A4]
  | BClause _ | BFin _ => [C; A4]
  | _ => [A6; C; A4]
  end.

Definition body (b : batch) (r : nat) : list sensor :=
  choices_of (gadget_table b) r ++ (if r =? 99 then [A4] else []).

Definition honest_input (f : cnf) (a : assignment) : input := fun t =>
  let k := t / batch_len in
  let r := t mod batch_len in
  if r =? 0 then (if k =? 0 then [] else batch_finish (classify f a (k - 1)))
  else body (classify f a k) r.

Arguments honest_input : simpl never.

(** Progress over a window of timesteps. *)

Lemma trace_app_touches :
  forall p k l1 l2, trace p k (l1 ++ l2) = trace p (trace p k l1) l2.
Proof. intros. unfold trace. apply fold_left_app. Qed.

Lemma advance_shift :
  forall X Q j s, advance (X ++ Q) (length X + j) s = length X + advance Q j s.
Proof.
  intros. unfold advance.
  rewrite nth_error_app2 by lia. replace (length X + j - length X) with j by lia.
  replace (S (length X + j)) with (length X + S j) by lia.
  rewrite nth_error_app2 by lia. replace (length X + S j - length X) with (S j) by lia.
  destruct (nth_error Q j); [| reflexivity].
  destruct (step_matchb s s0); [lia |].
  destruct (nth_error Q (S j)); [| reflexivity].
  destruct (step_matchb s s1); lia.
Qed.

Lemma trace_shift :
  forall X Q ts j, trace (X ++ Q) (length X + j) ts = length X + trace Q j ts.
Proof.
  unfold trace. intros X Q ts. induction ts as [| s ts IH]; intros j; simpl.
  - reflexivity.
  - rewrite advance_shift. apply IH.
Qed.

Lemma trace_shift0 :
  forall X Q ts, trace (X ++ Q) (length X) ts = length X + trace Q 0 ts.
Proof. intros. rewrite <- (Nat.add_0_r (length X)) at 1. apply trace_shift. Qed.

Lemma progress_before :
  forall sl inp t, t <= slide_start sl -> progress sl inp t = 0.
Proof.
  intros sl inp t. induction t; intros H; simpl.
  - reflexivity.
  - destruct (Nat.leb_spec (slide_start sl) t); [lia |]. apply IHt. lia.
Qed.

Lemma progress_window :
  forall sl inp t d, slide_start sl <= t ->
  progress sl inp (t + d) = trace (slide_path sl) (progress sl inp t) (concat (map inp (seq t d))).
Proof.
  intros sl inp t d H. induction d.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [progress].
    destruct (Nat.leb_spec (slide_start sl) (t + d)); [| lia].
    rewrite IHd, seq_S, map_app, concat_app, trace_app_touches. simpl.
    rewrite app_nil_r. reflexivity.
Qed.

Lemma rep_length : forall {X} n (l : list X), length (rep n l) = n * length l.
Proof. intros. induction n; simpl; [reflexivity |]. rewrite length_app. lia. Qed.

Lemma rep_app : forall {X} n m (l : list X), rep (n + m) l = rep n l ++ rep m l.
Proof. intros. induction n; simpl; [reflexivity |]. rewrite IHn, app_assoc. reflexivity. Qed.

Section Honest.

Variable f : cnf.
Variable a : assignment.


Definition pre (b : batch) : list sensor := concat (map (body b) (seq 1 99)).

Lemma inp_body :
  forall k r, 0 < r < 100 -> (honest_input f a) (100 * k + r) = body (classify f a k) r.
Proof.
  intros k r Hr. unfold honest_input, batch_len.
  replace ((100 * k + r) / 100) with k.
  2: { apply Nat.div_unique with r; lia. }
  replace ((100 * k + r) mod 100) with r.
  2: { apply Nat.mod_unique with k; lia. }
  destruct (Nat.eqb_spec r 0); [lia | reflexivity].
Qed.

Lemma inp_finish :
  forall k, (honest_input f a) (100 * S k) = batch_finish (classify f a k).
Proof.
  intros k. unfold honest_input, batch_len.
  rewrite Nat.mul_comm, Nat.div_mul, Nat.Div0.mod_mul by lia. simpl.
  rewrite Nat.sub_0_r. reflexivity.
Qed.

Lemma window_body :
  forall k d r0, 0 < r0 -> r0 + d <= 100 ->
  concat (map (honest_input f a) (seq (100 * k + r0) d)) = concat (map (body (classify f a k)) (seq r0 d)).
Proof.
  intros k d. induction d; intros r0 H1 H2; [reflexivity |].
  cbn [seq map concat]. rewrite inp_body by lia. f_equal.
  replace (S (100 * k + r0)) with (100 * k + S r0) by lia. apply IHd; lia.
Qed.

(** Progress within batch [k], from offset [r0] for [d] timesteps. *)
Lemma progress_in_batch :
  forall sl k r0 d, slide_start sl <= 100 * k + r0 -> 0 < r0 -> r0 + d <= 100 ->
  progress sl (honest_input f a) (100 * k + r0 + d) =
  trace (slide_path sl) (progress sl (honest_input f a) (100 * k + r0)) (concat (map (body (classify f a k)) (seq r0 d))).
Proof. intros. rewrite progress_window, window_body; auto. Qed.

Lemma progress_finish :
  forall sl k, slide_start sl <= 100 * S k ->
  progress sl (honest_input f a) (S (100 * S k)) =
  trace (slide_path sl) (progress sl (honest_input f a) (100 * S k)) (batch_finish (classify f a k)).
Proof.
  intros. rewrite <- Nat.add_1_r, progress_window by assumption.
  cbn [seq map concat]. rewrite inp_finish, app_nil_r. reflexivity.
Qed.

(** A whole batch: from [100k + 1] to [100(k+1)] and then [100(k+1) + 1]. *)
Lemma progress_batch_pre :
  forall sl k, slide_start sl <= 100 * k + 1 ->
  progress sl (honest_input f a) (100 * S k) = trace (slide_path sl) (progress sl (honest_input f a) (100 * k + 1)) (pre (classify f a k)).
Proof.
  intros. replace (100 * S k) with (100 * k + 1 + 99) by lia.
  apply progress_in_batch; lia.
Qed.

Lemma progress_batch :
  forall sl k, slide_start sl <= 100 * k + 1 ->
  progress sl (honest_input f a) (100 * S k + 1) =
  trace (slide_path sl) (progress sl (honest_input f a) (100 * k + 1)) (pre (classify f a k) ++ batch_finish (classify f a k)).
Proof.
  intros. rewrite Nat.add_1_r, progress_finish by lia.
  rewrite progress_batch_pre, trace_app_touches by assumption. reflexivity.
Qed.

End Honest.

(** Paths of separators and literal slides. *)

Definition loop_segs : list segment :=
  match build P4 loop with Some s => s | None => [] end.

Lemma chain_app_false :
  forall s1 p s2, chain p false (s1 ++ s2) = chain p false s1 ++ chain (chain_end p s1) false s2.
Proof.
  induction s1 as [| sg s1 IH]; intros p s2; simpl; [reflexivity |].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma build_loops :
  forall n rest, build P4 (rep n loop ++ rest) =
                 option_map (fun s => rep n loop_segs ++ s) (build P4 rest).
Proof.
  induction n; intros rest; simpl.
  - destruct (build P4 rest); reflexivity.
  - rewrite IHn. destruct (build P4 rest); reflexivity.
Qed.

Lemma chain_end_app :
  forall s1 p s2, chain_end p (s1 ++ s2) = chain_end (chain_end p s1) s2.
Proof. induction s1; intros; simpl; auto. Qed.

Lemma chain_loops :
  forall n, chain P4 false (rep n loop_segs) = rep n loop_steps /\ chain_end P4 (rep n loop_segs) = P4.
Proof.
  induction n; [split; reflexivity |].
  destruct IHn as [H1 H2].
  change (rep (S n) loop_segs) with (loop_segs ++ rep n loop_segs).
  rewrite chain_app_false, chain_end_app.
  change (chain_end P4 loop_segs) with P4. rewrite H1, H2. split; reflexivity.
Qed.

Lemma chain_first_loop :
  forall R, chain P4 true (loop_segs ++ R) = Single A4 :: loop_steps ++ chain P4 false R.
Proof. intros. reflexivity. Qed.

Lemma separator_path :
  forall n, 1 <= n -> path_of P4 (rep n loop) = Single A4 :: rep n loop_steps.
Proof.
  intros n Hn. destruct n as [| n]; [lia |].
  unfold path_of. rewrite <- (app_nil_r (rep (S n) loop)), build_loops.
  cbn [build option_map]. rewrite app_nil_r. unfold segments_path.
  change (rep (S n) loop_segs) with (loop_segs ++ rep n loop_segs).
  rewrite chain_first_loop, (proj1 (chain_loops n)). reflexivity.
Qed.

Definition prefix_steps (l : literal) : list step :=
  match l with
  | Pos _ => [A1; B2; B3; A4]%slide
  | Neg _ => [A1; A2; A3; A4]%slide
  end.

Definition tail_steps (i : nat) : list step :=
  match i with
  | 0 => [A5; A6; A7; A8]%slide
  | 1 => [A5; A6; B7; B8; A1]%slide
  | _ => [A5; A6; A7; B8; B1; B2; A3]%slide
  end.

Definition prefix_seg (l : literal) : segment :=
  match l with
  | Pos _ => mkSegment straight_4 false
  | Neg _ => mkSegment edge_4 false
  end.

Lemma build_prefix :
  forall l X, build P1 (literal_prefix l ++ X) = option_map (fun s => prefix_seg l :: s) (build P4 X).
Proof. intros [v | v] X; simpl; destruct (build P4 X); reflexivity. Qed.

Lemma chain_prefix :
  forall l R, chain P1 true (prefix_seg l :: R) = prefix_steps l ++ chain P4 false R.
Proof. intros [v | v] R; reflexivity. Qed.

Lemma literal_path :
  forall l n i,
    path_of P1 (literal_prefix l ++ rep n loop ++ literal_tail i)
    = prefix_steps l ++ rep n loop_steps ++ tail_steps i.
Proof.
  intros l n i. unfold path_of.
  assert (Ht : exists ts, build P4 (literal_tail i) = Some ts /\
                          chain P4 false ts = tail_steps i).
  { destruct i as [| [| i]]; eexists; split; reflexivity. }
  destruct Ht as [ts [Hb Hc]].
  rewrite build_prefix, build_loops, Hb. cbn [option_map]. unfold segments_path.
  rewrite chain_prefix, chain_app_false, (proj1 (chain_loops n)), (proj2 (chain_loops n)), Hc.
  reflexivity.
Qed.

(** Which kind each batch is. *)

Lemma div2_double_plus : forall n, Nat.div2 (2 * n) = n.
Proof. intros. apply Nat.div2_double. Qed.

Lemma odd_double_plus_one : forall n, Nat.odd (2 * n + 1) = true.
Proof. intros. apply Nat.odd_spec. exists n. reflexivity. Qed.

Lemma odd_double : forall n, Nat.odd (2 * n) = false.
Proof.
  intros. rewrite <- Nat.negb_even. replace (Nat.even (2 * n)) with true; [reflexivity |].
  symmetry. apply Nat.even_spec. exists n. reflexivity.
Qed.

Lemma even_double : forall n, Nat.even (2 * n) = true.
Proof. intros. apply Nat.even_spec. exists n. reflexivity. Qed.

Lemma even_double_plus_one : forall n, Nat.even (2 * n + 1) = false.
Proof. intros. rewrite <- Nat.negb_odd, odd_double_plus_one. reflexivity. Qed.

Lemma div2_double_plus_one : forall n, Nat.div2 (2 * n + 1) = n.
Proof. intros. rewrite Nat.add_1_r. apply Nat.div2_succ_double. Qed.

Section Classify.

Variable f : cnf.
Variable a : assignment.

Lemma classify_0 : classify f a 0 = BIdle.
Proof. reflexivity. Qed.

Lemma classify_sel :
  forall v, v < num_vars f -> classify f a (2 * v + 1) = BSel (if a v then A2 else B2).
Proof.
  intros v Hv. unfold classify.
  destruct (Nat.eqb_spec (2 * v + 1) 0); [lia |].
  destruct (Nat.leb_spec (2 * v + 1) (2 * num_vars f)); [| lia].
  rewrite odd_double_plus_one, div2_double_plus_one. reflexivity.
Qed.

Lemma classify_flush :
  forall v, v < num_vars f -> classify f a (2 * v + 2) = BFlush.
Proof.
  intros v Hv. unfold classify.
  destruct (Nat.eqb_spec (2 * v + 2) 0); [lia |].
  destruct (Nat.leb_spec (2 * v + 2) (2 * num_vars f)); [| lia].
  replace (2 * v + 2) with (2 * (v + 1)) by lia. rewrite odd_double. reflexivity.
Qed.

Lemma classify_clause :
  forall j, j < num_clauses f ->
  classify f a (2 * num_vars f + 2 + 2 * j) = BClause (clause_sensor a (nth j f [])).
Proof.
  intros j Hj. unfold classify.
  destruct (Nat.eqb_spec (2 * num_vars f + 2 + 2 * j) 0); [lia |].
  destruct (Nat.leb_spec (2 * num_vars f + 2 + 2 * j) (2 * num_vars f)); [lia |].
  destruct (Nat.leb_spec (2 * num_vars f + 2) (2 * num_vars f + 2 + 2 * j)); [| lia].
  destruct (Nat.ltb_spec (2 * num_vars f + 2 + 2 * j) (2 * num_vars f + 2 + 2 * num_clauses f));
    [| lia].
  replace (2 * num_vars f + 2 + 2 * j - (2 * num_vars f + 2)) with (2 * j) by lia.
  replace (2 * num_vars f + 2 + 2 * j) with (2 * (num_vars f + 1 + j)) at 1 by lia.
  rewrite even_double, div2_double_plus. reflexivity.
Qed.

Lemma classify_fin :
  forall j, j < num_clauses f ->
  classify f a (2 * num_vars f + 3 + 2 * j) = BFin (clause_finish a (nth j f [])).
Proof.
  intros j Hj. unfold classify.
  destruct (Nat.eqb_spec (2 * num_vars f + 3 + 2 * j) 0); [lia |].
  destruct (Nat.leb_spec (2 * num_vars f + 3 + 2 * j) (2 * num_vars f)); [lia |].
  destruct (Nat.leb_spec (2 * num_vars f + 2) (2 * num_vars f + 3 + 2 * j)); [| lia].
  destruct (Nat.ltb_spec (2 * num_vars f + 3 + 2 * j) (2 * num_vars f + 2 + 2 * num_clauses f));
    [| lia].
  replace (2 * num_vars f + 3 + 2 * j - (2 * num_vars f + 2)) with (2 * j + 1) by lia.
  replace (2 * num_vars f + 3 + 2 * j) with (2 * (num_vars f + 1 + j) + 1) at 1 by lia.
  rewrite even_double_plus_one, div2_double_plus_one. reflexivity.
Qed.

(** What one batch does to a slide at the start of a loop. *)
Definition loop_ok (b : batch) : Prop :=
  forall R, trace (loop_steps ++ R) 0 (pre b) < 6 /\
            trace (loop_steps ++ R) 0 (pre b ++ batch_finish b) = 6.

Lemma clause_in :
  forall j, j < num_clauses f -> In (nth j f []) f.
Proof. intros. apply nth_In. exact H. Qed.

Hypothesis Hf : is_3cnf f.
Hypothesis Ha : cnf_eval a f = true.

Lemma clause_shape :
  forall c, In c f -> exists l0 l1 l2, c = [l0; l1; l2] /\
    lit_eval a l0 || lit_eval a l1 || lit_eval a l2 = true.
Proof.
  intros c Hc.
  assert (Hl : length c = 3) by (eapply Forall_forall in Hf; eauto).
  assert (He : clause_eval a c = true).
  { unfold cnf_eval in Ha. rewrite forallb_forall in Ha. auto. }
  destruct c as [| l0 [| l1 [| l2 [| ]]]]; simpl in Hl; try discriminate.
  exists l0, l1, l2. split; [reflexivity |].
  unfold clause_eval in He. simpl in He. rewrite orb_false_r, orb_assoc in He. exact He.
Qed.

Ltac loop_done := intros R; split; [apply Nat.ltb_lt; reflexivity | reflexivity].

Lemma classify_good : forall k, loop_ok (classify f a k).
Proof.
  intros k. unfold classify.
  destruct (k =? 0); [loop_done |].
  destruct (k <=? 2 * num_vars f).
  { destruct (Nat.odd k); [destruct (a (Nat.div2 k)) |]; loop_done. }
  destruct ((2 * num_vars f + 2 <=? k) && (k <? 2 * num_vars f + 2 + 2 * num_clauses f)) eqn:E;
    [| loop_done].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Nat.leb_le in E1. apply Nat.ltb_lt in E2.
  assert (Hj : Nat.div2 (k - (2 * num_vars f + 2)) < num_clauses f).
  { rewrite Nat.div2_div. apply Nat.Div0.div_lt_upper_bound. lia. }
  destruct (clause_shape _ (clause_in _ Hj)) as [l0 [l1 [l2 [Hc Hsat]]]].
  rewrite Hc.
  destruct (Nat.even k); unfold clause_sensor, clause_finish; simpl;
    destruct (lit_eval a l0), (lit_eval a l1), (lit_eval a l2); try discriminate;
    loop_done.
Qed.

End Classify.

(** Facts about the formula. *)

Lemma enumerate_nth :
  forall {X} (l : list X) i x, In (i, x) (enumerate l) -> nth_error l i = Some x.
Proof.
  intros X l. unfold enumerate.
  assert (H : forall s i x, In (i, x) (combine (seq s (length l)) l) -> nth_error l (i - s) = Some x /\ s <= i).
  { induction l as [| y l IH]; intros s i x Hin; simpl in Hin; [contradiction |].
    destruct Hin as [Heq | Hin].
    - injection Heq as <- <-. rewrite Nat.sub_diag. split; [reflexivity | lia].
    - destruct (IH (S s) i x Hin) as [H1 H2].
      replace (i - s) with (S (i - S s)) by lia. split; [exact H1 | lia]. }
  intros i x Hin. destruct (H 0 i x Hin) as [H1 _]. rewrite Nat.sub_0_r in H1. exact H1.
Qed.

Definition lit_var (l : literal) : var := match l with Pos v | Neg v => v end.

Lemma fold_max_ge :
  forall l acc x, In x l \/ x <= acc -> x <= fold_left Nat.max l acc.
Proof.
  induction l as [| y l IH]; intros acc x H; simpl in *.
  - destruct H; [contradiction | exact H].
  - apply IH. destruct H as [[<- | H] | H]; [right; lia | left; exact H | right; lia].
Qed.

Lemma lit_var_bound :
  forall f c l, In c f -> In l c -> lit_var l < num_vars f.
Proof.
  intros f c l Hc Hl. unfold num_vars. apply Nat.lt_succ_r, fold_max_ge. left.
  apply in_flat_map. exists c. split; [exact Hc |].
  apply in_map_iff. exists l. split; [destruct l; reflexivity | exact Hl].
Qed.

Section Complete.

Variable f : cnf.
Variable a : assignment.
Hypothesis Hf : is_3cnf f.
Hypothesis Ha : cnf_eval a f = true.

Notation inp := (honest_input f a).

Lemma looping :
  forall m sl k X Y,
    slide_path sl = X ++ rep m loop_steps ++ Y ->
    slide_start sl <= 100 * k + 1 ->
    progress sl inp (100 * k + 1) = length X ->
    progress sl inp (100 * (k + m) + 1) = length X + 6 * m.
Proof.
  induction m as [| m IH]; intros sl k X Y Hp Hs Hk.
  - rewrite Nat.add_0_r, Hk. lia.
  - assert (H1 : progress sl inp (100 * S k + 1) = length (X ++ loop_steps)).
    { rewrite progress_batch, Hk, Hp by exact Hs.
      change (rep (S m) loop_steps) with (loop_steps ++ rep m loop_steps).
      rewrite trace_shift0, <- app_assoc.
      rewrite (proj2 (classify_good f a Hf Ha k _)), length_app. reflexivity. }
    replace (k + S m) with (S k + m) by lia.
    rewrite (IH sl (S k) (X ++ loop_steps) Y); [rewrite length_app; simpl; lia | | lia | exact H1].
    rewrite Hp, <- app_assoc. reflexivity.
Qed.

(** Separators. *)

Lemma separator_ok :
  forall n, 1 <= n -> note_ok inp (slide_of 1 (batch_start n) P4 (rep n loop)).
Proof.
  intros n Hn. unfold slide_of, batch_start, batch_len, note_ok, slide_ok. cbn [slide_end slide_path].
  rewrite separator_path by exact Hn.
  set (sl := mkSlide 1 (100 * n) (Single A4 :: rep n loop_steps)).
  assert (H0 : progress sl inp 1 = 0) by (apply progress_before; simpl; lia).
  assert (Hb0 : progress sl inp (100 * 1 + 1) = 7).
  { rewrite (progress_batch f a sl 0) by (simpl; lia).
    replace (100 * 0 + 1) with 1 by lia. rewrite H0, classify_0.
    unfold sl. simpl slide_path. destruct n as [| n]; [lia |].
    reflexivity. }
  destruct n as [| [| m]]; [lia | |].
  - (* separator 1 ends after batch 0 *)
    split.
    all: change (100 * 1) with (100 * S 0).
    + rewrite (progress_batch_pre f a sl 0) by (simpl; lia).
      replace (100 * 0 + 1) with 1 by lia. rewrite H0, classify_0. apply Nat.ltb_lt. reflexivity.
    + replace (S (100 * S 0)) with (100 * 1 + 1) by lia. rewrite Hb0. reflexivity.
  - assert (Hp : slide_path sl = (Single A4 :: loop_steps) ++ rep m loop_steps ++ (loop_steps ++ [])).
    { unfold sl. cbn [slide_path]. rewrite app_nil_r.
      replace (S (S m)) with (1 + (m + 1)) by lia. rewrite !rep_app. cbn [rep].
      rewrite !app_nil_r. reflexivity. }
    pose proof (looping m sl 1 _ _ Hp ltac:(simpl; lia) Hb0) as Hl.
    assert (Hp' : slide_path sl = ((Single A4 :: loop_steps) ++ rep m loop_steps) ++ (loop_steps ++ []))
      by (rewrite Hp, app_assoc; reflexivity).
    assert (Hlen : length ((Single A4 :: loop_steps) ++ rep m loop_steps) = 7 + 6 * m)
      by (rewrite length_app, rep_length; simpl; lia).
    assert (Hlen' : length (Single A4 :: rep (S (S m)) loop_steps) = 7 + 6 * m + 6)
      by (cbn [length]; rewrite rep_length; simpl; lia).
    unfold sl in Hlen'. rewrite Hlen'. fold sl.
    replace (100 * S (S m)) with (100 * S (1 + m)) by lia.
    split.
    all: change (100 * 1) with (100 * S 0).
    + rewrite progress_batch_pre by (simpl; lia).
      rewrite Hl, Hp'. simpl length. rewrite <- Hlen, trace_shift0, Hlen.
      pose proof (proj1 (classify_good f a Hf Ha (1 + m) [])). simpl in *. lia.
    + rewrite <- Nat.add_1_r, progress_batch by (simpl; lia).
      rewrite Hl, Hp'. simpl length. rewrite <- Hlen, trace_shift0, Hlen.
      rewrite (proj2 (classify_good f a Hf Ha (1 + m) [])). lia.
Qed.

(** Literal slides. *)

Lemma clause_lit :
  forall l0 l1 l2 i l,
    nth_error [l0; l1; l2] i = Some l ->
    lit_eval a l0 || lit_eval a l1 || lit_eval a l2 = true ->
    let T := tail_steps i in
    let b := BClause (clause_sensor a [l0; l1; l2]) in
    exists q, q < length T /\
      trace T q (clause_finish a [l0; l1; l2]) = length T /\
      (if lit_eval a l then q = 0 else trace T 0 (pre b ++ batch_finish b) = q).
Proof.
  intros l0 l1 l2 i l Hi Hsat T b.
  exists (if lit_eval a l then 0 else trace T 0 (pre b ++ batch_finish b)).
  unfold T, b; clear T b.
  destruct i as [| [| [| i]]]; simpl in Hi; try (destruct i; discriminate);
    injection Hi as <-;
    unfold clause_sensor, clause_finish; cbn [map nth_error option_rect];
    destruct (lit_eval a l0), (lit_eval a l1), (lit_eval a l2); try discriminate;
    (split; [apply Nat.ltb_lt; reflexivity | split; reflexivity]).
Qed.

Lemma body_fin_49 : forall l, concat (map (body (BFin l)) (seq 1 49)) = [].
Proof. reflexivity. Qed.

Lemma body_fin_50 : forall l, concat (map (body (BFin l)) (seq 1 50)) = l.
Proof. intros. cbn. rewrite !app_nil_r. reflexivity. Qed.

Lemma prefix_length : forall l, length (prefix_steps l) = 4.
Proof. destruct l; reflexivity. Qed.

Lemma literal_ok :
  forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  note_ok inp (occurrence f j i l).
Proof.
  intros j c i l Hj Hi.
  assert (Hc : In c f) by (eapply nth_error_In; eauto).
  assert (Hjl : j < num_clauses f) by (apply nth_error_Some; congruence).
  assert (Hnth : nth j f [] = c) by (apply nth_error_nth; exact Hj).
  assert (Hv : lit_var l < num_vars f)
    by (apply (lit_var_bound f c); [exact Hc | eapply nth_error_In; eauto]).
  destruct (clause_shape f a Hf Ha c Hc) as [l0 [l1 [l2 [Hc3 Hsat]]]].
  rewrite Hc3 in Hi, Hnth.
  destruct (clause_lit l0 l1 l2 i l Hi Hsat) as [q [Hq [Hfin Hcl]]].
  unfold occurrence, var_batch, clause_batch, slide_of, batch_len. cbv zeta.
  change (match l with Pos v => v | Neg v => v end) with (lit_var l).
  rewrite literal_path.
  set (v := lit_var l) in *.
  set (N := num_vars f) in *.
  set (cb := 2 * N + 2 + 2 * j).
  set (vb := v * 2 + 1).
  set (L' := cb - vb - 1).
  replace (cb - vb) with (S L') by (unfold L', cb, vb; lia).
  set (T := tail_steps i) in *.
  set (P := prefix_steps l ++ rep (S L') loop_steps ++ T).
  set (sl := mkSlide (vb * 100 + 10) ((cb + 1) * 100 + 50) P).
  assert (HP : slide_path sl = (prefix_steps l ++ loop_steps) ++ rep L' loop_steps ++ T)
    by (cbn; unfold P; rewrite <- !app_assoc; reflexivity).
  assert (HPX : slide_path sl = (prefix_steps l ++ rep (S L') loop_steps) ++ T)
    by (cbn; unfold P; rewrite <- !app_assoc; reflexivity).
  assert (HX : length (prefix_steps l ++ rep (S L') loop_steps) = 10 + 6 * L')
    by (rewrite length_app, prefix_length, rep_length; simpl; lia).
  assert (HX1 : length (prefix_steps l ++ loop_steps) = 10)
    by (rewrite length_app, prefix_length; reflexivity).
  (* the selection batch *)
  assert (Hsel : progress sl inp (100 * S vb + 1) = if lit_eval a l then 0 else 10).
  { rewrite Nat.add_1_r, progress_finish by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
    replace (100 * S vb) with (100 * vb + 10 + 90) by lia.
    rewrite progress_in_batch by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
    rewrite progress_before by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
    unfold vb. replace (v * 2 + 1) with (2 * v + 1) by lia.
    rewrite classify_sel by exact Hv.
    rewrite HP. unfold v.
    destruct l as [x | x]; cbn [lit_var lit_eval]; destruct (a x); reflexivity. }
  (* entering the clause batch *)
  assert (Hcb : progress sl inp (100 * S cb + 1) = 10 + 6 * L' + q).
  { destruct (lit_eval a l) eqn:El.
    - (* true: the literal enters the loop at the flush *)
      subst q.
      assert (Hfl : progress sl inp (100 * S (S vb) + 1) = length (prefix_steps l ++ loop_steps)).
      { rewrite HX1, progress_batch, Hsel by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
        unfold vb. replace (S (v * 2 + 1)) with (2 * v + 2) by lia.
        rewrite classify_flush by exact Hv.
        rewrite HP. unfold v in El |- *.
        destruct l as [x | x]; cbn [lit_eval] in El; reflexivity. }
      pose proof (looping L' sl (S (S vb)) _ _ HP ltac:(cbn; lia) Hfl) as Hl.
      replace (S (S vb) + L') with (S cb) in Hl by (unfold L', cb, vb in *; lia).
      rewrite Hl, HX1. lia.
    - assert (Hsel' : progress sl inp (100 * S vb + 1) = length (prefix_steps l ++ loop_steps))
        by (rewrite HX1, Hsel; reflexivity).
      pose proof (looping L' sl (S vb) _ _ HP ltac:(cbn; lia) Hsel') as Hl.
      replace (S vb + L') with cb in Hl by (unfold L', cb, vb in *; lia).
      rewrite progress_batch, Hl by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
      replace (length (prefix_steps l ++ loop_steps) + 6 * L')
        with (length (prefix_steps l ++ rep (S L') loop_steps)) by (rewrite HX, HX1; lia).
      rewrite HPX, trace_shift0, HX.
      unfold cb. rewrite classify_clause by exact Hjl. rewrite Hnth, Hcl. reflexivity. }
  assert (Hfinb : classify f a (S cb) = BFin (clause_finish a [l0; l1; l2])).
  { unfold cb. replace (S (2 * N + 2 + 2 * j)) with (2 * N + 3 + 2 * j) by lia.
    rewrite classify_fin by exact Hjl. rewrite Hnth. reflexivity. }
  unfold note_ok, slide_ok. fold sl.
  replace (length (slide_path sl)) with (10 + 6 * L' + length T)
    by (rewrite HPX, length_app, HX; reflexivity).
  cbn [slide_end sl].
  split.
  - replace ((cb + 1) * 100 + 50) with (100 * S cb + 1 + 49) by lia.
    rewrite progress_in_batch by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
    rewrite Hcb, Hfinb, body_fin_49. cbn. lia.
  - replace (S ((cb + 1) * 100 + 50)) with (100 * S cb + 1 + 50) by lia.
    rewrite progress_in_batch by (unfold sl; cbn [slide_start]; unfold cb, vb; lia).
    rewrite Hcb, Hfinb, body_fin_50, HPX, <- HX, trace_shift, Hfin.
    reflexivity.
Qed.

(** Touch notes, 2v7 and 8-2. *)

Lemma touch_body :
  forall t s k r, t = 100 * k + r -> 0 < r < 100 ->
  In s (body (classify f a k) r) -> note_ok inp (touch_at t s).
Proof.
  intros t s k r -> Hr H. unfold note_ok, touch_at, touch_ok. cbn [touch_sensor touch_time].
  rewrite inp_body by exact Hr. exact H.
Qed.

Lemma body_99 : forall b, In A4 (body b 99).
Proof. intros b. unfold body. apply in_or_app. right. left. reflexivity. Qed.

Ltac touch k r H := eapply (touch_body _ _ k r); [lia | lia | rewrite H; cbn; tauto].

Lemma selection_ok : forall v, v < num_vars f -> Forall (note_ok inp) (selection f v).
Proof.
  intros v Hv. unfold selection, var_batch, batch_len.
  assert (Hk : classify f a (v * 2 + 1) = BSel (if a v then A2 else B2)).
  { replace (v * 2 + 1) with (2 * v + 1) by lia. apply classify_sel, Hv. }
  assert (Hk1 : classify f a (v * 2 + 2) = BFlush).
  { replace (v * 2 + 2) with (2 * v + 2) by lia. apply classify_flush, Hv. }
  cbn [touch_seq app]. repeat apply Forall_cons; try apply Forall_nil.
  - unfold slide_of, note_ok, slide_ok. cbn [slide_end slide_path].
    set (sl := mkSlide (100 * (v * 2 + 1) + 20) (100 * (v * 2 + 1) + 30) (path_of P2 [(Center, P7)])).
    assert (H0 : progress sl inp (100 * (v * 2 + 1) + 20) = 0) by (apply progress_before; reflexivity).
    split.
    + replace (100 * (v * 2 + 1) + 30) with (100 * (v * 2 + 1) + 20 + 10) by lia.
      rewrite progress_in_batch, H0, Hk by (cbn; lia).
      destruct (a v); apply Nat.ltb_lt; reflexivity.
    + replace (S (100 * (v * 2 + 1) + 30)) with (100 * (v * 2 + 1) + 20 + 11) by lia.
      rewrite progress_in_batch, H0, Hk by (cbn; lia).
      destruct (a v); reflexivity.
  - touch (v * 2 + 1) 40 Hk.
  - touch (v * 2 + 1) 41 Hk.
  - touch (v * 2 + 1) 42 Hk.
  - touch (v * 2 + 1) 43 Hk.
  - touch (v * 2 + 2) 40 Hk1.
  - touch (v * 2 + 2) 41 Hk1.
  - touch (v * 2 + 2) 42 Hk1.
Qed.

Lemma clause_gadget_ok :
  forall j c, nth_error f j = Some c -> Forall (note_ok inp) (clause_gadget f j c).
Proof.
  intros j c Hj.
  assert (Hc : In c f) by (eapply nth_error_In; eauto).
  assert (Hjl : j < num_clauses f) by (apply nth_error_Some; congruence).
  assert (Hnth : nth j f [] = c) by (apply nth_error_nth; exact Hj).
  destruct (clause_shape f a Hf Ha c Hc) as [l0 [l1 [l2 [Hc3 Hsat]]]].
  unfold clause_gadget, clause_batch, batch_len.
  set (cb := 2 * num_vars f + 2 + 2 * j).
  assert (Hk : classify f a cb = BClause (clause_sensor a c)).
  { unfold cb. rewrite classify_clause by exact Hjl. rewrite Hnth. reflexivity. }
  cbn [touch_seq app]. repeat apply Forall_cons; try apply Forall_nil.
  - touch cb 10 Hk.
  - touch cb 11 Hk.
  - touch cb 12 Hk.
  - touch cb 13 Hk.
  - touch cb 14 Hk.
  - touch cb 15 Hk.
  - unfold slide_of, note_ok, slide_ok. cbn [slide_end slide_path].
    set (sl := mkSlide (100 * cb + 20) (100 * cb + 30) (path_of P8 [(Straight, P2)])).
    assert (H0 : progress sl inp (100 * cb + 20) = 0) by (apply progress_before; reflexivity).
    rewrite Hc3 in Hk. unfold clause_sensor in Hk. cbn [nth_error option_rect] in Hk.
    split.
    + replace (100 * cb + 30) with (100 * cb + 20 + 10) by lia.
      rewrite progress_in_batch, H0, Hk by (cbn; lia).
      destruct (lit_eval a l0), (lit_eval a l1); apply Nat.ltb_lt; reflexivity.
    + replace (S (100 * cb + 30)) with (100 * cb + 20 + 11) by lia.
      rewrite progress_in_batch, H0, Hk by (cbn; lia).
      destruct (lit_eval a l0), (lit_eval a l1); reflexivity.
  - touch cb 40 Hk.
Qed.

Lemma separators_ok : Forall (note_ok inp) (separators f).
Proof.
  apply Forall_forall. intros x Hx. unfold separators in Hx.
  apply in_flat_map in Hx. destruct Hx as [n [Hn Hx]].
  apply in_seq in Hn.
  destruct Hx as [<- | [<- | []]].
  - apply separator_ok. lia.
  - eapply (touch_body _ _ (n - 1) 99); [unfold batch_start, batch_len; lia | lia | apply body_99].
Qed.

Lemma occurrences_ok : Forall (note_ok inp) (occurrences f).
Proof.
  apply Forall_forall. intros x Hx. unfold occurrences in Hx.
  apply in_flat_map in Hx. destruct Hx as [[j c] [Hjc Hx]].
  apply in_map_iff in Hx. destruct Hx as [[i l] [<- Hil]].
  apply literal_ok with c; eapply enumerate_nth; eauto.
Qed.

End Complete.

Theorem reduce_complete :
  forall f, is_3cnf f -> satisfiable f -> can_ap (reduce f).
Proof.
  intros f Hf [a Ha].
  exists (honest_input f a).
  unfold reduce. repeat rewrite Forall_app. repeat split.
  - apply (separators_ok f a Hf Ha).
  - apply (occurrences_ok f a Hf Ha).
  - apply Forall_forall. intros x Hx. apply in_flat_map in Hx.
    destruct Hx as [v [Hv Hx]]. apply in_seq in Hv.
    eapply Forall_forall in Hx; [exact Hx |].
    apply selection_ok. lia.
  - apply Forall_forall. intros x Hx. apply in_flat_map in Hx.
    destruct Hx as [[j c] [Hjc Hx]].
    eapply Forall_forall in Hx; [exact Hx |].
    apply (clause_gadget_ok f a Hf Ha).
    eapply enumerate_nth; eauto.
Qed.

Theorem reduce_sound :
  forall f, is_3cnf f -> can_ap (reduce f) -> satisfiable f.
Admitted.

Theorem reduce_correct :
  forall f, is_3cnf f -> (satisfiable f <-> can_ap (reduce f)).
Proof.
  intros f Hf. split; [apply reduce_complete | apply reduce_sound]; assumption.
Qed.

(** ** Testing honest play *)

(** Notes missed when autoplaying [reduce f] honestly under [a]; this
    should be [[]] whenever [cnf_eval a f = true]. *)
Definition check (f : cnf) (a : assignment) : list (time * time) :=
  failing_spans (autoplay (reduce f) (choices_of (honest_choices f a))) (reduce f).

(** Test formulas. *)
Definition f_taut : cnf := [[Pos 0; Pos 0; Neg 0]].
Definition f_two : cnf := [[Pos 0; Pos 1; Pos 1]; [Neg 0; Neg 1; Neg 1]].
Definition f_unsat : cnf := [[Pos 0; Pos 0; Pos 0]; [Neg 0; Neg 0; Neg 0]].
Definition f3 : cnf :=
  [[Pos 0; Neg 1; Pos 2]; [Neg 0; Pos 1; Neg 2]; [Pos 1; Pos 2; Pos 0]].

(** Satisfying assignments clear the chart. *)

Example taut_true : check f_taut (fun _ => true) = [].
Proof. vm_compute. reflexivity. Qed.

Example taut_false : check f_taut (fun _ => false) = [].
Proof. vm_compute. reflexivity. Qed.

Example two_x0 : check f_two (fun v => v =? 0) = [].
Proof. vm_compute. reflexivity. Qed.

Example two_x1 : check f_two (fun v => v =? 1) = [].
Proof. vm_compute. reflexivity. Qed.

Example f3_sat : check f3 (fun v => negb (v =? 0)) = [].
Proof. vm_compute. reflexivity. Qed.

(** [honest_autoplay] agrees with [autoplay] up to the horizon.  The
    autoplayed input is bound once outside the loop: [autoplay c ch t]
    recomputes every timestep from 0, so calling it per [t] is quadratic. *)
Definition honest_agrees (f : cnf) (a : assignment) : bool :=
  let c := reduce f in
  let inp := autoplay c (choices_of (honest_choices f a)) in
  forallb (fun t => if list_eq_dec sensor_eq_dec (inp t) (honest_autoplay f a t)
                    then true else false)
          (seq 0 (S (horizon c))).

(** Every assignment to x0, x1, x2. *)
Definition assignments3 : list assignment :=
  map (fun n v => Nat.testbit n v) (seq 0 8).

Example honest_agrees_tests :
  forallb (fun '(f, a) => negb (cnf_eval a f) || honest_agrees f a)
    (flat_map (fun f => map (pair f) assignments3) [f_taut; f_two; f3])
  = true.
Proof. vm_compute. reflexivity. Qed.

(** [honest_input], the closed form used to prove [reduce_complete], is
    the same input. *)
Definition honest_input_agrees_on (f : cnf) (a : assignment) : bool :=
  let c := reduce f in
  let inp := autoplay c (choices_of (honest_choices f a)) in
  forallb (fun t => if list_eq_dec sensor_eq_dec (inp t) (honest_input f a t)
                    then true else false)
          (seq 0 (S (horizon c))).

Example honest_input_agrees :
  forallb (fun '(f, a) => negb (cnf_eval a f) || honest_input_agrees_on f a)
    (flat_map (fun f => map (pair f) assignments3) [f_taut; f_two; f3])
  = true.
Proof. vm_compute. reflexivity. Qed.

(** Non-satisfying assignments miss a note: the clause is answered with
    a false literal, whose slide then finishes early. *)

(** Only x1 true leaves clause 0 [(x0 \/ ~x1 \/ x2)] false. *)
Example f3_unsat_assignment : check f3 (fun v => v =? 1) = [(510, 950)].
Proof. vm_compute. reflexivity. Qed.

Example unsat_true : check f_unsat (fun _ => true) = [(110, 750)].
Proof. vm_compute. reflexivity. Qed.

Example unsat_false : check f_unsat (fun _ => false) = [(110, 550)].
Proof. vm_compute. reflexivity. Qed.

(** ** Attacks on [f_unsat]

    Each tries to make x0 false at selection (B2) and then answer both
    clauses with A8.  [desync_attack] cleared the chart before the
    [A5; A6; B6] touches were added to [selection]. *)

Definition run (f : cnf) (choices : list (time * list sensor)) : list (time * time) :=
  failing_spans (autoplay (reduce f) (choices_of choices)) (reduce f).

(** Advance the separators by A5 A6 B6 before x0 enters the loop. *)
Example desync_attack :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5]); (126, [A6]); (127, [B6]);
               (425, [A8]); (625, [A8])] = [(110, 550)].
Proof. vm_compute. reflexivity. Qed.

(** Advance the separators by A5 A6 B6 beforehand, then C right after
    x0 enters: the separators are then past [B6] at 199. *)
Example desync_attack_C :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6; B6]); (141, [C]);
               (425, [A8]); (625, [A8])] = [(1, 200)].
Proof. vm_compute. reflexivity. Qed.

(** Advance the separators by A5 beforehand, then C B4 right after x0
    enters. *)
Example desync_attack_C_B4 :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5]); (141, [C; B4]);
               (425, [A8]); (625, [A8])] = [(110, 550)].
Proof. vm_compute. reflexivity. Qed.

(** Leave the separators one step ahead of x0 after the sync touches. *)
Example desync_attack_ahead :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6]); (140, [B6; C]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_compute. reflexivity. Qed.

(** ** Parking separators

    Touching [A5] while the separators wait on [A4] "parks" the shortest
    one on its final [A4] and moves the rest into the next loop.  The
    [A4] one timestep before each batch ends rules this out. *)

(** Even in honest play, parking separator 2 at 145 fails: the [A4] at
    199 completes it. *)
Example park_honest :
  run f_taut [(121, [A2]); (122, [C]); (145, [B4; A5]); (243, [A5]); (425, [A8])]
  = [(1, 200)].
Proof. vm_compute. reflexivity. Qed.

(** Parking separator 2 right after x0 enters the loop, which would
    leave x0 a loop behind the longer separators (late). *)
Example park_attack :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6]); (141, [B6; C; B4; A5]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_compute. reflexivity. Qed.

(** The same, after the sync touches. *)
Example park_after_sync :
  run f_unsat [(121, [B2]); (122, [C]); (144, [C; B4; A5]); (425, [A8]); (625, [A8])]
  = [(1, 200); (1, 800); (110, 550)].
Proof. vm_compute. reflexivity. Qed.

(** Parking before the [A4] at b+40 fails: that touch completes the
    parked separator. *)
Example park_before_entry :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6; B6; C; B4]); (140, [A5]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_compute. reflexivity. Qed.
