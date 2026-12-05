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
    can, by touching [A5].  This "parks" separator [n] on its final [A4]
    while the others run ahead.  Parking cannot be ruled out entirely:
    within a timestep the player may touch [A5] before [A4], and
    separator [n] must complete during [batch_start n] anyway.  The
    extra touch confines it to the end of the batch:
    - a separator parked before [batch_start n - 1] is completed by the
      touch, too early;
    - the separators are no further than [B6] in loop [n] at that time:
      from [C] or [B4] the touch would complete separator [n] early too.
    Parking within that window is harmless: it only moves the longer
    separators ahead, and the soundness proof needs only lower bounds
    on them there (see [progress_follow]).  Without the touch [f_unsat]
    can be APed. *)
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

(** *** Soundness

    Given any input that clears [reduce f], [sound_assignment] reads off
    an assignment: variable [v] is false iff [B2] is touched while its
    literals wait on their prefixes.  A false literal then enters the
    loop in its selection batch ("early"), and the proof shows it is
    still early at its clause, where it would be completed too soon by
    whichever sensor 8-2 is answered with.

    No exact account of the separators is needed, only bounds:
    - progress is monotone in the current step on any path
      ([advance_mono]), so a slide that agrees with the longest
      separator and is at least as far along stays so
      ([progress_follow]).  Parking only moves the longer separators
      ahead, so it cannot break this;
    - when the literal enters the loop, the [A4] guard keeps the
      separators from being ahead of it ([sep_guard], [longest_le]);
    - at the clause, the longest separator is at least as far along as
      the one that has just finished ([longest_ge]). *)

(** Comparing progress. *)

Lemma advance_le2 : forall p k s, advance p k s <= S (S k).
Proof.
  intros. unfold advance.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x eqn:? end; lia.
Qed.

(** Advancing is monotone in the current progress, on any path. *)
Lemma advance_mono : forall p k1 k2 s, k1 <= k2 -> advance p k1 s <= advance p k2 s.
Proof.
  intros p k1 k2 s H.
  pose proof (advance_inflate p k2 s) as G2.
  destruct (Nat.eq_dec k1 k2) as [<- | Hne]; [lia |].
  destruct (Nat.eq_dec (S k1) k2) as [<- | Hne2].
  - unfold advance at 1.
    destruct (nth_error p k1) as [st |]; [| lia].
    destruct (step_matchb s st); [lia |].
    destruct (nth_error p (S k1)) as [st' |] eqn:E2; [| lia].
    destruct (step_matchb s st') eqn:Em; [| lia].
    unfold advance. rewrite E2, Em. lia.
  - pose proof (advance_le2 p k1 s). lia.
Qed.

(** A path advances no further than any extension of it. *)
Lemma advance_app_le : forall p r k s, advance p k s <= advance (p ++ r) k s.
Proof.
  intros p r k s.
  destruct (Nat.lt_ge_cases k (length p)) as [Hk | Hk].
  - unfold advance. rewrite (nth_error_app1 p r Hk).
    destruct (nth_error p k) as [st |] eqn:E; [| apply nth_error_None in E; lia].
    destruct (step_matchb s st); [lia |].
    destruct (Nat.lt_ge_cases (S k) (length p)) as [Hk' | Hk'].
    + rewrite (nth_error_app1 p r Hk').
      destruct (nth_error p (S k)) as [st' |]; [destruct (step_matchb s st') |]; lia.
    + rewrite (proj2 (nth_error_None p (S k)) Hk').
      destruct (nth_error (p ++ r) (S k)) as [st' |]; [destruct (step_matchb s st') |]; lia.
  - unfold advance at 1. rewrite (proj2 (nth_error_None p k) Hk). apply advance_inflate.
Qed.

(** Two paths that agree on steps [i] and [i + 1] (from offsets [op]
    and [oq]) advance alike from step [i]. *)
Lemma advance_agree : forall p q op oq i s,
  nth_error p (op + i) = nth_error q (oq + i) ->
  nth_error p (op + S i) = nth_error q (oq + S i) ->
  advance p (op + i) s - op = advance q (oq + i) s - oq.
Proof.
  intros p q op oq i s H1 H2. unfold advance.
  replace (S (op + i)) with (op + S i) by lia.
  replace (S (oq + i)) with (oq + S i) by lia.
  rewrite H1, H2.
  destruct (nth_error q (oq + i)) as [st |]; [| lia].
  destruct (step_matchb s st); [lia |].
  destruct (nth_error q (oq + S i)) as [st' |]; [destruct (step_matchb s st') |]; lia.
Qed.

(** If [q] (from [oq]) repeats the first [N] steps of [p] (from [op]),
    then "[q] is at least as far along as [p], up to [T]" is preserved,
    as long as [T < N]. *)
Lemma advance_window : forall p q op oq N T s k1 k2,
  (forall i, i < N -> nth_error p (op + i) = nth_error q (oq + i)) ->
  T < N -> op <= k1 -> oq <= k2 ->
  Nat.min (k1 - op) T <= k2 - oq ->
  Nat.min (advance p k1 s - op) T <= advance q k2 s - oq.
Proof.
  intros p q op oq N T s k1 k2 Hag HT H1 H2 Hinv.
  pose proof (advance_inflate p k1 s). pose proof (advance_inflate q k2 s).
  destruct (Nat.le_gt_cases T (k2 - oq)); [lia |].
  set (i := k1 - op).
  assert (Hi : i <= k2 - oq) by (unfold i; lia).
  replace k1 with (op + i) by (unfold i; lia).
  rewrite (advance_agree p q op oq i s) by (apply Hag; lia).
  pose proof (advance_mono q (oq + i) k2 s ltac:(lia)).
  pose proof (advance_inflate q (oq + i) s). lia.
Qed.

(** Touching step [j] reaches past it, from step [j] or later, or from
    step [j - 1] when that step does not also match. *)
Definition reach_from (p : list step) (s : sensor) (j k0 : nat) : Prop :=
  j <= k0 \/ (j = S k0 /\ forall st, nth_error p k0 = Some st -> step_matchb s st = false).

Lemma advance_reach : forall p s j st k0 k,
  nth_error p j = Some st -> step_matchb s st = true ->
  k0 <= k -> reach_from p s j k0 ->
  S j <= advance p k s.
Proof.
  intros p s j st k0 k Hj Hm Hk Hr.
  pose proof (advance_inflate p k s).
  destruct (Nat.lt_ge_cases j k) as [Hlt | Hge]; [lia |].
  destruct (Nat.eq_dec j k) as [<- | Hne].
  - unfold advance. rewrite Hj, Hm. lia.
  - destruct Hr as [Hr | [-> Hr]]; [lia |].
    assert (k = k0) as -> by lia.
    unfold advance.
    destruct (nth_error p k0) as [st0 |] eqn:E.
    + rewrite (Hr st0 eq_refl), Hj, Hm. lia.
    + apply nth_error_None in E.
      assert (S k0 < length p) by (apply nth_error_Some; congruence). lia.
Qed.

Lemma trace_mono : forall p ts k1 k2, k1 <= k2 -> trace p k1 ts <= trace p k2 ts.
Proof.
  unfold trace. intros p ts. induction ts as [| s ts IH]; intros k1 k2 H; simpl; [exact H |].
  apply IH, advance_mono, H.
Qed.

Lemma trace_app_le : forall p r ts k1 k2, k1 <= k2 -> trace p k1 ts <= trace (p ++ r) k2 ts.
Proof.
  unfold trace. intros p r ts. induction ts as [| s ts IH]; intros k1 k2 H; simpl; [exact H |].
  apply IH. eapply Nat.le_trans; [apply advance_app_le |]. apply advance_mono, H.
Qed.

Lemma trace_window : forall p q op oq N T ts k1 k2,
  (forall i, i < N -> nth_error p (op + i) = nth_error q (oq + i)) ->
  T < N -> op <= k1 -> oq <= k2 ->
  Nat.min (k1 - op) T <= k2 - oq ->
  Nat.min (trace p k1 ts - op) T <= trace q k2 ts - oq.
Proof.
  unfold trace. intros p q op oq N T ts. induction ts as [| s ts IH]; intros k1 k2 Hag HT H1 H2 H;
    simpl; [exact H |].
  apply IH; try assumption.
  - pose proof (advance_inflate p k1 s). lia.
  - pose proof (advance_inflate q k2 s). lia.
  - eapply advance_window; eassumption.
Qed.

Lemma trace_reach : forall p s j st k0 ts k,
  In s ts -> nth_error p j = Some st -> step_matchb s st = true ->
  k0 <= k -> reach_from p s j k0 ->
  S j <= trace p k ts.
Proof.
  unfold trace. intros p s j st k0 ts. induction ts as [| x ts IH]; intros k Hin Hj Hm Hk Hr;
    [contradiction |].
  simpl. destruct Hin as [-> | Hin].
  - eapply Nat.le_trans; [eapply advance_reach; eassumption |]. apply trace_inflate.
  - apply IH; try assumption. pose proof (advance_inflate p k x). lia.
Qed.

Lemma progress_mono : forall sl inp t1 t2, t1 <= t2 -> progress sl inp t1 <= progress sl inp t2.
Proof.
  intros sl inp t1 t2 H. destruct (Nat.eq_dec t1 t2) as [-> | Hne]; [lia |].
  apply progress_monotonic. lia.
Qed.

Lemma progress_S : forall sl inp t, slide_start sl <= t ->
  progress sl inp (S t) = trace (slide_path sl) (progress sl inp t) (inp t).
Proof. intros sl inp t H. cbn [progress]. destruct (Nat.leb_spec (slide_start sl) t); [reflexivity | lia]. Qed.

Lemma progress_app_le : forall s e1 e2 p r inp t,
  progress (mkSlide s e1 p) inp t <= progress (mkSlide s e2 (p ++ r)) inp t.
Proof.
  intros s e1 e2 p r inp t. induction t as [| t IH]; [reflexivity |].
  cbn [progress slide_start slide_path]. destruct (s <=? t); [| exact IH].
  apply trace_app_le, IH.
Qed.

Lemma progress_follow : forall sp sq inp op oq N T t0,
  (forall i, i < N -> nth_error (slide_path sp) (op + i) = nth_error (slide_path sq) (oq + i)) ->
  T < N -> slide_start sp <= t0 -> slide_start sq <= t0 ->
  op <= progress sp inp t0 -> oq <= progress sq inp t0 ->
  Nat.min (progress sp inp t0 - op) T <= progress sq inp t0 - oq ->
  forall d, Nat.min (progress sp inp (t0 + d) - op) T <= progress sq inp (t0 + d) - oq.
Proof.
  intros sp sq inp op oq N T t0 Hag HT Hp Hq H1 H2 H d. induction d as [| d IH].
  - rewrite Nat.add_0_r. exact H.
  - rewrite Nat.add_succ_r, !progress_S by lia.
    pose proof (progress_mono sp inp t0 (t0 + d) ltac:(lia)).
    pose proof (progress_mono sq inp t0 (t0 + d) ltac:(lia)).
    eapply trace_window; try eassumption; lia.
Qed.

Lemma progress_reach : forall sl inp t s j st k0,
  slide_start sl <= t -> In s (inp t) ->
  nth_error (slide_path sl) j = Some st -> step_matchb s st = true ->
  k0 <= progress sl inp t -> reach_from (slide_path sl) s j k0 ->
  S j <= progress sl inp (S t).
Proof.
  intros. rewrite progress_S by assumption. eapply trace_reach; eassumption.
Qed.

(** A slide cleared on time has not been completed before its end. *)
Lemma slide_ok_before : forall sl inp t, slide_ok sl inp -> t <= slide_end sl ->
  progress sl inp t < length (slide_path sl).
Proof.
  intros sl inp t [H _] Ht. pose proof (progress_mono sl inp t (slide_end sl) Ht). lia.
Qed.

(** Some touch during a slide clears or skips its first step. *)
Definition first_stepb (p : list step) (s : sensor) : bool :=
  match nth_error p 0 with Some st => step_matchb s st | None => false end
  || match nth_error p 1 with Some st => step_matchb s st | None => false end.

Lemma trace_zero : forall p ts,
  existsb (first_stepb p) ts = false -> trace p 0 ts = 0.
Proof.
  unfold trace. intros p ts. induction ts as [| s ts IH]; intros H; simpl; [reflexivity |].
  simpl in H. apply orb_false_iff in H. destruct H as [H1 H2].
  unfold first_stepb in H1. apply orb_false_iff in H1. destruct H1 as [Ha Hb].
  replace (advance p 0 s) with 0; [apply IH, H2 |].
  unfold advance. destruct (nth_error p 0) as [st |]; [| reflexivity].
  rewrite Ha. destruct (nth_error p 1) as [st' |]; [rewrite Hb |]; reflexivity.
Qed.

Lemma first_touch_upto : forall sl inp n,
  (exists t s, slide_start sl <= t < slide_start sl + n /\ In s (inp t) /\
               first_stepb (slide_path sl) s = true)
  \/ progress sl inp (slide_start sl + n) = 0.
Proof.
  intros sl inp n. induction n as [| n IH].
  - right. apply progress_before. lia.
  - destruct IH as [[t [s [Ht Hs]]] | IH]; [left; exists t, s; split; [lia | exact Hs] |].
    destruct (existsb (first_stepb (slide_path sl)) (inp (slide_start sl + n))) eqn:E.
    + left. apply existsb_exists in E. destruct E as [s [Hs Hm]].
      exists (slide_start sl + n), s. split; [lia | split; assumption].
    + right. rewrite Nat.add_succ_r, progress_S, IH by lia. apply trace_zero, E.
Qed.

Lemma first_touch : forall sl inp,
  slide_ok sl inp -> slide_start sl <= slide_end sl -> slide_path sl <> [] ->
  exists t s, slide_start sl <= t <= slide_end sl /\ In s (inp t) /\
              first_stepb (slide_path sl) s = true.
Proof.
  intros sl inp [_ Hok] Hse Hp.
  destruct (first_touch_upto sl inp (S (slide_end sl - slide_start sl)))
    as [[t [s [Ht Hs]]] | H0].
  - exists t, s. split; [lia | exact Hs].
  - replace (slide_start sl + S (slide_end sl - slide_start sl)) with (S (slide_end sl)) in H0 by lia.
    rewrite H0 in Hok. destruct (slide_path sl); [contradiction | discriminate].
Qed.

(** Paths and notes of [reduce f]. *)

Lemma nth_rep : forall n m r (R : list step), m < n -> r < 6 ->
  nth_error (rep n loop_steps ++ R) (6 * m + r) = nth_error loop_steps r.
Proof.
  induction n as [| n IH]; intros m r R Hm Hr; [lia |]. cbn [rep]. rewrite <- app_assoc.
  destruct m as [| m].
  - rewrite Nat.mul_0_r, Nat.add_0_l, nth_error_app1 by (simpl; lia). reflexivity.
  - rewrite nth_error_app2 by (simpl; lia). simpl length.
    replace (6 * S m + r - 6) with (6 * m + r) by lia. apply IH; lia.
Qed.

Lemma in_touch_seq : forall ss t0 k s t,
  nth_error ss k = Some s -> t = t0 + k -> In (touch_at t s) (touch_seq t0 ss).
Proof.
  induction ss as [| x ss IH]; intros t0 k s t Hk Ht; [destruct k; discriminate |].
  destruct k as [| k]; cbn [touch_seq In nth_error] in *.
  - left. injection Hk as ->. subst. f_equal. f_equal. lia.
  - right. apply (IH (S t0) k); [exact Hk | lia].
Qed.

Lemma enumerate_In :
  forall {X} (l : list X) i x, nth_error l i = Some x -> In (i, x) (enumerate l).
Proof.
  intros X l. unfold enumerate.
  assert (H : forall s i x, nth_error l i = Some x -> In (s + i, x) (combine (seq s (length l)) l)).
  { induction l as [| y l IH]; intros s i x Hi; [destruct i; discriminate |].
    destruct i as [| i]; cbn [nth_error length seq combine In] in Hi |- *.
    - injection Hi as ->. left. f_equal. lia.
    - right. replace (s + S i) with (S s + i) by lia. apply IH, Hi. }
  intros i x Hi. apply (H 0), Hi.
Qed.

Definition sep (n : nat) : slide := mkSlide 1 (100 * n) (Single A4 :: rep n loop_steps).

Lemma sep_nth : forall n m r, m < n -> r < 6 ->
  nth_error (slide_path (sep n)) (1 + 6 * m + r) = nth_error loop_steps r.
Proof.
  intros n m r Hm Hr. unfold sep. cbn [slide_path].
  replace (1 + 6 * m + r) with (S (6 * m + r)) by lia. cbn [nth_error].
  rewrite <- (app_nil_r (rep n loop_steps)). apply nth_rep; assumption.
Qed.

Lemma sep_length : forall n, length (slide_path (sep n)) = 6 * n + 1.
Proof. intros n. unfold sep. cbn [slide_path length]. rewrite rep_length. simpl. lia. Qed.

Lemma sep_extend : forall n m, n <= m ->
  slide_path (sep m) = slide_path (sep n) ++ rep (m - n) loop_steps.
Proof.
  intros n m H. unfold sep. cbn [slide_path].
  rewrite <- app_comm_cons, <- rep_app. do 3 f_equal. lia.
Qed.

(** A literal's slide, as built by [occurrence]. *)
Definition lit_slide (f : cnf) (j i : nat) (l : literal) : slide :=
  let vb := lit_var l * 2 + 1 in
  let cb := clause_batch f j in
  mkSlide (vb * 100 + 10) ((cb + 1) * 100 + 50)
          (prefix_steps l ++ rep (cb - vb) loop_steps ++ tail_steps i).

Lemma lit_nth_loop : forall l L T m r, m < L -> r < 6 ->
  nth_error (prefix_steps l ++ rep L loop_steps ++ T) (4 + (6 * m + r)) = nth_error loop_steps r.
Proof.
  intros l L T m r Hm Hr. rewrite nth_error_app2 by (rewrite prefix_length; lia).
  rewrite prefix_length. replace (4 + (6 * m + r) - 4) with (6 * m + r) by lia.
  apply nth_rep; assumption.
Qed.

Lemma lit_nth_tail : forall l L T r,
  nth_error (prefix_steps l ++ rep L loop_steps ++ T) (4 + 6 * L + r) = nth_error T r.
Proof.
  intros l L T r. rewrite nth_error_app2 by (rewrite prefix_length; lia).
  rewrite prefix_length, nth_error_app2 by (rewrite rep_length; simpl; lia).
  rewrite rep_length. f_equal. simpl. lia.
Qed.

(** The assignment read off an input: [v] is false iff [B2] is touched
    while variable [v]'s literals are waiting on their prefix. *)
Definition sound_assignment (f : cnf) (inp : input) : assignment := fun v =>
  negb (existsb (fun t => existsb (sensor_eqb B2) (inp t)) (seq (100 * (v * 2 + 1) + 10) 30)).

Section Sound.

Variable f : cnf.
Variable inp : input.
Hypothesis Hf : is_3cnf f.
Hypothesis Hap : Forall (note_ok inp) (reduce f).

Notation K := (num_batches f).
Notation a := (sound_assignment f inp).

(** Notes of the chart. *)

Lemma ok_in : forall n, In n (reduce f) -> note_ok inp n.
Proof. intros n H. eapply Forall_forall; eauto. Qed.

Lemma touch_in : forall t s, In (touch_at t s) (reduce f) -> In s (inp t).
Proof. intros t s H. apply ok_in in H. exact H. Qed.

Lemma sep_in : forall n, 1 <= n <= K ->
  In (slide_of 1 (batch_start n) P4 (rep n loop)) (reduce f) /\
  In (touch_at (batch_start n - 1) A4) (reduce f).
Proof.
  intros n Hn. unfold reduce.
  split; apply in_or_app; left; unfold separators; apply in_flat_map; exists n;
    (split; [apply in_seq; lia | cbn [In]; tauto]).
Qed.

Lemma sel_in : forall v x, v < num_vars f -> In x (selection f v) -> In x (reduce f).
Proof.
  intros v x Hv Hx. unfold reduce. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. left. apply in_flat_map. exists v. split; [apply in_seq; lia | exact Hx].
Qed.

Lemma clause_in_reduce : forall j c x,
  nth_error f j = Some c -> In x (clause_gadget f j c) -> In x (reduce f).
Proof.
  intros j c x Hj Hx. unfold reduce. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. right. apply in_flat_map. exists (j, c).
  split; [apply enumerate_In, Hj | exact Hx].
Qed.

Lemma occ_in : forall j c i l,
  nth_error f j = Some c -> nth_error c i = Some l -> In (occurrence f j i l) (reduce f).
Proof.
  intros j c i l Hj Hi. unfold reduce. apply in_or_app. right. apply in_or_app. left.
  unfold occurrences. apply in_flat_map. exists (j, c). split; [apply enumerate_In, Hj |].
  apply in_map_iff. exists (i, l). split; [reflexivity | apply enumerate_In, Hi].
Qed.

(** Separators. *)

Lemma sep_ok : forall n, 1 <= n <= K -> slide_ok (sep n) inp.
Proof.
  intros n Hn. destruct (sep_in n Hn) as [H _]. apply ok_in in H.
  unfold slide_of in H. rewrite separator_path in H by lia. exact H.
Qed.

Lemma sep_complete : forall n, 1 <= n <= K -> progress (sep n) inp (S (100 * n)) = 6 * n + 1.
Proof. intros n Hn. destruct (sep_ok n Hn) as [_ H]. rewrite sep_length in H. exact H. Qed.

(** The [A4] one timestep before separator [n] ends keeps it at most at
    [C] in its last loop until then. *)
Lemma sep_guard : forall n, 1 <= n <= K -> progress (sep n) inp (100 * n - 1) <= 6 * n - 2.
Proof.
  intros n Hn.
  destruct (Nat.le_gt_cases (progress (sep n) inp (100 * n - 1)) (6 * n - 2)) as [H | H]; [exact H |].
  exfalso.
  assert (HA4 : In A4 (inp (100 * n - 1))) by (apply touch_in, (sep_in n Hn)).
  assert (Hj : nth_error (slide_path (sep n)) (6 * n) = Some (Single A4)).
  { replace (6 * n) with (1 + 6 * (n - 1) + 5) by lia. rewrite sep_nth by lia. reflexivity. }
  assert (Hj' : nth_error (slide_path (sep n)) (6 * n - 1) = Some (Single B4)).
  { replace (6 * n - 1) with (1 + 6 * (n - 1) + 4) by lia. rewrite sep_nth by lia. reflexivity. }
  pose proof (progress_reach (sep n) inp (100 * n - 1) A4 (6 * n) _ (6 * n - 1)
                ltac:(cbn; lia) HA4 Hj eq_refl ltac:(lia)) as R.
  replace (S (100 * n - 1)) with (100 * n) in R by lia.
  pose proof (slide_ok_before (sep n) inp (100 * n) (sep_ok n Hn) ltac:(cbn; lia)) as B.
  rewrite sep_length in B.
  assert (S (6 * n) <= progress (sep n) inp (100 * n)); [| lia].
  apply R. right. split; [lia |]. intros st Hst. rewrite Hj' in Hst. injection Hst as <-. reflexivity.
Qed.

(** The last separator is at least as far along as any other ... *)
Lemma longest_ge : forall n t, 1 <= n <= K -> progress (sep n) inp t <= progress (sep K) inp t.
Proof.
  intros n t Hn. pose proof (sep_extend n K ltac:(lia)) as Hp.
  change (sep K) with (mkSlide 1 (100 * K) (slide_path (sep K))).
  change (sep n) with (mkSlide 1 (100 * n) (slide_path (sep n))).
  rewrite Hp. apply progress_app_le.
Qed.

(** ... and agrees with separator [n] until it reaches [B4] in its last
    loop. *)
Lemma longest_le : forall n t, 1 <= n <= K ->
  Nat.min (progress (sep K) inp t) (6 * n - 1) <= progress (sep n) inp t.
Proof.
  intros n t Hn.
  destruct (Nat.le_gt_cases t 1) as [Ht | Ht].
  - rewrite !progress_before by (cbn; lia). lia.
  - assert (Hag : forall i, i < 6 * n + 1 ->
              nth_error (slide_path (sep K)) (0 + i) = nth_error (slide_path (sep n)) (0 + i)).
    { intros i Hi. rewrite (sep_extend n K) by lia. apply nth_error_app1. rewrite sep_length. lia. }
    pose proof (progress_follow (sep K) (sep n) inp 0 0 (6 * n + 1) (6 * n - 1) 1 Hag
                  ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as W.
    rewrite !progress_before in W by (cbn; lia).
    specialize (W ltac:(lia) (t - 1)). replace (1 + (t - 1)) with t in W by lia. lia.
Qed.

(** The selection and clause gadgets. *)

Lemma selection_touches : forall v, v < num_vars f ->
  let b := 100 * (v * 2 + 1) in
  In A4 (inp (b + 40)) /\ In A5 (inp (b + 41)) /\ In A6 (inp (b + 42)) /\ In B6 (inp (b + 43)).
Proof.
  intros v Hv b.
  repeat split; apply touch_in, (sel_in v _ Hv); unfold selection.
  - apply in_or_app. left. right. left. reflexivity.
  - apply in_or_app. right. apply in_or_app. left.
    apply (in_touch_seq _ _ 0); [reflexivity | unfold b, batch_len, var_batch; lia].
  - apply in_or_app. right. apply in_or_app. left.
    apply (in_touch_seq _ _ 1); [reflexivity | unfold b, batch_len, var_batch; lia].
  - apply in_or_app. right. apply in_or_app. left.
    apply (in_touch_seq _ _ 2); [reflexivity | unfold b, batch_len, var_batch; lia].
Qed.

Lemma two_v_seven : forall v, v < num_vars f ->
  let b := 100 * (v * 2 + 1) in
  slide_ok (mkSlide (b + 20) (b + 30) [A2; B2; C; B7; A7]%slide) inp.
Proof.
  intros v Hv b.
  change (note_ok inp (Slide (mkSlide (b + 20) (b + 30) [A2; B2; C; B7; A7]%slide))).
  apply ok_in, (sel_in v _ Hv). unfold selection.
  apply in_or_app. left. left. reflexivity.
Qed.

Lemma clause_touches : forall j c, nth_error f j = Some c ->
  let b := 100 * clause_batch f j in
  In A5 (inp (b + 11)) /\ In A6 (inp (b + 12)) /\ In A7 (inp (b + 13)) /\
  In B7 (inp (b + 14)) /\ In B8 (inp (b + 15)) /\ In A3 (inp (b + 40)).
Proof.
  intros j c Hj b.
  repeat split; apply touch_in, (clause_in_reduce j c _ Hj); unfold clause_gadget.
  - apply in_or_app; left. apply (in_touch_seq _ _ 1); [reflexivity | unfold b, batch_len; lia].
  - apply in_or_app; left. apply (in_touch_seq _ _ 2); [reflexivity | unfold b, batch_len; lia].
  - apply in_or_app; left. apply (in_touch_seq _ _ 3); [reflexivity | unfold b, batch_len; lia].
  - apply in_or_app; left. apply (in_touch_seq _ _ 4); [reflexivity | unfold b, batch_len; lia].
  - apply in_or_app; left. apply (in_touch_seq _ _ 5); [reflexivity | unfold b, batch_len; lia].
  - apply in_or_app. right. right. left. reflexivity.
Qed.

Lemma eight_two : forall j c, nth_error f j = Some c ->
  let b := 100 * clause_batch f j in
  slide_ok (mkSlide (b + 20) (b + 30) [A8; A1 // B1; A2]%slide) inp.
Proof.
  intros j c Hj b.
  change (note_ok inp (Slide (mkSlide (b + 20) (b + 30) [A8; A1 // B1; A2]%slide))).
  apply ok_in, (clause_in_reduce j c _ Hj). unfold clause_gadget.
  apply in_or_app. right. left. reflexivity.
Qed.


(** Literal slides. *)

Lemma lit_ok : forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  slide_ok (lit_slide f j i l) inp.
Proof.
  intros j c i l Hj Hi. pose proof (ok_in _ (occ_in j c i l Hj Hi)) as H.
  unfold occurrence, slide_of, var_batch, batch_len in H. cbv zeta in H.
  change (match l with Pos v => v | Neg v => v end) with (lit_var l) in H.
  rewrite literal_path in H. exact H.
Qed.

Lemma lit_bounds : forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  lit_var l < num_vars f /\ lit_var l * 2 + 1 + 2 <= clause_batch f j /\ clause_batch f j + 1 <= K.
Proof.
  intros j c i l Hj Hi.
  assert (Hv : lit_var l < num_vars f)
    by (apply (lit_var_bound f c); eapply nth_error_In; eauto).
  assert (Hjl : j < num_clauses f) by (apply nth_error_Some; congruence).
  unfold clause_batch, num_batches. lia.
Qed.

Lemma lit_start : forall j i l, slide_start (lit_slide f j i l) = 100 * (lit_var l * 2 + 1) + 10.
Proof. intros. unfold lit_slide. cbn [slide_start]. lia. Qed.

Lemma lit_end : forall j i l, slide_end (lit_slide f j i l) = 100 * clause_batch f j + 150.
Proof. intros. unfold lit_slide. cbn [slide_end]. lia. Qed.

Lemma lit_prefix_step : forall j i l r, r < 4 ->
  nth_error (slide_path (lit_slide f j i l)) r = nth_error (prefix_steps l) r.
Proof.
  intros j i l r Hr. unfold lit_slide. cbn [slide_path].
  apply nth_error_app1. rewrite prefix_length. exact Hr.
Qed.

Lemma lit_loop_step : forall j i l m r k, k = 4 + 6 * m + r ->
  m < clause_batch f j - (lit_var l * 2 + 1) -> r < 6 ->
  nth_error (slide_path (lit_slide f j i l)) k = nth_error loop_steps r.
Proof.
  intros j i l m r k -> Hm Hr. unfold lit_slide. cbn [slide_path].
  rewrite <- Nat.add_assoc. apply lit_nth_loop; assumption.
Qed.

Lemma lit_tail_step : forall j i l r k,
  k = 4 + 6 * (clause_batch f j - (lit_var l * 2 + 1)) + r ->
  nth_error (slide_path (lit_slide f j i l)) k = nth_error (tail_steps i) r.
Proof. intros j i l r k ->. unfold lit_slide. cbn [slide_path]. apply lit_nth_tail. Qed.

Lemma lit_length : forall j i l,
  length (slide_path (lit_slide f j i l))
  = 4 + 6 * (clause_batch f j - (lit_var l * 2 + 1)) + length (tail_steps i).
Proof.
  intros. unfold lit_slide. cbn [slide_path].
  rewrite !length_app, prefix_length, rep_length. simpl. lia.
Qed.

(** Lower bounds on progress from forced touches. *)

Lemma step_lb : forall sl t s r st k0 t',
  slide_start sl <= t -> In s (inp t) -> nth_error (slide_path sl) r = Some st ->
  step_matchb s st = true -> k0 <= progress sl inp t -> reach_from (slide_path sl) s r k0 ->
  S t <= t' -> S r <= progress sl inp t'.
Proof.
  intros. eapply Nat.le_trans; [eapply progress_reach; eassumption |].
  apply progress_mono. assumption.
Qed.

Lemma lb_mono : forall sl k k' t1 t2,
  k <= progress sl inp t1 -> t1 <= t2 -> k' <= k -> k' <= progress sl inp t2.
Proof. intros. pose proof (progress_mono sl inp t1 t2 ltac:(assumption)). lia. Qed.

(** A false literal's prefix is touched during its selection batch:
    [B2] for [Pos] (that is what makes it false), [A2] for [Neg] (2v7
    then needs [A2], since [B2] is not touched). *)
Lemma lit_prefix_early : forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  lit_eval a l = false ->
  2 <= progress (lit_slide f j i l) inp (100 * (lit_var l * 2 + 1) + 40).
Proof.
  intros j c i l Hj Hi Hl.
  destruct (lit_bounds j c i l Hj Hi) as [Hv _].
  assert (Hp0 : nth_error (slide_path (lit_slide f j i l)) 0 = Some (Single A1))
    by (rewrite lit_prefix_step by lia; destruct l; reflexivity).
  assert (Hpre : exists t, 100 * (lit_var l * 2 + 1) + 10 <= t < 100 * (lit_var l * 2 + 1) + 40 /\
                 match l with Pos _ => In B2 (inp t) | Neg _ => In A2 (inp t) end).
  { destruct l as [x | x]; cbn [lit_eval lit_var] in Hl |- *; unfold sound_assignment in Hl;
      cbv beta in Hl.
    - apply negb_false_iff, existsb_exists in Hl. destruct Hl as [t [Ht Hs]].
      apply existsb_exists in Hs. destruct Hs as [s [Hs Hb]].
      unfold sensor_eqb in Hb. destruct (sensor_eq_dec B2 s) as [<- |]; [| discriminate].
      apply in_seq in Ht. exists t. split; [lia | exact Hs].
    - apply negb_false_iff, negb_true_iff in Hl.
      pose proof (two_v_seven x Hv) as H27. cbv zeta in H27.
      destruct (first_touch _ inp H27 ltac:(cbn; lia) ltac:(discriminate))
        as [t [s [Ht [Hs Hfs]]]].
      cbn [slide_start slide_end] in Ht. exists t. split; [lia |].
      destruct s as [[] | [] | ]; try (vm_compute in Hfs; discriminate); [exact Hs |].
      exfalso. apply Bool.diff_true_false. rewrite <- Hl. symmetry.
      apply existsb_exists. exists t. split; [apply in_seq; lia |].
      apply existsb_exists. exists B2. split; [exact Hs | reflexivity]. }
  destruct Hpre as [t [Ht Hs]].
  destruct l as [x | x];
    (eapply (step_lb _ t _ 1 _ 0);
     [rewrite lit_start; lia | exact Hs | rewrite lit_prefix_step by lia; reflexivity
     | reflexivity | lia
     | right; split; [reflexivity | intros st; rewrite Hp0; intros [= <-]; reflexivity]
     | lia]).
Qed.

(** ... so it enters the loop at [b+40], and the sync touches move it to
    [C]. *)
Lemma lit_entry : forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  lit_eval a l = false ->
  7 <= progress (lit_slide f j i l) inp (100 * (lit_var l * 2 + 1) + 44).
Proof.
  intros j c i l Hj Hi Hl.
  destruct (lit_bounds j c i l Hj Hi) as [Hv [Hvc _]].
  pose proof (lit_prefix_early j c i l Hj Hi Hl) as H2.
  pose proof (selection_touches _ Hv) as HT. cbv zeta in HT.
  destruct HT as [T4 [T5 [T6 TB6]]].
  pose proof (lit_start j i l) as Hst.
  assert (H4 : 4 <= progress (lit_slide f j i l) inp (100 * (lit_var l * 2 + 1) + 41)).
  { apply (step_lb _ (100 * (lit_var l * 2 + 1) + 40) A4 3 (Single A4) 2);
      [lia | exact T4 | rewrite lit_prefix_step by lia; destruct l; reflexivity | reflexivity
      | exact H2 | | lia].
    right. split; [reflexivity |]. intros st. rewrite lit_prefix_step by lia.
    destruct l; intros [= <-]; reflexivity. }
  assert (H5 : 5 <= progress (lit_slide f j i l) inp (100 * (lit_var l * 2 + 1) + 42)).
  { apply (step_lb _ (100 * (lit_var l * 2 + 1) + 41) A5 4 (Single A5) 4);
      [lia | exact T5 | rewrite (lit_loop_step j i l 0 0) by lia; reflexivity | reflexivity
      | exact H4 | left; lia | lia]. }
  assert (H6 : 6 <= progress (lit_slide f j i l) inp (100 * (lit_var l * 2 + 1) + 43)).
  { apply (step_lb _ (100 * (lit_var l * 2 + 1) + 42) A6 5 (Single A6) 5);
      [lia | exact T6 | rewrite (lit_loop_step j i l 0 1) by lia; reflexivity | reflexivity
      | exact H5 | left; lia | lia]. }
  apply (step_lb _ (100 * (lit_var l * 2 + 1) + 43) B6 6 (Single B6) 6);
    [lia | exact TB6 | rewrite (lit_loop_step j i l 0 2) by lia; reflexivity | reflexivity
    | exact H6 | left; lia | lia].
Qed.

(** The heart of soundness: a false literal stays in phase with the
    longest separator (it can only get ahead), so it reaches its tail
    by the clause's batch. *)
Lemma lit_early_clause : forall j c i l, nth_error f j = Some c -> nth_error c i = Some l ->
  lit_eval a l = false ->
  4 + 6 * (clause_batch f j - (lit_var l * 2 + 1))
  <= progress (lit_slide f j i l) inp (S (100 * clause_batch f j)).
Proof.
  intros j c i l Hj Hi Hl.
  destruct (lit_bounds j c i l Hj Hi) as [Hv [Hvc HcK]].
  pose proof (lit_entry j c i l Hj Hi Hl) as H7.
  pose proof (lit_start j i l) as Hst.
  (* The separators are at most at [C] when the literal is. *)
  pose proof (sep_guard (lit_var l * 2 + 2) ltac:(lia)) as G.
  pose proof (progress_mono (sep (lit_var l * 2 + 2)) inp (100 * (lit_var l * 2 + 1) + 44)
                (100 * (lit_var l * 2 + 2) - 1) ltac:(lia)) as G1.
  pose proof (longest_le (lit_var l * 2 + 2) (100 * (lit_var l * 2 + 1) + 44) ltac:(lia)) as G2.
  (* ... and at least in that loop. *)
  pose proof (sep_complete (lit_var l * 2 + 1) ltac:(lia)) as S1.
  pose proof (progress_mono (sep (lit_var l * 2 + 1)) inp (S (100 * (lit_var l * 2 + 1)))
                (100 * (lit_var l * 2 + 1) + 44) ltac:(lia)) as S2.
  pose proof (longest_ge (lit_var l * 2 + 1) (100 * (lit_var l * 2 + 1) + 44) ltac:(lia)) as S3.
  (* At the clause, the longest separator has finished loop [cb]. *)
  pose proof (sep_complete (clause_batch f j) ltac:(lia)) as C1.
  pose proof (longest_ge (clause_batch f j) (S (100 * clause_batch f j)) ltac:(lia)) as C2.
  assert (Hag : forall i0, i0 < 6 * (clause_batch f j - (lit_var l * 2 + 1)) + 2 ->
            nth_error (slide_path (sep K)) (1 + 6 * (lit_var l * 2 + 1) + i0)
            = nth_error (slide_path (lit_slide f j i l)) (4 + i0)).
  { intros i0 Hi0.
    destruct (Nat.lt_ge_cases i0 (6 * (clause_batch f j - (lit_var l * 2 + 1)))) as [Hlt | Hge].
    - pose proof (Nat.div_mod_eq i0 6). pose proof (Nat.mod_upper_bound i0 6 ltac:(lia)).
      rewrite (lit_loop_step j i l (i0 / 6) (i0 mod 6)) by lia.
      replace (1 + 6 * (lit_var l * 2 + 1) + i0)
        with (1 + 6 * (lit_var l * 2 + 1 + i0 / 6) + i0 mod 6) by lia.
      apply sep_nth; lia.
    - rewrite (lit_tail_step j i l (i0 - 6 * (clause_batch f j - (lit_var l * 2 + 1)))) by lia.
      replace (1 + 6 * (lit_var l * 2 + 1) + i0)
        with (1 + 6 * clause_batch f j + (i0 - 6 * (clause_batch f j - (lit_var l * 2 + 1))))
        by lia.
      rewrite sep_nth by lia.
      destruct (i0 - 6 * (clause_batch f j - (lit_var l * 2 + 1))) as [| [| r]] eqn:E; [| | lia];
        destruct i as [| [| i]]; reflexivity. }
  pose proof (progress_follow (sep K) (lit_slide f j i l) inp
                (1 + 6 * (lit_var l * 2 + 1)) 4
                (6 * (clause_batch f j - (lit_var l * 2 + 1)) + 2)
                (6 * (clause_batch f j - (lit_var l * 2 + 1)))
                (100 * (lit_var l * 2 + 1) + 44) Hag ltac:(lia) ltac:(cbn; lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia)
                (S (100 * clause_batch f j) - (100 * (lit_var l * 2 + 1) + 44))) as W.
  replace (100 * (lit_var l * 2 + 1) + 44 + (S (100 * clause_batch f j) - (100 * (lit_var l * 2 + 1) + 44)))
    with (S (100 * clause_batch f j)) in W by lia.
  lia.
Qed.

(** An early literal at clause position [i] is completed too soon by the
    sensor 8-2 offers for that position. *)
Lemma tail_contra : forall sl base i b t s,
  (forall r, nth_error (slide_path sl) (base + r) = nth_error (tail_steps i) r) ->
  length (slide_path sl) = base + length (tail_steps i) ->
  slide_start sl <= b + 1 -> b + 41 <= slide_end sl -> slide_ok sl inp ->
  base <= progress sl inp (S b) ->
  In A5 (inp (b + 11)) /\ In A6 (inp (b + 12)) /\ In A7 (inp (b + 13)) /\
  In B7 (inp (b + 14)) /\ In B8 (inp (b + 15)) /\ In A3 (inp (b + 40)) ->
  b + 20 <= t <= b + 30 -> In s (inp t) ->
  s = match i with 0 => A8 | 1 => A1 | _ => B1 end ->
  False.
Proof.
  intros sl base i b t s Hp Hlen Hst Hend Hok H0 [T5 [T6 [T7 [TB7 [TB8 TA3]]]]] Ht Hs ->.
  assert (Hr : forall r st, nth_error (tail_steps i) r = Some st ->
                 nth_error (slide_path sl) (base + r) = Some st)
    by (intros r st E; rewrite Hp; exact E).
  assert (H1 : S (base + 0) <= progress sl inp (b + 12)).
  { apply (step_lb _ (b + 11) A5 _ (Single A5) base);
      [lia | exact T5 | apply Hr; destruct i as [| [|]]; reflexivity | reflexivity
      | eapply lb_mono; [exact H0 | lia | lia] | left; lia | lia]. }
  assert (H2 : S (base + 1) <= progress sl inp (b + 13)).
  { apply (step_lb _ (b + 12) A6 _ (Single A6) (base + 1));
      [lia | exact T6 | apply Hr; destruct i as [| [|]]; reflexivity | reflexivity
      | lia | left; lia | lia]. }
  pose proof (slide_ok_before sl inp (b + 41) Hok Hend) as Hlt. rewrite Hlen in Hlt.
  destruct i as [| [| i]]; cbn [tail_steps length] in Hlen, Hlt.
  - (* A8 *)
    assert (H3 : S (base + 2) <= progress sl inp (b + 14)).
    { apply (step_lb _ (b + 13) A7 _ (Single A7) (base + 2));
        [lia | exact T7 | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H2 | lia | lia]
        | left; lia | lia]. }
    assert (S (base + 3) <= progress sl inp (b + 41)); [| lia].
    apply (step_lb _ t A8 _ (Single A8) (base + 3));
      [lia | exact Hs | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H3 | lia | lia]
      | left; lia | lia].
  - (* A1 *)
    assert (H3 : S (base + 2) <= progress sl inp (b + 15)).
    { apply (step_lb _ (b + 14) B7 _ (Single B7) (base + 2));
        [lia | exact TB7 | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H2 | lia | lia]
        | left; lia | lia]. }
    assert (H4 : S (base + 3) <= progress sl inp (b + 16)).
    { apply (step_lb _ (b + 15) B8 _ (Single B8) (base + 3));
        [lia | exact TB8 | apply Hr; reflexivity | reflexivity | lia | left; lia | lia]. }
    assert (S (base + 4) <= progress sl inp (b + 41)); [| lia].
    apply (step_lb _ t A1 _ (Single A1) (base + 4));
      [lia | exact Hs | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H4 | lia | lia]
      | left; lia | lia].
  - (* B1, then A3 *)
    assert (H3 : S (base + 2) <= progress sl inp (b + 14)).
    { apply (step_lb _ (b + 13) A7 _ (Single A7) (base + 2));
        [lia | exact T7 | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H2 | lia | lia]
        | left; lia | lia]. }
    assert (H4 : S (base + 3) <= progress sl inp (b + 16)).
    { apply (step_lb _ (b + 15) B8 _ (Single B8) (base + 3));
        [lia | exact TB8 | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H3 | lia | lia]
        | left; lia | lia]. }
    assert (H5 : S (base + 4) <= progress sl inp (b + 40)).
    { apply (step_lb _ t B1 _ (Single B1) (base + 4));
        [lia | exact Hs | apply Hr; reflexivity | reflexivity | eapply lb_mono; [exact H4 | lia | lia]
        | left; lia | lia]. }
    assert (S (base + 6) <= progress sl inp (b + 41)); [| lia].
    apply (step_lb _ (b + 40) A3 _ (Single A3) (base + 5));
      [lia | exact TA3 | apply Hr; reflexivity | reflexivity | lia | | lia].
    right. split; [lia |]. intros st. rewrite Hp. intros [= <-]. reflexivity.
Qed.

(** Every clause has a true literal: 8-2 needs [A8], [A1] or [B1], and
    the literal at that position must not be early. *)
Lemma clause_sat : forall j c, nth_error f j = Some c -> clause_eval a c = true.
Proof.
  intros j c Hj.
  assert (H3 : length c = 3)
    by (eapply Forall_forall in Hf; [exact Hf | eapply nth_error_In; eauto]).
  pose proof (eight_two j c Hj) as H82. cbv zeta in H82.
  destruct (first_touch _ inp H82 ltac:(cbn; lia) ltac:(discriminate)) as [t [s [Ht [Hs Hfs]]]].
  cbn [slide_start slide_end] in Ht.
  pose proof (clause_touches j c Hj) as HT. cbv zeta in HT.
  assert (Hpos : exists i, i < 3 /\ s = match i with 0 => A8 | 1 => A1 | _ => B1 end).
  { destruct s as [[] | [] | ]; try (vm_compute in Hfs; discriminate).
    - exists 1. split; [lia | reflexivity].
    - exists 0. split; [lia | reflexivity].
    - exists 2. split; [lia | reflexivity]. }
  destruct Hpos as [i [Hi3 Hsi]].
  destruct (nth_error c i) as [l |] eqn:Hl; [| apply nth_error_None in Hl; lia].
  unfold clause_eval. apply existsb_exists. exists l. split; [eapply nth_error_In; eauto |].
  destruct (lit_eval a l) eqn:E; [reflexivity | exfalso].
  destruct (lit_bounds j c i l Hj Hl) as [Hv [Hvc HcK]].
  apply (tail_contra (lit_slide f j i l) (4 + 6 * (clause_batch f j - (lit_var l * 2 + 1))) i
           (100 * clause_batch f j) t s).
  - intros r. apply lit_tail_step. reflexivity.
  - apply lit_length.
  - rewrite lit_start. lia.
  - rewrite lit_end. lia.
  - apply (lit_ok j c); assumption.
  - apply (lit_early_clause j c); assumption.
  - exact HT.
  - lia.
  - exact Hs.
  - exact Hsi.
Qed.

End Sound.

Theorem reduce_sound :
  forall f, is_3cnf f -> can_ap (reduce f) -> satisfiable f.
Proof.
  intros f Hf [inp Hap]. exists (sound_assignment f inp).
  unfold cnf_eval. apply forallb_forall. intros c Hc.
  apply In_nth_error in Hc. destruct Hc as [j Hj].
  apply (clause_sat f inp Hf Hap j c Hj).
Qed.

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
    [A4] one timestep before each batch ends kills parking that lasts
    until then; the examples below are all caught by it. *)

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
