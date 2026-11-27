(** * Reduction from 3SAT

    [reduce f] builds a chart that can be APed iff [f] is satisfiable.

    Layout (following [Minimal]): time is split into batches of
    [batch_len] timesteps, and separator slides force one core loop per
    batch.  Each variable gets a selection window; each clause gets a
    clause window after every selection has finished.

    Every TODO below is a placeholder that compiles; fill them in, then
    use [check] at the bottom to test honest play on small formulas. *)

From Stdlib Require Import List Arith Bool Lia.
From NPSlides Require Import Sensor Slide Chart AP Build Autoplay SAT.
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

Theorem reduce_complete :
  forall f, is_3cnf f -> satisfiable f -> can_ap (reduce f).
Proof.
  intros f Hf [a Ha].
  exists (honest_autoplay f a).
  unfold reduce.
  repeat rewrite Forall_app.
  repeat split.
  all: apply Forall_forall; intros.
  (** Separators *)
  - apply in_flat_map in H. destruct H as [n [Hn Hx]]. simpl in Hx.
    destruct Hx as [<- | [<- | []]].
    + shelve.
    + simpl. unfold honest_autoplay, honest_events.
      rewrite touch_ok_app. left.
      unfold separator_events. apply touch_ok_flat_map.
      rewrite Exists_exists. exists n.
      split. apply Hn.
      apply touch_ok_in_choices with (l1 := []).
Admitted.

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
