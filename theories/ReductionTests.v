(** * Tests of the reduction

    Honest play and attacks on small formulas, checked by computation.
    This is the slow part of the build. *)

From Stdlib Require Import List Arith Bool Lia.
From NPSlides Require Import Sensor Slide Shapes Chart AP Build Autoplay SAT Reduction.
Import ListNotations.

(** Proves [a = b] by computation.  Unlike [vm_compute; reflexivity],
    this leaves the computation to the kernel at [Qed], so it runs once
    rather than twice. *)
Ltac vm_refl := match goal with |- _ = ?b => vm_cast_no_check (@eq_refl _ b) end.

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
Proof. vm_refl. Qed.

Example taut_false : check f_taut (fun _ => false) = [].
Proof. vm_refl. Qed.

Example two_x0 : check f_two (fun v => v =? 0) = [].
Proof. vm_refl. Qed.

Example two_x1 : check f_two (fun v => v =? 1) = [].
Proof. vm_refl. Qed.

Example f3_sat : check f3 (fun v => negb (v =? 0)) = [].
Proof. vm_refl. Qed.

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
Proof. vm_refl. Qed.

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
Proof. vm_refl. Qed.

(** Non-satisfying assignments miss a note: the clause is answered with
    a false literal, whose slide then finishes early. *)

(** Only x1 true leaves clause 0 [(x0 \/ ~x1 \/ x2)] false. *)
Example f3_unsat_assignment : check f3 (fun v => v =? 1) = [(510, 950)].
Proof. vm_refl. Qed.

Example unsat_true : check f_unsat (fun _ => true) = [(110, 750)].
Proof. vm_refl. Qed.

Example unsat_false : check f_unsat (fun _ => false) = [(110, 550)].
Proof. vm_refl. Qed.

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
Proof. vm_refl. Qed.

(** Advance the separators by A5 A6 B6 beforehand, then C right after
    x0 enters: the separators are then past [B6] at 199. *)
Example desync_attack_C :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6; B6]); (141, [C]);
               (425, [A8]); (625, [A8])] = [(1, 200)].
Proof. vm_refl. Qed.

(** Advance the separators by A5 beforehand, then C B4 right after x0
    enters. *)
Example desync_attack_C_B4 :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5]); (141, [C; B4]);
               (425, [A8]); (625, [A8])] = [(110, 550)].
Proof. vm_refl. Qed.

(** Leave the separators one step ahead of x0 after the sync touches. *)
Example desync_attack_ahead :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6]); (140, [B6; C]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_refl. Qed.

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
Proof. vm_refl. Qed.

(** Parking separator 2 right after x0 enters the loop, which would
    leave x0 a loop behind the longer separators (late). *)
Example park_attack :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6]); (141, [B6; C; B4; A5]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_refl. Qed.

(** The same, after the sync touches. *)
Example park_after_sync :
  run f_unsat [(121, [B2]); (122, [C]); (144, [C; B4; A5]); (425, [A8]); (625, [A8])]
  = [(1, 200); (1, 800); (110, 550)].
Proof. vm_refl. Qed.

(** Parking before the [A4] at b+40 fails: that touch completes the
    parked separator. *)
Example park_before_entry :
  run f_unsat [(121, [B2]); (122, [C]); (125, [A5; A6; B6; C; B4]); (140, [A5]);
               (425, [A8]); (625, [A8])] = [(1, 200); (1, 800)].
Proof. vm_refl. Qed.
