(** * Examples

    Small hand-built charts, checked with [vm_compute]. *)

From Stdlib Require Import List Arith.
From NPSlides Require Import Sensor Slide Chart AP Build.
Import ListNotations.

(** ** Example: chunk separators

    Separator slides repeat the core loop 4 > 6 v 4 once, twice, three
    times, all starting at time 0 and ending at times 1, 2, 3.  They force
    exactly one loop to be traced per timestep. *)

Definition loop_moves : list (kind * pos) := [(EdgeCW, P6); (Center, P4)].

Fixpoint loops (n : nat) : list (kind * pos) :=
  match n with 0 => [] | S n' => loop_moves ++ loops n' end.

Definition separator (j : nat) : note :=
  Slide (mkSlide 0 j (path_of P4 (loops j))).

Definition core : chart := [separator 1; separator 2; separator 3].

Definition loop_touches : list sensor := [A4; A5; A6; B6; C; B4; A4].

(** One loop per timestep clears every separator. *)
Example core_one_loop_each :
  chart_okb (input_of_list [[]; loop_touches; loop_touches; loop_touches]) core = true.
Proof. reflexivity. Qed.

(** Two loops in one timestep finishes [separator 2] early. *)
Example core_two_loops_early :
  chart_okb (input_of_list [[]; loop_touches ++ loop_touches; loop_touches]) core = false.
Proof. reflexivity. Qed.

(** Tracing a loop in timestep 0 is too early as well. *)
Example core_loop_at_zero :
  chart_okb (input_of_list [loop_touches; []; loop_touches; loop_touches]) core = false.
Proof. reflexivity. Qed.

(** Skipping works within a loop: [A5; B6; B4; A4] never touches [A6] or
    [C], yet still consumes one loop.  A loop forces only every other
    sensor, not all of them. *)
Example core_skipping_loop :
  chart_okb (input_of_list [[]; [A5; B6; B4; A4]; [A5; B6; B4; A4]; [A5; B6; B4; A4]]) core
  = true.
Proof. reflexivity. Qed.

(** ** Minimal example: (x \/ x \/ ~x)

    Batches are 100 timesteps.
    - Batch 0: buffer
    - Batches 1-2: selection of x
    - Batch 3: buffer
    - Batches 4-5: clause
    - Batch 6: buffer

    Changes from the first draft, each needed to make a check below pass
    or fail as intended:
    - flush touches [B2], not [B1]: an x slide that was not pushed
      forward is waiting on [A1]/[B2], so [B1] never moves it into the loop;
    - 2v7 starts at 123, not 110: otherwise it can be answered before the
      literal slides are active, leaving both x and ~x true;
    - the clause slide starts at 417, not 410: otherwise [A8] can be
      touched before the touch notes have moved the literal tails into
      place, satisfying the clause with a false literal. *)

(** first x: 1-4 ++ loop*3 ++ 4<8 *)
Definition x1 := slide_of 120 550 P1 ([(Straight, P4)] ++ rep 3 loop ++ [(EdgeCW, P8)]).
(** second x: 1-4 ++ loop*3 ++ 4^6-1 *)
Definition x2 := slide_of 121 551 P1
  ([(Straight, P4)] ++ rep 3 loop ++ [(EdgeCW, P6); (Straight, P1)]).
(** ~x: 1^4 ++ loop*3 ++ 4^7q3 *)
Definition nx := slide_of 122 552 P1
  ([(EdgeCW, P4)] ++ rep 3 loop ++ [(EdgeCW, P7); (InnerCW, P3)]).

Definition selection : chart :=
  [ slide_of 123 130 P2 [(Center, P7)];  (** force one to be false *)
    touch_at 131 A4;
    touch_at 231 A2; touch_at 232 B2; touch_at 233 A4 ].  (** flush *)

(** Batch manager: loop*n from time 1 to 100n.  Only n <= 6 matter, as
    every other note ends by 552. *)
Definition separators : chart :=
  map (fun n => slide_of 1 (100 * n) P4 (rep n loop)) [1; 2; 3; 4; 5; 6].

Definition clause : chart :=
  [ slide_of 417 450 P8 [(Straight, P2)];
    touch_at 411 A4; touch_at 412 A5; touch_at 413 A6;
    touch_at 414 A7; touch_at 415 B7; touch_at 416 B8;
    touch_at 451 A3 ].

Definition chart_xxnx : chart := [x1; x2; nx] ++ selection ++ separators ++ clause.

(** Every slide is built from valid moves. *)
Example slides_built :
  forallb (fun nt => match nt with
                     | Slide sl => negb (length (slide_path sl) =? 0)
                     | Touch _ => true
                     end) chart_xxnx = true.
Proof. vm_compute. reflexivity. Qed.

(** The notes missed when autoplaying with the given choices. *)
Definition run (choices : list (time * list sensor)) : list (time * time) :=
  failing_spans (autoplay chart_xxnx (choices_of choices)) chart_xxnx.

(** *** Honest play: choose x at 130 ([A2] makes ~x false, [B2] makes x
    false), then satisfy the clause with a true literal. *)

Example x_true_clause_A8 : run [(130, [A2]); (420, [A8])] = [].
Proof. vm_compute. reflexivity. Qed.

Example x_true_clause_A1 : run [(130, [A2]); (420, [A1])] = [].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_B1 : run [(130, [B2]); (420, [B1])] = [].
Proof. vm_compute. reflexivity. Qed.

(** *** Satisfying the clause with a false literal fails *)

Example x_false_clause_A8 :
  run [(130, [B2]); (420, [A8]); (450, [A2])] = [(120, 550)].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_A1 : run [(130, [B2]); (420, [A1])] = [(121, 551)].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_A8_early :
  run [(130, [B2]); (417, [A8]); (450, [A2])] = [(120, 550)].
Proof. vm_compute. reflexivity. Qed.

Example x_true_clause_B1 : run [(130, [A2]); (420, [B1])] = [(122, 552)].
Proof. vm_compute. reflexivity. Qed.
