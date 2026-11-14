(** * Example: chunk separators

    Separator slides repeat the core loop 4 > 6 v 4 once, twice, three
    times, all starting at time 0 and ending at times 1, 2, 3.  They force
    exactly one loop to be traced per timestep. *)

From Stdlib Require Import List.
From NPSlides Require Import Sensor Slide Chart AP Build.
Import ListNotations.

Definition loop_moves : list (kind * pos) := [(EdgeCW, P6); (Center, P4)].

Fixpoint loops (n : nat) : list (kind * pos) :=
  match n with 0 => [] | S n' => loop_moves ++ loops n' end.

Definition separator (j : nat) : note :=
  Slide (match build P4 (loops j) with
         | Some sgs => mkSlide 0 j P4 sgs
         | None => mkSlide 0 0 P4 []
         end).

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
