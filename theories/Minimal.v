(** * Minimal example: (x \/ x \/ ~x)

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
    - the clause slide starts at 517, not 510: otherwise [A8] can be
      touched before the touch notes have moved the literal tails into
      place, satisfying the clause with a false literal. *)

From Stdlib Require Import List Arith.
From NPSlides Require Import Sensor Slide Chart AP Build Autoplay.
Import ListNotations.

(** first x: 1-4 ++ loop*4 ++ 4<8 *)
Definition x1 := slide_of 120 650 P1 ([(Straight, P4)] ++ rep 4 loop ++ [(EdgeCW, P8)]).
(** second x: 1-4 ++ loop*4 ++ 4^6-1 *)
Definition x2 := slide_of 121 651 P1
  ([(Straight, P4)] ++ rep 4 loop ++ [(EdgeCW, P6); (Straight, P1)]).
(** ~x: 1^4 ++ loop*4 ++ 4^7q3 *)
Definition nx := slide_of 122 652 P1
  ([(EdgeCW, P4)] ++ rep 4 loop ++ [(EdgeCW, P7); (InnerCW, P3)]).

Definition selection : chart :=
  [ slide_of 123 130 P2 [(Center, P7)];  (** force one to be false *)
    touch_at 131 A4;
    touch_at 231 A2; touch_at 232 B2; touch_at 233 A4 ].  (** flush *)

(** Batch manager: loop*n from time 1 to 100n.  Only n <= 7 matter, as
    every other note ends by 652. *)
Definition separators : chart :=
  map (fun n => slide_of 1 (100 * n) P4 (rep n loop)) [1; 2; 3; 4; 5; 6; 7].

Definition clause : chart :=
  [ slide_of 517 550 P8 [(Straight, P2)];
    touch_at 511 A4; touch_at 512 A5; touch_at 513 A6;
    touch_at 514 A7; touch_at 515 B7; touch_at 516 B8;
    touch_at 551 A3 ].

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

(** ** Honest play: choose x at 130 ([A2] makes ~x false, [B2] makes x
    false), then satisfy the clause with a true literal. *)

Example x_true_clause_A8 : run [(130, [A2]); (520, [A8])] = [].
Proof. vm_compute. reflexivity. Qed.

Example x_true_clause_A1 : run [(130, [A2]); (520, [A1])] = [].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_B1 : run [(130, [B2]); (520, [B1])] = [].
Proof. vm_compute. reflexivity. Qed.

(** ** Satisfying the clause with a false literal fails *)

Example x_false_clause_A8 :
  run [(130, [B2]); (520, [A8]); (550, [A2])] = [(120, 650)].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_A1 : run [(130, [B2]); (520, [A1])] = [(121, 651)].
Proof. vm_compute. reflexivity. Qed.

Example x_false_clause_A8_early :
  run [(130, [B2]); (517, [A8]); (550, [A2])] = [(120, 650)].
Proof. vm_compute. reflexivity. Qed.

Example x_true_clause_B1 : run [(130, [A2]); (520, [B1])] = [(122, 652)].
Proof. vm_compute. reflexivity. Qed.
