(** * Reduction from 3SAT

    [reduce f] builds a chart that can be APed iff [f] is satisfiable.

    Layout (following [Minimal]): time is split into batches of
    [batch_len] timesteps, and separator slides force one core loop per
    batch.  Each variable gets a selection window; each clause gets a
    clause window after every selection has finished.

    Every TODO below is a placeholder that compiles; fill them in, then
    use [check] at the bottom to test honest play on small formulas. *)

From Stdlib Require Import List Arith.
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
Definition var_batch (f : cnf) (v : var) : nat :=
  0. (* TODO *)

(** First batch of clause [j]'s window. *)
Definition clause_batch (f : cnf) (j : nat) : nat :=
  0. (* TODO *)

(** Number of batches the chart spans; separators cover all of them. *)
Definition num_batches (f : cnf) : nat :=
  0. (* TODO *)

(** ** Gadgets *)

(** Batch manager: [loop * n] from time 1 to [batch_start n]. *)
Definition separators (f : cnf) : chart :=
  map (fun n => slide_of 1 (batch_start n) P4 (rep n loop)) (seq 1 (num_batches f)).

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
  slide_of 0 0 P1 (literal_prefix l ++ literal_tail i). (* TODO: times, loop count *)

(** Variable [v]'s selection: 2v7, then touches that move the chosen
    literals' slides into the loop, then a flush for the rest. *)
Definition selection (f : cnf) (v : var) : chart :=
  []. (* TODO *)

(** Clause [j]'s gadget: touch notes moving active literal tails into
    place, the 8-2 slide, and the follow-up touch(es). *)
Definition clause_gadget (f : cnf) (j : nat) (c : clause) : chart :=
  []. (* TODO *)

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

Theorem reduce_complete :
  forall f, is_3cnf f -> satisfiable f -> can_ap (reduce f).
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

(** The player's choices for assignment [a]: the 2v7 answer for each
    variable, and for each clause the sensor of a true literal. *)
Definition honest_choices (f : cnf) (a : assignment) : list (time * list sensor) :=
  []. (* TODO *)

(** Notes missed when autoplaying [reduce f] honestly under [a]; this
    should be [[]] whenever [cnf_eval a f = true]. *)
Definition check (f : cnf) (a : assignment) : list (time * time) :=
  failing_spans (autoplay (reduce f) (choices_of (honest_choices f a))) (reduce f).

(** Test formulas. *)
Definition f_taut : cnf := [[Pos 0; Pos 0; Neg 0]].
Definition f_two : cnf := [[Pos 0; Pos 1; Pos 1]; [Neg 0; Neg 1; Neg 1]].
Definition f_unsat : cnf := [[Pos 0; Pos 0; Pos 0]; [Neg 0; Neg 0; Neg 0]].

(* Eval vm_compute in check f_two (fun v => v =? 0). *)
