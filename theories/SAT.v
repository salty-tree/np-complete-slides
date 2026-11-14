(** * 3SAT *)

From Stdlib Require Import List Bool.
Import ListNotations.

Definition var := nat.

Inductive literal : Type :=
  | Pos (v : var)
  | Neg (v : var).

Definition clause := list literal.
Definition cnf := list clause.

Definition assignment := var -> bool.

Definition lit_eval (a : assignment) (l : literal) : bool :=
  match l with
  | Pos v => a v
  | Neg v => negb (a v)
  end.

Definition clause_eval (a : assignment) (c : clause) : bool :=
  existsb (lit_eval a) c.

Definition cnf_eval (a : assignment) (f : cnf) : bool :=
  forallb (clause_eval a) f.

Definition satisfiable (f : cnf) : Prop :=
  exists a : assignment, cnf_eval a f = true.

(** Every clause has exactly three literals. *)
Definition is_3cnf (f : cnf) : Prop :=
  Forall (fun c => length c = 3) f.
