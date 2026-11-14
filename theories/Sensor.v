(** * Touch sensors

    The maimai touch screen has 33 sensors, but slides only ever use the
    17 modelled here:
    - [A1]..[A8]: outer ring, one per button
    - [B1]..[B8]: inner ring
    - [C]: center
    The [D] and [E] sensors (between the [A] and [B] sensors) are omitted. *)

From Stdlib Require Import List Arith.
Import ListNotations.

(** Position 1..8 around the ring, clockwise from the top. *)
Inductive pos : Type := P1 | P2 | P3 | P4 | P5 | P6 | P7 | P8.

Inductive sensor : Type :=
  | A (p : pos)
  | B (p : pos)
  | C.

Definition pos_eq_dec : forall x y : pos, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition sensor_eq_dec : forall x y : sensor, {x = y} + {x <> y}.
Proof. decide equality; apply pos_eq_dec. Defined.

Definition all_pos : list pos := [P1; P2; P3; P4; P5; P6; P7; P8].

Definition all_sensors : list sensor := map A all_pos ++ map B all_pos ++ [C].

Lemma all_pos_complete : forall p, In p all_pos.
Proof. destruct p; simpl; tauto. Qed.

Lemma all_sensors_complete : forall s, In s all_sensors.
Proof. destruct s as [p | p |]; try destruct p; simpl; tauto. Qed.

Lemma all_sensors_length : length all_sensors = 17.
Proof. reflexivity. Qed.

(** ** Symmetries

    Layout assumption: [A1]/[B1] sit just clockwise of 12 o'clock, with
    indices increasing clockwise. *)

Definition pos_to_nat (p : pos) : nat :=
  match p with
  | P1 => 0 | P2 => 1 | P3 => 2 | P4 => 3
  | P5 => 4 | P6 => 5 | P7 => 6 | P8 => 7
  end.

Definition nat_to_pos (n : nat) : pos :=
  match n mod 8 with
  | 0 => P1 | 1 => P2 | 2 => P3 | 3 => P4
  | 4 => P5 | 5 => P6 | 6 => P7 | _ => P8
  end.

Lemma nat_to_pos_to_nat : forall p, nat_to_pos (pos_to_nat p) = p.
Proof. destruct p; reflexivity. Qed.

(** Rotate clockwise by [k] steps of 45 degrees. *)
Definition rotate_pos (k : nat) (p : pos) : pos :=
  nat_to_pos (pos_to_nat p + k).

(** Mirror across the axis through [A1] and [A5]. *)
Definition mirror_pos (p : pos) : pos := nat_to_pos (8 - pos_to_nat p).

Definition rotate_sensor (k : nat) (s : sensor) : sensor :=
  match s with
  | A p => A (rotate_pos k p)
  | B p => B (rotate_pos k p)
  | C => C
  end.

Definition mirror_sensor (s : sensor) : sensor :=
  match s with
  | A p => A (mirror_pos p)
  | B p => B (mirror_pos p)
  | C => C
  end.

Lemma mirror_sensor_involutive : forall s, mirror_sensor (mirror_sensor s) = s.
Proof. destruct s as [p | p |]; try destruct p; reflexivity. Qed.

Lemma mirror_sensor_A1 : mirror_sensor (A P1) = A P1.
Proof. reflexivity. Qed.

Lemma rotate_sensor_full : forall s, rotate_sensor 8 s = s.
Proof. destruct s as [p | p |]; try destruct p; reflexivity. Qed.

(** ** Short names: [A1] for [A P1], ..., [B8] for [B P8]. *)

Notation A1 := (A P1).
Notation A2 := (A P2).
Notation A3 := (A P3).
Notation A4 := (A P4).
Notation A5 := (A P5).
Notation A6 := (A P6).
Notation A7 := (A P7).
Notation A8 := (A P8).
Notation B1 := (B P1).
Notation B2 := (B P2).
Notation B3 := (B P3).
Notation B4 := (B P4).
Notation B5 := (B P5).
Notation B6 := (B P6).
Notation B7 := (B P7).
Notation B8 := (B P8).
