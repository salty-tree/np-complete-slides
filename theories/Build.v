(** * Building slides by direction

    Instead of picking a canonical shape and mirror flag by hand, a
    segment is given as a kind of movement plus its target position, e.g.
    [(EdgeCW, P6)] from [P4] is the edge slide 4 -> 5 -> 6.  Directions
    are geometric: clockwise means increasing position. *)

From Stdlib Require Import List Arith.
From NPSlides Require Import Sensor Slide Shapes Chart.
Import ListNotations.

Inductive kind : Type :=
  | Straight          (** [-] *)
  | Center            (** [v] *)
  | EdgeCW | EdgeCCW  (** along the [A] ring *)
  | InnerCW | InnerCCW  (** inner loop ([p]/[q]) *)
  | OuterCW | OuterCCW  (** outer loop ([pp]/[qq]) *)
  | Zigzag | ZigzagMirror.  (** [s]/[z]; [Zigzag] first heads counterclockwise *)

(** Clockwise distance from [p] to [q], in 0..7. *)
Definition dist (p q : pos) : nat := (pos_to_nat q + 8 - pos_to_nat p) mod 8.

(** Shapes indexed by the 0-based index of their end position. *)
Definition edge_by_end (e : nat) : shape :=
  match e with
  | 0 => edge_1 | 1 => edge_2 | 2 => edge_3 | 3 => edge_4
  | 4 => edge_5 | 5 => edge_6 | 6 => edge_7 | _ => edge_8
  end.

Definition inner_by_end (e : nat) : shape :=
  match e with
  | 0 => inner_1 | 1 => inner_2 | 2 => inner_3 | 3 => inner_4
  | 4 => inner_5 | 5 => inner_6 | 6 => inner_7 | _ => inner_8
  end.

Definition outer_by_end (e : nat) : shape :=
  match e with
  | 0 => outer_1 | 1 => outer_2 | 2 => outer_3 | 3 => outer_4
  | 4 => outer_5 | 5 => outer_6 | 6 => outer_7 | _ => outer_8
  end.

(** The canonical shape and mirror flag for a movement covering clockwise
    distance [d], if that movement exists. *)
Definition shape_for (k : kind) (d : nat) : option segment :=
  let ccw := (8 - d) mod 8 in
  match k, d with
  | Straight, 2 => Some (mkSegment straight_3 false)
  | Straight, 3 => Some (mkSegment straight_4 false)
  | Straight, 4 => Some (mkSegment straight_5 false)
  | Straight, 5 => Some (mkSegment straight_4 true)
  | Straight, 6 => Some (mkSegment straight_3 true)
  | Center, 1 => Some (mkSegment center_2 false)
  | Center, 2 => Some (mkSegment center_3 false)
  | Center, 3 => Some (mkSegment center_4 false)
  | Center, 5 => Some (mkSegment center_4 true)
  | Center, 6 => Some (mkSegment center_3 true)
  | Center, 7 => Some (mkSegment center_2 true)
  | EdgeCW, _ => Some (mkSegment (edge_by_end d) false)
  | EdgeCCW, _ => Some (mkSegment (edge_by_end ccw) true)
  | InnerCW, _ => Some (mkSegment (inner_by_end d) false)
  | InnerCCW, _ => Some (mkSegment (inner_by_end ccw) true)
  | OuterCW, _ => Some (mkSegment (outer_by_end d) false)
  | OuterCCW, _ => Some (mkSegment (outer_by_end ccw) true)
  | Zigzag, 4 => Some (mkSegment zigzag false)
  | ZigzagMirror, 4 => Some (mkSegment zigzag true)
  | _, _ => None
  end.

(** Segments for a chain of moves starting at [p]. *)
Fixpoint build (p : pos) (moves : list (kind * pos)) : option (list segment) :=
  match moves with
  | [] => Some []
  | (k, q) :: rest =>
      match shape_for k (dist p q), build q rest with
      | Some sg, Some sgs => Some (sg :: sgs)
      | _, _ => None
      end
  end.

(** The path of a chain of moves, or [] if some move is invalid. *)
Definition path_of (p : pos) (moves : list (kind * pos)) : list step :=
  match build p moves with
  | Some sgs => segments_path p sgs
  | None => []
  end.

(** ** Checks *)


(** The core loop 4 > 6 v 4. *)
Example loop_path :
  path_of P4 [(EdgeCW, P6); (Center, P4)] = [A4; A5; A6; B6; C; B4; A4]%slide.
Proof. reflexivity. Qed.

(** Clause slide 8-2: clearing it needs [A8], [A1] or [B1]. *)
Example clause_path : path_of P8 [(Straight, P2)] = [A8; A1 // B1; A2]%slide.
Proof. reflexivity. Qed.

(** Variable setup: 1-4 and 1>4 differ in their second step. *)
Example var_pos_path : path_of P1 [(Straight, P4)] = [A1; B2; B3; A4]%slide.
Proof. reflexivity. Qed.
Example var_neg_path : path_of P1 [(EdgeCW, P4)] = [A1; A2; A3; A4]%slide.
Proof. reflexivity. Qed.

(** Variable choice 2v7: clearing it needs [A2] (advancing 1>4) or [B2]
    (advancing 1-4). *)
Example force_2v7_path : path_of P2 [(Center, P7)] = [A2; B2; C; B7; A7]%slide.
Proof. reflexivity. Qed.

(** ** Chart-building helpers *)

Fixpoint rep {X} (n : nat) (l : list X) : list X :=
  match n with 0 => [] | S n' => l ++ rep n' l end.

(** A slide from moves; an invalid move gives an empty (unclearable) slide. *)
Definition slide_of (s e : time) (p : pos) (moves : list (kind * pos)) : note :=
  Slide (mkSlide s e (path_of p moves)).

(** ** Built slides are realizable *)

Lemma edge_by_end_in : forall n, In (edge_by_end n) all_shapes.
Proof. intros n. do 7 (destruct n as [|n]; [simpl; tauto|]). simpl; tauto. Qed.

Lemma inner_by_end_in : forall n, In (inner_by_end n) all_shapes.
Proof. intros n. do 7 (destruct n as [|n]; [simpl; tauto|]). simpl; tauto. Qed.

Lemma outer_by_end_in : forall n, In (outer_by_end n) all_shapes.
Proof. intros n. do 7 (destruct n as [|n]; [simpl; tauto|]). simpl; tauto. Qed.

Lemma shape_for_in :
  forall k d sg, shape_for k d = Some sg -> In (seg_shape sg) all_shapes.
Proof.
  intros k d sg H. unfold shape_for in H.
  destruct k;
    try (injection H as <-; simpl;
         apply edge_by_end_in || apply inner_by_end_in || apply outer_by_end_in);
    do 8 (destruct d as [|d]; try discriminate H;
          try (injection H as <-; simpl; tauto)).
Qed.

Lemma build_in :
  forall p moves sgs, build p moves = Some sgs ->
  Forall (fun sg => In (seg_shape sg) all_shapes) sgs.
Proof.
  intros p moves. revert p.
  induction moves as [| [k q] rest IH]; intros p sgs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (shape_for k (dist p q)) as [sg|] eqn:Hsg; [| discriminate].
    destruct (build q rest) as [sgs'|] eqn:Hb; [| discriminate].
    injection H as <-. constructor.
    + exact (shape_for_in _ _ _ Hsg).
    + exact (IH q sgs' Hb).
Qed.

(** A nonempty chain of valid moves gives a realizable path. *)
Lemma path_of_realizable :
  forall p moves sgs, moves <> [] -> build p moves = Some sgs ->
  realizable (path_of p moves).
Proof.
  intros p moves sgs Hne Hb.
  exists p, sgs. repeat split.
  - destruct moves as [| [k q] rest]; [contradiction|].
    simpl in Hb. destruct (shape_for k (dist p q)); [| discriminate].
    destruct (build q rest); [| discriminate].
    injection Hb as <-. discriminate.
  - exact (build_in p moves sgs Hb).
  - unfold path_of. rewrite Hb. reflexivity.
Qed.

Lemma slide_of_valid :
  forall s e p moves sgs, moves <> [] -> build p moves = Some sgs -> s <= e ->
  match slide_of s e p moves with
  | Slide sl => slide_valid sl
  | Touch _ => True
  end.
Proof.
  intros. split; [exact (path_of_realizable p moves sgs H H0) | assumption].
Qed.

Definition touch_at (t : time) (s : sensor) : note := Touch (mkTouch t s).

(** The core loop 4^6v4. *)
Definition loop : list (kind * pos) := [(EdgeCW, P6); (Center, P4)].
