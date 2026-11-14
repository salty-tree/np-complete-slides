(** * Slide paths

    A slide path is a sequence of steps; each step is a sensor that must
    be pressed, or a pair of sensors of which either may be pressed.

    Slide shapes are stored once in canonical form, starting at [A1].  A
    slide is a starting position followed by a chain of segments; each
    segment is a shape, optionally mirrored, rotated to begin where the
    previous segment ended. *)

From Stdlib Require Import List Bool.
From NPSlides Require Import Sensor.
Import ListNotations.

Inductive step : Type :=
  | Single (s : sensor)
  | Either (s t : sensor).

(** Path notation: [[A1; A2 // B2; A3]] means
    [[Single A1; Either A2 B2; Single A3]].  A bare sensor is coerced to
    [Single] and [//] builds [Either].  [//] is used rather than [/] so
    it does not clash with division. *)
Coercion Single : sensor >-> step.
Notation "s // t" := (Either s t) (at level 40, left associativity).

(** List literals in [slide_scope] pin the element type to [step], so
    every element (including the last) is coerced.  [mkShape] interprets
    its path in this scope; elsewhere write [[...]%slide]. *)
Declare Scope slide_scope.
Delimit Scope slide_scope with slide.
Notation "[ x ]" := (@cons step x nil) : slide_scope.
Notation "[ x ; y ; .. ; z ]" :=
  (@cons step x (@cons step y .. (@cons step z nil) ..)) : slide_scope.

Definition step_sensors (st : step) : list sensor :=
  match st with
  | Single s => [s]
  | Either s t => [s; t]
  end.

Definition map_step (f : sensor -> sensor) (st : step) : step :=
  match st with
  | Single s => Single (f s)
  | Either s t => Either (f s) (f t)
  end.

Definition sensor_eqb (s t : sensor) : bool :=
  if sensor_eq_dec s t then true else false.

Definition step_eqb (x y : step) : bool :=
  match x, y with
  | Single s, Single s' => sensor_eqb s s'
  | Either s t, Either s' t' => sensor_eqb s s' && sensor_eqb t t'
  | _, _ => false
  end.

(** ** Shapes *)

(** A canonical shape starting at [A1] and ending at [A shape_end]. *)
Record shape : Type := mkShape {
  shape_steps : list step;
  shape_end : pos;
}.

(** Interpret [mkShape]'s path in [slide_scope], so
    [mkShape [A1; A2 // B2; A3] P3] works without opening the scope. *)
Arguments mkShape _%_slide_scope _.

Definition step_matchb (s : sensor) (st : step) : bool :=
  existsb (sensor_eqb s) (step_sensors st).

Definition step_disjointb (x y : step) : bool :=
  negb (existsb (fun s => step_matchb s y) (step_sensors x)).

(** Adjacent steps share no sensor, so no single touch can match two
    consecutive steps.  This also catches typos like [[B8; B8]]. *)
Fixpoint adjacent_disjointb (l : list step) : bool :=
  match l with
  | x :: (y :: _) as rest => step_disjointb x y && adjacent_disjointb rest
  | _ => true
  end.

(** Well-formedness: the path starts at [A1], ends at [A shape_end], and
    adjacent steps are disjoint.  Since the first step is [A1], the
    second step avoids [A1]; so when segments are chained (dropping the
    shared [A] sensor), the steps either side of the join are disjoint
    too. *)
Definition shape_wfb (sh : shape) : bool :=
  match shape_steps sh with
  | [] => false
  | first :: _ =>
      step_eqb first (Single (A P1)) &&
      step_eqb (last (shape_steps sh) first) (Single (A (shape_end sh))) &&
      adjacent_disjointb (shape_steps sh)
  end.

(** ** Segments and chaining *)

Record segment : Type := mkSegment {
  seg_shape : shape;
  seg_mirrored : bool;
}.

(** The sensors of a segment placed to start at [A p]: mirror (about the
    [A1] axis) first, then rotate. *)
Definition place (p : pos) (sg : segment) : list step :=
  let f s := rotate_sensor (pos_to_nat p)
               (if seg_mirrored sg then mirror_sensor s else s) in
  map (map_step f) (shape_steps (seg_shape sg)).

Definition segment_end (p : pos) (sg : segment) : pos :=
  let e := shape_end (seg_shape sg) in
  rotate_pos (pos_to_nat p) (if seg_mirrored sg then mirror_pos e else e).

(** Chain segments from [A p].  Each segment after the first starts on
    the [A] sensor the previous one ended on, so its first step is
    dropped to avoid listing that sensor twice. *)
Fixpoint chain (p : pos) (first : bool) (segs : list segment) : list step :=
  match segs with
  | [] => []
  | sg :: rest =>
      let steps := place p sg in
      (if first then steps else tl steps) ++ chain (segment_end p sg) false rest
  end.

Definition segments_path (p : pos) (segs : list segment) : list step :=
  chain p true segs.

(** The final [A] position of a chain. *)
Fixpoint chain_end (p : pos) (segs : list segment) : pos :=
  match segs with
  | [] => p
  | sg :: rest => chain_end (segment_end p sg) rest
  end.
