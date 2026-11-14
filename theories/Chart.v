(** * Charts

    A chart is a list of touch notes and slides.  Times are abstract
    natural numbers (e.g. ticks). *)

From Stdlib Require Import List.
From NPSlides Require Import Sensor Slide Shapes.
Import ListNotations.

Definition time := nat.

(** A touch note: hit a single sensor at a given time. *)
Record touch : Type := mkTouch {
  touch_time : time;
  touch_sensor : sensor;
}.

(** A slide: may be traced from [slide_start]; the final [A] sensor must
    be reached at [slide_end].  Intermediate sensors are untimed. *)
Record slide : Type := mkSlide {
  slide_start : time;
  slide_end : time;
  slide_from : pos;
  slide_segments : list segment;
}.

Definition slide_path (sl : slide) : list step :=
  segments_path (slide_from sl) (slide_segments sl).

Inductive note : Type :=
  | Touch (t : touch)
  | Slide (s : slide).

Definition chart := list note.

(** A slide is valid if it has at least one segment, every segment is a
    shape from the library, and it ends no earlier than it starts. *)
Definition slide_valid (sl : slide) : Prop :=
  slide_segments sl <> [] /\
  Forall (fun sg => In (seg_shape sg) all_shapes) (slide_segments sl) /\
  slide_start sl <= slide_end sl.

Definition chart_valid (c : chart) : Prop :=
  Forall (fun n => match n with Slide sl => slide_valid sl | Touch _ => True end) c.

(** Example: a touch on C at time 0, then the slide [3-7]. *)
Example example_chart : chart :=
  [ Touch (mkTouch 0 C);
    Slide (mkSlide 4 8 P3 [mkSegment straight_5 false]) ].

Example example_slide_path :
  slide_path (mkSlide 4 8 P3 [mkSegment straight_5 false])
  = [A3; B3; C; B7; A7]%slide.
Proof. reflexivity. Qed.
