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
    be reached at [slide_end].  Intermediate sensors are untimed.

    A slide stores only its path of touch zones; the semantics never
    look at the shapes it was built from.  Whether the path is one maimai
    can draw is a separate condition, [realizable]. *)
Record slide : Type := mkSlide {
  slide_start : time;
  slide_end : time;
  slide_path : list step;
}.

Inductive note : Type :=
  | Touch (t : touch)
  | Slide (s : slide).

Definition chart := list note.

(** A path is realizable if it is traced by a nonempty chain of library
    shapes, rotated and mirrored, starting at some [A p]. *)
Definition realizable (path : list step) : Prop :=
  exists p sgs,
    sgs <> [] /\
    Forall (fun sg => In (seg_shape sg) all_shapes) sgs /\
    segments_path p sgs = path.

(** A slide is valid if its path is realizable and it ends no earlier
    than it starts. *)
Definition slide_valid (sl : slide) : Prop :=
  realizable (slide_path sl) /\
  slide_start sl <= slide_end sl.

Definition chart_valid (c : chart) : Prop :=
  Forall (fun n => match n with Slide sl => slide_valid sl | Touch _ => True end) c.

(** Example: a touch on C at time 0, then the slide [3-7]. *)
Example example_slide_path :
  segments_path P3 [mkSegment straight_5 false] = [A3; B3; C; B7; A7]%slide.
Proof. reflexivity. Qed.

Example example_chart : chart :=
  [ Touch (mkTouch 0 C);
    Slide (mkSlide 4 8 [A3; B3; C; B7; A7]%slide) ].

Example example_chart_valid : chart_valid example_chart.
Proof.
  repeat constructor.
  exists P3, [mkSegment straight_5 false].
  repeat split; [discriminate | repeat constructor; simpl; tauto].
Qed.
