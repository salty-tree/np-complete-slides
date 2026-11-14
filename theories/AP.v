(** * All Perfect

    Model:
    - Time is divided into discrete timesteps.  Each timestep is
      arbitrarily long, so within one timestep the player may make any
      finite sequence of touches, one sensor at a time.
    - Every touch is seen by every active slide.  A slide is active from
      the start of timestep [slide_start] onwards.
    - A touch note at time [t] requires its sensor to be touched during
      timestep [t].
    - A slide is cleared on time if it is completed during timestep
      [slide_end]: neither earlier nor later.  The player must make the
      touches that complete it; nothing is pressed automatically. *)

From Stdlib Require Import List Arith Bool.
From NPSlides Require Import Sensor Slide Shapes Chart.
Import ListNotations.

(** The touches made during each timestep, in order. *)
Definition input := time -> list sensor.

(** ** Slide progress *)

(** Progress [k] is the number of steps cleared so far.  Touching a
    sensor in step [k] clears it; touching a sensor in step [k + 1]
    clears that step, skipping step [k].  Any other touch is ignored.
    So a slide is completed exactly when its steps are touched in order,
    never skipping two consecutive steps and never skipping the last.
    (Adjacent steps are disjoint, see [Slide.shape_wfb], so the two
    cases never overlap.) *)
Definition advance (path : list step) (k : nat) (s : sensor) : nat :=
  match nth_error path k with
  | None => k
  | Some st =>
      if step_matchb s st then S k
      else match nth_error path (S k) with
           | Some st' => if step_matchb s st' then S (S k) else k
           | None => k
           end
  end.

Definition trace (path : list step) (k : nat) (touches : list sensor) : nat :=
  fold_left (advance path) touches k.

(** Progress of a slide before timestep [t]. *)
Fixpoint progress (sl : slide) (inp : input) (t : time) : nat :=
  match t with
  | 0 => 0
  | S t' =>
      let k := progress sl inp t' in
      if slide_start sl <=? t' then trace (slide_path sl) k (inp t') else k
  end.

(** ** Clearing notes *)

Definition touch_ok (tn : touch) (inp : input) : Prop :=
  In (touch_sensor tn) (inp (touch_time tn)).

Definition slide_ok (sl : slide) (inp : input) : Prop :=
  let n := length (slide_path sl) in
  progress sl inp (slide_end sl) < n /\
  progress sl inp (S (slide_end sl)) = n.

Definition note_ok (inp : input) (nt : note) : Prop :=
  match nt with
  | Touch tn => touch_ok tn inp
  | Slide sl => slide_ok sl inp
  end.

(** A chart can be APed if some input clears every note on time. *)
Definition can_ap (c : chart) : Prop :=
  exists inp : input, Forall (note_ok inp) c.

(** ** Executable checker

    For testing gadgets on concrete inputs: [chart_okb inp c] computes
    whether [inp] clears every note of [c], and [failing_notes] lists the
    notes it misses. *)

Definition touch_okb (tn : touch) (inp : input) : bool :=
  existsb (sensor_eqb (touch_sensor tn)) (inp (touch_time tn)).

Definition slide_okb (sl : slide) (inp : input) : bool :=
  let n := length (slide_path sl) in
  (progress sl inp (slide_end sl) <? n) &&
  (progress sl inp (S (slide_end sl)) =? n).

Definition note_okb (inp : input) (nt : note) : bool :=
  match nt with
  | Touch tn => touch_okb tn inp
  | Slide sl => slide_okb sl inp
  end.

Definition chart_okb (inp : input) (c : chart) : bool :=
  forallb (note_okb inp) c.

Definition failing_notes (inp : input) (c : chart) : list note :=
  filter (fun nt => negb (note_okb inp nt)) c.

(** An input given as a list of timesteps (empty after the end). *)
Definition input_of_list (l : list (list sensor)) : input :=
  fun t => nth t l [].

Lemma sensor_eqb_true : forall s t, sensor_eqb s t = true <-> s = t.
Proof.
  intros s t. unfold sensor_eqb.
  destruct (sensor_eq_dec s t); split; congruence.
Qed.

Lemma note_okb_correct : forall inp nt, note_okb inp nt = true <-> note_ok inp nt.
Proof.
  intros inp [tn | sl]; simpl.
  - unfold touch_okb, touch_ok. rewrite existsb_exists. split.
    + intros [s [Hin Heq]]. apply sensor_eqb_true in Heq. subst. exact Hin.
    + intros Hin. exists (touch_sensor tn). split; [exact Hin |].
      apply sensor_eqb_true. reflexivity.
  - unfold slide_okb, slide_ok.
    rewrite andb_true_iff, Nat.ltb_lt, Nat.eqb_eq. reflexivity.
Qed.

Lemma chart_okb_correct : forall inp c, chart_okb inp c = true <-> Forall (note_ok inp) c.
Proof.
  intros inp c. unfold chart_okb.
  rewrite forallb_forall, Forall_forall.
  split; intros H nt Hin; apply note_okb_correct; auto.
Qed.

(** To show a chart can be APed, it suffices to exhibit an input that the
    checker accepts. *)
Lemma can_ap_of_check : forall inp c, chart_okb inp c = true -> can_ap c.
Proof. intros inp c H. exists inp. apply chart_okb_correct. exact H. Qed.

(** ** Sanity checks: the 1-5 straight slide [A1; B1; C; B5; A5] *)

Definition path_1_5 : list step := shape_steps straight_5.

(** "A1 C A5" (skip B1 and B5) clears. *)
Example trace_skip_alternate : trace path_1_5 0 [A1; C; A5] = 5.
Proof. reflexivity. Qed.

(** "B1 B5 A5" (skip A1 and C) clears. *)
Example trace_skip_first : trace path_1_5 0 [B1; B5; A5] = 5.
Proof. reflexivity. Qed.

(** "A1 B5 A5" does not clear: B1 and C cannot both be skipped. *)
Example trace_skip_two : trace path_1_5 0 [A1; B5; A5] < 5.
Proof. simpl. auto with arith. Qed.

(** "A1 B1 C B5" does not clear: the last sensor must be hit. *)
Example trace_skip_last : trace path_1_5 0 [A1; B1; C; B5] < 5.
Proof. simpl. auto with arith. Qed.

(** A slide from time 2 to 3, traced entirely at time 3, is cleared; the
    same trace at time 2 is too early. *)
Example slide_ok_on_time :
  slide_ok (mkSlide 2 3 P1 [mkSegment straight_5 false])
           (fun t => if t =? 3 then [A1; B1; C; B5; A5] else []).
Proof. split; simpl; auto with arith. Qed.

Example slide_not_ok_early :
  ~ slide_ok (mkSlide 2 3 P1 [mkSegment straight_5 false])
             (fun t => if t =? 2 then [A1; B1; C; B5; A5] else []).
Proof. intros [H _]. vm_compute in H. exact (Nat.lt_irrefl _ H). Qed.
