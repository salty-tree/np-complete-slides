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

From Stdlib Require Import List Arith Bool Lia.
From NPSlides Require Import Sensor Slide Chart.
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

(** ** Extending a path

    A longer path can look one step past the end of a shorter one: a
    touch on the first step of [p2] skips the last step of [p1] in
    [p1 ++ p2], but does nothing to [p1] alone (this is how separators
    get "parked").  So [p1] and [p1 ++ p2] agree only while no touch can
    see past the end of [p1]. *)

(** A touch is safe for [p1] at progress [k] if it cannot see past the
    end of [p1]: either step [k + 1] is still in [p1], or the touch
    clears step [k] itself. *)
Definition safe (p1 : list step) (k : nat) (s : sensor) : Prop :=
  S k < length p1 \/
  exists st, nth_error p1 k = Some st /\ step_matchb s st = true.

Fixpoint trace_safe (p1 : list step) (k : nat) (ts : list sensor) : Prop :=
  match ts with
  | [] => True
  | s :: ts' => safe p1 k s /\ trace_safe p1 (advance p1 k s) ts'
  end.

Lemma advance_app :
  forall p1 p2 k s, safe p1 k s -> advance (p1 ++ p2) k s = advance p1 k s.
Proof.
  intros p1 p2 k s [Hk | [st [Hst Hm]]]; unfold advance.
  - rewrite !nth_error_app1 by lia. reflexivity.
  - assert (k < length p1) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 by lia. rewrite Hst, Hm. reflexivity.
Qed.

Lemma trace_app :
  forall p1 p2 ts k, trace_safe p1 k ts -> trace (p1 ++ p2) k ts = trace p1 k ts.
Proof.
  unfold trace. intros p1 p2 ts. induction ts as [| s ts IH]; intros k H; simpl in *.
  - reflexivity.
  - destruct H as [Hs Hts]. rewrite advance_app by exact Hs. apply IH, Hts.
Qed.

(** Extending a slide's path does not change its progress, as long as
    no touch so far could see past the end of the original path. *)
Lemma progress_app :
  forall s e1 e2 p1 p2 i t,
    (forall t', t' < t -> s <= t' ->
       trace_safe p1 (progress (mkSlide s e1 p1) i t') (i t')) ->
    progress (mkSlide s e2 (p1 ++ p2)) i t = progress (mkSlide s e1 p1) i t.
Proof.
  intros s e1 e2 p1 p2 i t H.
  induction t as [| t IH]; simpl.
  - reflexivity.
  - rewrite IH by (intros; apply H; lia).
    destruct (Nat.leb_spec s t).
    + apply trace_app, H; lia.
    + reflexivity.
Qed.

(** The safety condition is needed, even for a slide cleared on time:
    [[A1; A2]] from 0 to 1 is cleared by touching [A1; A3] then [A2],
    but the [A3] skips [A2] in [[A1; A2; A3]]. *)
Example progress_app_unsafe :
  let inp : input := fun t => match t with 0 => [A1; A3] | 1 => [A2] | _ => [] end in
  slide_ok (mkSlide 0 1 [A1; A2]%slide) inp /\
  progress (mkSlide 0 2 ([A1; A2]%slide ++ [A3]%slide)) inp 1 = 3 /\
  progress (mkSlide 0 1 [A1; A2]%slide) inp 1 = 1.
Proof. repeat split; try reflexivity. apply Nat.ltb_lt. reflexivity. Qed.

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
  slide_ok (mkSlide 2 3 path_1_5)
           (fun t => if t =? 3 then [A1; B1; C; B5; A5] else []).
Proof. split; simpl; auto with arith. Qed.

Example slide_not_ok_early :
  ~ slide_ok (mkSlide 2 3 path_1_5)
             (fun t => if t =? 2 then [A1; B1; C; B5; A5] else []).
Proof. intros [H _]. vm_compute in H. exact (Nat.lt_irrefl _ H). Qed.

(** ** Autoplay

    Builds an input from a chart plus the player's choices.  In each
    timestep [t], in order:
    - the sensors in [choices t] are touched;
    - every touch note at [t] is touched;
    - every slide ending at [t] is finished with as few touches as
      possible: skipping every other remaining step (see [alternate]),
      touching the first sensor of each step it does hit.

    Hitting every remaining step would be wrong: finishing 2v7 after [A2]
    would also touch [B2], pushing both literals forward. *)

Definition first_sensor (st : step) : sensor :=
  match st with
  | Single s => s
  | Either s _ => s
  end.

(** Finish the remaining steps [s_k; s_k+1; ...] by touching [s_k+1],
    [s_k+3], ..., and always the last step: each touch skips exactly one
    step, so no two consecutive steps are skipped. *)
Fixpoint alternate (l : list step) : list sensor :=
  match l with
  | [] => []
  | [x] => [first_sensor x]
  | _ :: y :: rest => first_sensor y :: alternate rest
  end.

Definition touch_notes_at (c : chart) (t : time) : list sensor :=
  flat_map (fun nt => match nt with
                      | Touch tn => if touch_time tn =? t then [touch_sensor tn] else []
                      | Slide _ => []
                      end) c.

(** Touches made in timestep [t], given the earlier timesteps [prev]. *)
Definition autoplay_step (c : chart) (choices : input) (prev : list (list sensor))
    (t : time) : list sensor :=
  fold_left
    (fun acc nt =>
       match nt with
       | Slide sl =>
           if slide_end sl =? t then
             let k := progress sl (input_of_list (prev ++ [acc])) (S t) in
             acc ++ alternate (skipn k (slide_path sl))
           else acc
       | Touch _ => acc
       end)
    c (choices t ++ touch_notes_at c t).

(** Timesteps [0 .. t - 1]. *)
Fixpoint autoplay_upto (c : chart) (choices : input) (t : time) : list (list sensor) :=
  match t with
  | 0 => []
  | S t' =>
      let prev := autoplay_upto c choices t' in
      prev ++ [autoplay_step c choices prev t']
  end.

Definition note_last_time (nt : note) : time :=
  match nt with
  | Touch tn => touch_time tn
  | Slide sl => slide_end sl
  end.

Definition horizon (c : chart) : time :=
  S (fold_left (fun m nt => Nat.max m (note_last_time nt)) c 0).

Definition autoplay (c : chart) (choices : input) : input :=
  input_of_list (autoplay_upto c choices (horizon c)).

(** Choices given as (time, sensors) pairs. *)
Definition choices_of (l : list (time * list sensor)) : input :=
  fun t => flat_map (fun '(t', ss) => if t' =? t then ss else []) l.

(** A readable summary of a note: (start, end) for a slide, (t, t) for
    a touch. *)
Definition note_span (nt : note) : time * time :=
  match nt with
  | Touch tn => (touch_time tn, touch_time tn)
  | Slide sl => (slide_start sl, slide_end sl)
  end.

Definition failing_spans (inp : input) (c : chart) : list (time * time) :=
  map note_span (failing_notes inp c).
