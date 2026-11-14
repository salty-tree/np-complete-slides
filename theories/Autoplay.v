(** * Autoplay

    Builds an input from a chart plus the player's choices.  In each
    timestep [t], in order:
    - the sensors in [choices t] are touched;
    - every touch note at [t] is touched;
    - every slide ending at [t] is finished with as few touches as
      possible: skipping every other remaining step (see [alternate]),
      touching the first sensor of each step it does hit.

    Hitting every remaining step would be wrong: finishing 2v7 after [A2]
    would also touch [B2], pushing both literals forward. *)

From Stdlib Require Import List Arith.
From NPSlides Require Import Sensor Slide Chart AP.
Import ListNotations.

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
