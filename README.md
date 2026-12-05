# np-slides

A Rocq formalisation of the claim that **deciding whether a maimai chart
can be All Perfected is NP-hard**, by reduction from 3SAT.  Charts contain
only touch notes and slides.

## Building

Requires Rocq 9.1 (with Stdlib).

```sh
make        # builds everything; ReductionTests.v is the slow part
make -f Makefile.rocq theories/Reduction.vo   # skip the tests
make clean
```

## Model

**Sensors** (`Sensor.v`): the outer ring `A1`–`A8`, the inner ring
`B1`–`B8`, and `C`.  Slides never use the `D`/`E` sensors, so they are
omitted.

**Slides** (`Slide.v`, `Shapes.v`): a slide's path is a list of *steps*.
Each step is a single sensor, or a choice of two (`s // t`).  The 31 slide
shapes are stored in canonical form starting at `A1`.  Rotation and
mirroring are applied when a shape is placed, and shapes can be chained end
to end.  Paths are written with a notation:

```coq
mkShape [A1; A2 // B2; A3] P3
```

**Charts** (`Chart.v`): a chart is a list of notes.
- A touch note has a time and a sensor.
- A slide has a start time, an end time and a path of steps.  A path is
  `realizable` if some chain of library shapes traces it; a valid chart
  only uses realizable paths.  `Build.v` builds paths from simai-style
  moves and proves them realizable (`path_of_realizable`).

**All Perfect** (`AP.v`): time is split into discrete timesteps.  Within
one timestep the player can make any finite sequence of single-sensor
touches, and every active slide sees every touch.

- A touch note is cleared if its sensor is touched during its timestep.
- A slide is cleared if it is completed during exactly its end timestep,
  neither earlier nor later.
- A slide's steps must be touched in order.  A step may be skipped, but
  never two in a row and never the last one.
- `can_ap c` means some input clears every note of `c`.

`AP.v` also has an executable checker, `chart_okb`, proved equivalent to
`can_ap`, and `Autoplay.v` builds inputs from a few player choices.
Together they let gadgets be tested with `vm_compute`.

**3SAT** (`SAT.v`): literals, clauses, CNF formulas, assignments,
`satisfiable` and `is_3cnf`.

## The reduction

`Reduction.v` defines `reduce : cnf -> chart`.  Time is split into
batches of 100 timesteps.

- **Core loop**: `4^6v4`, which touches A4 A5 A6 B6 C B4 A4.
- **Separators**: slides repeating the core loop *n* times from time 1 to
  time 100·*n*, plus a forced `A4` touch at 100·*n* − 1.  They act as a
  clock: during batch *n* every slide in the loop is in loop *n* + 1.
- **Parking**: touching `A5` while separator *n* waits on its final `A4`
  "parks" it there while the longer separators run ahead.  This cannot be
  ruled out entirely, since the player chooses the order of touches within
  a timestep.  The forced `A4` completes any separator parked before
  100·*n* − 1, too early.  Parking after that only moves the longer
  separators ahead, which the soundness proof shows is harmless.
- **Literal slides**: one per occurrence of a literal.
  - The prefix depends on polarity: `1-4` (via `B2`) for x, `1^4` (via
    `A2`) for ¬x.
  - Next come loops that last until the clause's batch.
  - The tail depends on the literal's position in its clause and ends on
    `A8`, `A1` or `B1`.
  - A literal that enters the loop *early* is false; one that enters a
    loop *late* is true.
- **Selection** (one per variable):
  - A `2v7` slide forces the player to touch `A2` or `B2`, which pushes
    one polarity into the loop early.
  - Forced touches `A5 A6 B6` then keep it in step with the separators.
  - A later flush (`A2 B2 A4`) brings the other polarity in late.
- **Clause** (one per clause):
  - Forced touches move every early literal's tail into place.
  - An `8-2` slide then needs `A8`, `A1` or `B1`.  Touching one completes
    the matching literal early (a miss) unless that literal is late, i.e.
    true.

`Minimal.v` is a hand-built instance for (x ∨ x ∨ ¬x) that shows the
idea.  It predates the forced `A4` touches, so it is not guarded against
parking.

## Status

- **Model and checker**: complete.
- **`reduce_correct`**: proved, with no axioms.
- **`reduce_complete`** (satisfiable → can AP): the honest strategy is
  written in closed form as `honest_input`, one kind of batch at a time,
  and every slide is followed batch by batch.  `check` also autoplays the
  honest strategy on small formulas.
- **`reduce_sound`** (can AP → satisfiable): the assignment is read off
  the input (`sound_assignment`: x is false iff `B2` is touched during its
  selection).  A false literal enters the loop early, and stays at least
  in step with the longest separator, because a slide's progress is
  monotone in where it starts.  The forced `A4` stops the separators from
  being ahead when it enters.  At its clause it is therefore on its tail,
  and answering 8-2 with its sensor completes it too early.  The attacks
  found while designing the gadgets are kept as examples in `ReductionTests.v`.

## Files

| File | Contents |
|---|---|
| `Sensor.v` | Sensors, positions, rotation and mirroring |
| `Slide.v` | Steps, shapes, segments, chaining, path notation |
| `Shapes.v` | The 31 slide shapes ([reference](https://drive.google.com/file/d/1h8pknfQQs9vIt4CaRTMl_hXc41eruvwJ/view)) |
| `Chart.v` | Touch notes, slides, charts |
| `AP.v` | Slide progress, AP semantics, executable checker |
| `SAT.v` | CNF formulas and satisfiability |
| `Build.v` | Building slide paths from simai-style moves |
| `Autoplay.v` | Generating inputs from player choices |
| `Examples.v` | Separator sanity checks |
| `Minimal.v` | Hand-built (x ∨ x ∨ ¬x) chart |
| `Reduction.v` | The reduction and its correctness proofs |
| `ReductionTests.v` | `vm_compute` tests of honest play, and attacks |
