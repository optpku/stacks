# Pi Transcendence Chap09 run

This directory contains the normalized input for the Chap09 pi-transcendence statement -> refine -> proof run.

- `pi_transcendence.input.json`: item array uploaded as `input_json`.
- `pi_transcendence.request.json`: full repo-job request payload.
- Generated Lean targets are `PI_01.lean` through `PI_19.lean`.

Note (2026-07-10): `PI_03`, `PI_11`, `PI_16`–`PI_19` (the in-house weak-Lindemann route ending in
`transcendental_real_pi`) were removed as redundant: `Example_9_26_2` uses mathlib's
`Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart` (canonical owner) instead, and the
removed files were unreferenced from the Chap09 aggregate closure.
