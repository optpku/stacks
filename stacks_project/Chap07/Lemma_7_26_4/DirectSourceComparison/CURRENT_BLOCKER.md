# Status: `DirectSourceComparison.lean`

Last checked: 2026-06-24 with:

```bash
lake env lean -T20000 \
  stacks_project/Chap07/Lemma_7_26_4/DirectSourceComparison.lean
```

Current status:

- `DirectSourceComparison.lean` compiles.
- `stacks_project.Chap07.Lemma_7_26_4` builds.
- All Lean files directly under `DirectSourceComparison/` compile with `lake env lean -T20000`.
- The old HEq blockers in `localized_cover_descent_q_component_presheaf_hom_descent`
  and `localized_cover_descent_glued_descent_iso_comm` have been resolved in the
  main file.
- The obsolete `DirectSectionArrowMapProbe2.lean` proof probe and
  `DirectSectionArrowMapStuck.lean` blocker copy have been reduced to lightweight compatibility
  files; the completed proof is in `DirectSectionArrowMapProof.lean` and the main proof chain.

Proof discipline:

Use named equalities, named HEq bridges, `rw`, and `calc`. Do not use broad
`simpa` or a large `simp` list to make Lean guess transport-heavy targets.
