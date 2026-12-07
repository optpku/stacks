# Proof debt: formally etale lifting

The three declarations in `Etale/Lifting.lean` are statement-stage views of
Mathlib's `Algebra.FormallyEtale.iff_comp_bijective` and
`Algebra.FormallyEtale.comp_bijective`.  They require no new data, choice, or
local instance.

## API design rationale

`Algebra.FormallyEtale` remains the canonical predicate.  The iff and the two
directional readouts are separated so a caller can use either recognition or
application without reconstructing a postcomposition bijection.  The canonical
test universe is retained in the iff/constructor to match Mathlib's theorem,
while `existsUnique_lift` is universe-polymorphic for downstream targets.  The
ambient `[Algebra R A]` is an instance parameter because it is canonical
structure data; no local `letI` is exposed in the public statement.

| Proof unit | Required mathematical content |
|---|---|
| `Algebra.FormallyEtale.iff_existsUnique_lift` | Convert bijectivity of postcomposition with `Ideal.Quotient.mkₐ` into pointwise unique existence in Mathlib's canonical test universe. |
| `Algebra.FormallyEtale.existsUnique_lift` | Evaluate the canonical bijection at a map `g` in an arbitrary target universe and rewrite bijectivity as `∃!`. |
| `Algebra.FormallyEtale.of_existsUnique_lift` | Recover the canonical bijectivity criterion from the supplied pointwise unique-lift hypothesis. |
