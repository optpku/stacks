# Proof Debt: Ideal-Power Detection for Pseudo-Coherent Homology

## API design

`CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_finite_single_nonzero_of_mod_maximalIdeal_nontrivial`
belongs to the pseudo-coherent object namespace because pseudo-coherence is the reusable input.
The maximal ideal is explicit while `[m.IsMaximal]` is canonical instance data. The conclusion
keeps both `Module.Finite` and `Module.IsAnnihilatedByPower` visible: downstream amplitude
arguments need the finite target and its ideal-power support separately. The chosen target and
morphism occur only under `Exists`, so statement-stage `sorry` does not create non-Prop data.

## Proof strategy

Apply the finitely presented single-object embedding, use Artin-Rees on the image in its target,
and quotient by a sufficiently large power of the maximal ideal. Nakayama's criterion preserves a
nonzero class while the quotient is finite and annihilated by an ideal power.

## Proof-unit manifest

The following declaration in
`ReasLib/Algebra/Homology/DerivedCategory/PseudoCoherent/IdealPower.lean`
has body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.IsPseudoCoherent.exists_finite_single_nonzero_of_mod_maximalIdeal_nontrivial`
