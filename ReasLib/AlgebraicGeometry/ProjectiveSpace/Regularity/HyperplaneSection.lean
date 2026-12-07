module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regularity
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HyperplaneSection.Cohomology

/-!
# Regularity of hyperplane restrictions

This file relates the canonical regularity predicates on standard projective spaces across a
hyperplane section transported from a chosen projective-space model.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The inclusion of a hyperplane transported from the zero scheme in a chosen projective-space
model to the standard ambient projective space. -/
noncomputable abbrev transportedHyperplaneInclusion
    {k : Type u} [Field k] {n : ℕ}
    (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
    (eQ : Q.scheme ≅ scheme k n) (s : Q.tautologicalSheaf.sections)
    (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s) :
    scheme k (n - 1) ⟶ scheme k n :=
  φ.hom ≫ Q.tautologicalZeroSchemeι s ≫ eQ.hom

/-- The pullback of a module sheaf to a hyperplane after transporting both the hyperplane and
the ambient projective space to their standard models. -/
noncomputable abbrev transportedHyperplaneRestriction
    {k : Type u} [Field k] {n : ℕ}
    (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
    (eQ : Q.scheme ≅ scheme k n) (s : Q.tautologicalSheaf.sections)
    (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s)
    (ℱ : (scheme k n).Modules) : (scheme k (n - 1)).Modules :=
  (Scheme.Modules.pullback (transportedHyperplaneInclusion Q eQ s φ)).obj ℱ

/-- Standard projective space admits a relative model compatible with all canonical twists.
For every nonzero tautological section, the hyperplane has a twist-compatible standard model.
The comparisons lie over `Spec k`, and transport of coherent sheaves remains coherent. This is
the model comparison needed to apply Stacks 08A0 and 089Z to canonical regularity in 08A5.
The witnesses are existential; no models or comparison isomorphisms are chosen as library data. -/
theorem exists_hyperplane_models_with_standardTwists
    {k : Type u} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (ℱ : (scheme k n).Modules) [ℱ.IsCoherent] :
    ∃ (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
      (eQ : Q.scheme ≅ scheme k n)
      (_ : ∀ d : ℤ,
        (Scheme.Modules.pullback eQ.hom).obj (twistingSheaf k n d) ≅
          @Scheme.Modules.tensorPowerInt Q.scheme Q.tautologicalSheaf
            Q.tautologicalSheaf_isInvertible d),
      eQ.hom ≫ toSpec k n = Q.hom ∧
        ((Scheme.Modules.pullback eQ.hom).obj ℱ).IsCoherent ∧
        ∀ (s : Q.tautologicalSheaf.sections),
          Q.tautologicalSheaf.unitHomEquiv.symm s ≠ 0 →
            ∃ (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s)
              (_ : ∀ d : ℤ,
                (Scheme.Modules.pullback (transportedHyperplaneInclusion Q eQ s φ)).obj
                    (twistingSheaf k n d) ≅ twistingSheaf k (n - 1) d),
              transportedHyperplaneInclusion Q eQ s φ ≫ toSpec k n = toSpec k (n - 1) ∧
                (transportedHyperplaneRestriction Q eQ s φ ℱ).IsCoherent := sorry

namespace IsMRegular

/-- Restriction to a hyperplane preserves canonical `m`-regularity when the hyperplane-section
sequence and the ambient and restricted twisting-sheaf comparisons are supplied. -/
theorem hyperplaneRestriction
    {k : Type u} [Field k] {n : ℕ} {m : ℤ}
    (ℱ : (scheme k n).Modules) [ℱ.IsCoherent]
    (𝒢 : (scheme k (n - 1)).Modules) [𝒢.IsCoherent]
    (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
    (eQ : Q.scheme ≅ scheme k n) (s : Q.tautologicalSheaf.sections)
    (hHyperplane : ProjectiveSpaceHyperplane Q (Q.tautologicalZeroSchemeι s))
    (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s)
    (h𝒢 : 𝒢 ≅ transportedHyperplaneRestriction Q eQ s φ ℱ)
    (hShortExact :
      hyperplaneSectionShortExactFor Q ((Scheme.Modules.pullback eQ.hom).obj ℱ) s)
    (hAmbientTwistIso : ∀ d : ℤ,
      (Scheme.Modules.pullback eQ.hom).obj (twistingSheaf k n d) ≅
        @Scheme.Modules.tensorPowerInt Q.scheme Q.tautologicalSheaf
          Q.tautologicalSheaf_isInvertible d)
    (hRestrictionTwistIso : ∀ d : ℤ,
      (Scheme.Modules.pullback (transportedHyperplaneInclusion Q eQ s φ)).obj
          (twistingSheaf k n d) ≅
        twistingSheaf k (n - 1) d)
    (hℱ : IsMRegular k n ℱ m) :
    IsMRegular k (n - 1) 𝒢 m := sorry

/-- Over an infinite field, restriction along the hyperplane cut out by a nonzero tautological
section preserves canonical `m`-regularity. -/
theorem hyperplaneRestriction_of_nonzero
    {k : Type u} [Field k] [Infinite k] {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (ℱ : (scheme k n).Modules) [ℱ.IsCoherent]
    (𝒢 : (scheme k (n - 1)).Modules) [𝒢.IsCoherent]
    (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
    (eQ : Q.scheme ≅ scheme k n) (s : Q.tautologicalSheaf.sections)
    (hs : Q.tautologicalSheaf.unitHomEquiv.symm s ≠ 0)
    (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s)
    (h𝒢 : 𝒢 ≅ transportedHyperplaneRestriction Q eQ s φ ℱ)
    (hShortExact :
      hyperplaneSectionShortExactFor Q ((Scheme.Modules.pullback eQ.hom).obj ℱ) s)
    (hAmbientTwistIso : ∀ d : ℤ,
      (Scheme.Modules.pullback eQ.hom).obj (twistingSheaf k n d) ≅
        @Scheme.Modules.tensorPowerInt Q.scheme Q.tautologicalSheaf
          Q.tautologicalSheaf_isInvertible d)
    (hRestrictionTwistIso : ∀ d : ℤ,
      (Scheme.Modules.pullback (transportedHyperplaneInclusion Q eQ s φ)).obj
          (twistingSheaf k n d) ≅
        twistingSheaf k (n - 1) d)
    (hℱ : IsMRegular k n ℱ m) :
    IsMRegular k (n - 1) 𝒢 m := by
  exact hyperplaneRestriction ℱ 𝒢 Q eQ s
    (ProjectiveSpaceHyperplane.zeroSchemeι Q s hs) φ h𝒢 hShortExact
    hAmbientTwistIso hRestrictionTwistIso hℱ

/-- Stacks 08A5 on standard projective space: an `m`-regular coherent sheaf over an
infinite field admits a nonzero hyperplane section with a short exact section sequence and an
`m`-regular restriction. The identification of the hyperplane with standard projective space
preserves all canonical twists; no model or twist-comparison hypotheses are required. -/
theorem exists_hyperplaneRestriction
    {k : Type u} [Field k] [Infinite k] {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (ℱ : (scheme k n).Modules) [ℱ.IsCoherent] (hℱ : IsMRegular k n ℱ m) :
    ∃ (Q : ProjectiveSpaceOver (Spec (CommRingCat.of k)) n)
      (eQ : Q.scheme ≅ scheme k n) (s : Q.tautologicalSheaf.sections)
      (φ : scheme k (n - 1) ≅ Q.tautologicalZeroScheme s),
      Q.tautologicalSheaf.unitHomEquiv.symm s ≠ 0 ∧
        hyperplaneSectionShortExactFor Q ((Scheme.Modules.pullback eQ.hom).obj ℱ) s ∧
        transportedHyperplaneInclusion Q eQ s φ ≫ toSpec k n = toSpec k (n - 1) ∧
        Nonempty (∀ d : ℤ,
          (Scheme.Modules.pullback (transportedHyperplaneInclusion Q eQ s φ)).obj
              (twistingSheaf k n d) ≅ twistingSheaf k (n - 1) d) ∧
        ∃ hcoh : (transportedHyperplaneRestriction Q eQ s φ ℱ).IsCoherent,
          @IsMRegular k _ (n - 1) (transportedHyperplaneRestriction Q eQ s φ ℱ) hcoh m := by
  obtain ⟨Q, eQ, hAmbientTwistIso, _, hAmbientCoherent, hHyperplanes⟩ :=
    exists_hyperplane_models_with_standardTwists hn ℱ
  letI := hAmbientCoherent
  obtain ⟨s, hs, _, hShortExact⟩ :=
    exists_nonzero_hyperplaneSection_shortExact_of_coherent Q hn
      ((Scheme.Modules.pullback eQ.hom).obj ℱ)
  obtain ⟨φ, hRestrictionTwistIso, hOver, hcoh⟩ := hHyperplanes s hs
  letI := hcoh
  refine ⟨Q, eQ, s, φ, hs, hShortExact, hOver, ⟨hRestrictionTwistIso⟩, hcoh, ?_⟩
  exact hyperplaneRestriction_of_nonzero hn ℱ
    (transportedHyperplaneRestriction Q eQ s φ ℱ) Q eQ s hs φ (Iso.refl _)
    hShortExact hAmbientTwistIso hRestrictionTwistIso hℱ

end IsMRegular

end AlgebraicGeometry.ProjectiveSpace
