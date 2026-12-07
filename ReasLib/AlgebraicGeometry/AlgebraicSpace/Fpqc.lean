module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Algebraic spaces as fpqc sheaves

The functor of points of an algebraic space over a scheme satisfies fpqc descent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The functor of points of an algebraic space over `S` is a sheaf for the fpqc topology
on the big site of schemes over `S`. -/
@[stacks 0APL]
theorem isSheaf_fpqc {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) X.functorOfPoints :=
  sorry

/-- A flat, surjective, quasi-compact morphism of schemes over the base is
an actual singleton cover in the induced fpqc topology. -/
theorem fpqcSingleton_mem {S : Scheme.{u}} {U T : Over S} (f : U ⟶ T)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] :
    Sieve.generate (Presieve.singleton f) ∈ (Scheme.fpqcTopology.over S) T := by
  rw [← Presieve.ofArrows_pUnit.{0}]
  change Sieve.ofArrows _ (fun _ : PUnit ↦ f) ∈ _
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  simpa only [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
    (Precoverage.generate_mem_toGrothendieck f.left.singleton_mem_fpqcPrecoverage)

/-- Gabber's sheaf certificate applied to a specified singleton cover. -/
theorem fpqcSingleton_isSheafFor {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U T : Over S} (f : U ⟶ T)
    (hf : Sieve.generate (Presieve.singleton f) ∈ (Scheme.fpqcTopology.over S) T) :
    Presieve.IsSheafFor X.functorOfPoints (Presieve.singleton f) :=
  (Presieve.isSheafFor_iff_generate _).mpr ((isSheaf_fpqc X).isSheafFor _ hf)

/-- The family retains the given section on the specified covering scheme. -/
def fpqcCompatibleFamily {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U T : Over S} (f : U ⟶ T) (h : yoneda.obj U ⟶ X.functorOfPoints) :
    (Presieve.singleton f).FamilyOfElements X.functorOfPoints :=
  (Presieve.FamilyOfElements.singletonEquiv X.functorOfPoints f).symm (yonedaEquiv h)

/-- Equality on the actual Čech pair gives compatibility of the singleton family. -/
theorem fpqcCompatibleFamily_compatible {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U T : Over S} (f : U ⟶ T) (h : yoneda.obj U ⟶ X.functorOfPoints)
    (hc : yoneda.map (pullback.fst f f) ≫ h = yoneda.map (pullback.snd f f) ≫ h) :
    (fpqcCompatibleFamily X f h).Compatible := by
  apply (Presieve.FamilyOfElements.compatible_singleton_iff f _).mpr
  intro W a b hab
  simp only [fpqcCompatibleFamily, Presieve.FamilyOfElements.singletonEquiv_symm_apply_self]
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
  apply congrArg yonedaEquiv
  have hw := congrArg (fun k ↦ yoneda.map (pullback.lift a b hab) ≫ k) hc
  simpa only [← Category.assoc, ← Functor.map_comp, pullback.lift_fst,
    pullback.lift_snd] using hw

/-- Descend a compatible map by the sheaf's amalgamation API for the actual cover.
The only sheafness input is `isSheaf_fpqc`; no new existence or bijectivity
certificate is used to select a morphism. -/
def fpqcDescend {S : Scheme.{u}} (X : AlgebraicSpace S) {U T : Over S} (f : U ⟶ T)
    (hf : Sieve.generate (Presieve.singleton f) ∈ (Scheme.fpqcTopology.over S) T)
    (h : yoneda.obj U ⟶ X.functorOfPoints)
    (hc : yoneda.map (pullback.fst f f) ≫ h = yoneda.map (pullback.snd f f) ≫ h) :
    yoneda.obj T ⟶ X.functorOfPoints :=
  yonedaEquiv.symm ((fpqcSingleton_isSheafFor X f hf).amalgamate
    (fpqcCompatibleFamily X f h) (fpqcCompatibleFamily_compatible X f h hc))

/-- Restricting the glued morphism recovers the supplied morphism. -/
theorem fpqcDescend_comp {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U T : Over S} (f : U ⟶ T)
    (hf : Sieve.generate (Presieve.singleton f) ∈ (Scheme.fpqcTopology.over S) T)
    (h : yoneda.obj U ⟶ X.functorOfPoints)
    (hc : yoneda.map (pullback.fst f f) ≫ h = yoneda.map (pullback.snd f f) ≫ h) :
    yoneda.map f ≫ fpqcDescend X f hf h hc = h := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality]
  simpa only [fpqcDescend, Equiv.apply_symm_apply, fpqcCompatibleFamily,
    Presieve.FamilyOfElements.singletonEquiv_symm_apply_self] using
    (fpqcSingleton_isSheafFor X f hf).valid_glue
      (fpqcCompatibleFamily_compatible X f h hc) f (Presieve.singleton_self f)

/-- Two morphisms into an algebraic space agree if they agree on an fpqc cover. -/
theorem fpqc_hom_ext {S : Scheme.{u}} (X : AlgebraicSpace S)
    {U T : Over S} (f : U ⟶ T)
    (hf : Sieve.generate (Presieve.singleton f) ∈ (Scheme.fpqcTopology.over S) T)
    {a b : yoneda.obj T ⟶ X.functorOfPoints}
    (hab : yoneda.map f ≫ a = yoneda.map f ≫ b) : a = b := by
  apply yonedaEquiv.injective
  apply (Presieve.isSeparatedFor_singleton.mp
    (fpqcSingleton_isSheafFor X f hf).isSeparatedFor)
  simpa only [yonedaEquiv_naturality] using congrArg yonedaEquiv hab

end AlgebraicGeometry.AlgebraicSpace
