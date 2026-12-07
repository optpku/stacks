module
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Ext
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.SquareZero
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open HomologicalComplex DerivedCategory
open Opposite TrivSqZeroExt
open scoped DerivedExt SheafOfModules.RingedSite
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `singleFunctor`, and Ext must share that same derived-category instance.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
-- Local instance justification (defeq pin): the commutative-sheaf presentation uses the same standard derived-category owner, exposed through the site-level spelling.
attribute [local instance] HasDerivedCategory.standard

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O_B' O_B O : Sheaf J CommRingCat.{w}}
variable {π : O_B' ⟶ O_B} [Sheaf.IsLocallySurjective π]
variable {hπ : KernelIdeal.IsSquareZero π}
variable {fSharp : O_B ⟶ O}
variable {G : SheafOfModules (ringSheaf J O)}
variable {c :
    hπ.targetModule (KernelIdeal.quotientComparison_isIso π) ⟶
      (restrictionAlong fSharp).obj G}

namespace Difference
variable (S₁ S₂ : Solution π hπ fSharp G c)

/-- Common generators are pairs of sections with the same image in O. -/
def generators : Sheaf J (Type w) :=
  (sheafForget J).obj (Limits.pullback S₁.proj S₂.proj)

/-- The common generators map to their shared value in the target ring sheaf. -/
def assignment : generators S₁ S₂ ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp) :=
  (sheafForget J).map (Limits.pullback.fst S₁.proj S₂.proj ≫ S₁.proj)

/-- The front projection of the common generator sheaf. -/
def frontAssignment : generators S₁ S₂ ⟶ (sheafForget J).obj S₁.middle :=
  (sheafForget J).map (Limits.pullback.fst S₁.proj S₂.proj)

/-- The back projection of the common generator sheaf. -/
def backAssignment : generators S₁ S₂ ⟶ (sheafForget J).obj S₂.middle :=
  (sheafForget J).map (Limits.pullback.snd S₁.proj S₂.proj)

/-- Evaluation of the thickened-base polynomial algebra on the common generators. -/
def eval : O_B' [generators S₁ S₂] ⟶ O :=
  (FreeAlgebra.evaluation (Under.mk (π ≫ fSharp))
    (generators S₁ S₂) (assignment S₁ S₂)).right

/-- The two-term cotangent complex of the thickened-base common presentation. -/
abbrev liftedComplex :=
  Presentation.complex (FreeAlgebra.base O_B' (generators S₁ S₂)) (eval S₁ S₂)


set_option backward.isDefEq.respectTransparency false in
/-- Reduction of the common polynomial presentation along the fixed base extension. -/
def basePresentationHom :
    Presentation.Hom (FreeAlgebra.base O_B' (generators S₁ S₂)) (eval S₁ S₂)
      (FreeAlgebra.base O_B (generators S₁ S₂))
      (FreeAlgebra.evaluation (Under.mk fSharp) (generators S₁ S₂) (assignment S₁ S₂)).right where
  base := π
  middle := (FreeAlgebra.evaluation
    (Under.mk (π ≫ FreeAlgebra.base O_B (generators S₁ S₂)))
    (generators S₁ S₂) (FreeAlgebra.generator O_B (generators S₁ S₂))).right
  target := 𝟙 O
  baseSq := ⟨by
    exact (FreeAlgebra.evaluation
        (Under.mk (π ≫ FreeAlgebra.base O_B (generators S₁ S₂)))
        (generators S₁ S₂) (FreeAlgebra.generator O_B (generators S₁ S₂))).w.symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (Under.mk (π ≫ fSharp))
      (generators S₁ S₂) (assignment S₁ S₂)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      change (π ≫ FreeAlgebra.base O_B (generators S₁ S₂)) ≫ _ = π ≫ fSharp
      rw [Category.assoc, FreeAlgebra.evaluation_base]
      rfl
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator]
      exact FreeAlgebra.evaluation_generator _ _ _⟩

/-- The conormal comparison induced by reduction of the base ring sheaf. -/
def conormalComparison : (liftedComplex S₁ S₂).X (-1) ⟶
    (Presentation.ofGenerators (generators S₁ S₂) (assignment S₁ S₂)).X (-1) :=
  ((extendComplexIdIso O).inv.app (liftedComplex S₁ S₂) ≫
    Presentation.Hom.map (basePresentationHom S₁ S₂)).f (-1)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the common presentation in the front extension. -/
def frontPresentationHom :
    Presentation.Hom (FreeAlgebra.base O_B' (generators S₁ S₂)) (eval S₁ S₂)
      (𝟙 S₁.middle) S₁.proj where
  base := S₁.structureMap
  middle := (FreeAlgebra.evaluation (Under.mk S₁.structureMap)
    (generators S₁ S₂) (frontAssignment S₁ S₂)).right
  target := 𝟙 O
  baseSq := ⟨by
    rw [Category.comp_id]
    exact (FreeAlgebra.evaluation (Under.mk S₁.structureMap)
      (generators S₁ S₂) (frontAssignment S₁ S₂)).w.symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (Under.mk (π ≫ fSharp))
      (generators S₁ S₂) (assignment S₁ S₂)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      exact S₁.commutes
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator]
      rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the common presentation in the back extension. -/
def backPresentationHom :
    Presentation.Hom (FreeAlgebra.base O_B' (generators S₁ S₂)) (eval S₁ S₂)
      (𝟙 S₂.middle) S₂.proj where
  base := S₂.structureMap
  middle := (FreeAlgebra.evaluation (Under.mk S₂.structureMap)
    (generators S₁ S₂) (backAssignment S₁ S₂)).right
  target := 𝟙 O
  baseSq := ⟨by
    rw [Category.comp_id]
    exact (FreeAlgebra.evaluation (Under.mk S₂.structureMap)
      (generators S₁ S₂) (backAssignment S₁ S₂)).w.symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (Under.mk (π ≫ fSharp))
      (generators S₁ S₂) (assignment S₁ S₂)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      exact S₂.commutes
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator]
      change (sheafForget J).map (Limits.pullback.snd S₁.proj S₂.proj ≫ S₂.proj) =
        (sheafForget J).map (Limits.pullback.fst S₁.proj S₂.proj ≫ S₁.proj)
      exact congrArg (sheafForget J).map (Limits.pullback.condition (f := S₁.proj) (g := S₂.proj)).symm⟩

/-- The two genuine evaluations are subtracted after their specified kernel identifications. -/
def liftedDifference : (liftedComplex S₁ S₂).X (-1) ⟶ G :=
  ((extendComplexIdIso O).inv.app (liftedComplex S₁ S₂) ≫
    Presentation.Hom.map (backPresentationHom S₁ S₂)).f (-1) ≫
      @SquareZeroExtension.conormalToTarget _ _ _ _ _ _ _ _ _ _ _ S₂.proj
        S₂.proj_locallySurjective S₂.proj_squareZero ≫ S₂.kernelIso.hom -
  ((extendComplexIdIso O).inv.app (liftedComplex S₁ S₂) ≫
    Presentation.Hom.map (frontPresentationHom S₁ S₂)).f (-1) ≫
      @SquareZeroExtension.conormalToTarget _ _ _ _ _ _ _ _ _ _ _ S₁.proj
        S₁.proj_locallySurjective S₁.proj_squareZero ≫ S₁.kernelIso.hom

/-- Surjectivity is the conormal base-change quotient for the locally surjective π. -/
theorem conormalComparison_epi : Epi (conormalComparison S₁ S₂) := sorry

/-- Both solutions use the same specified map c on the base ideal, so their difference
annihilates the kernel of the conormal quotient. -/
theorem kernel_comp_difference :
    kernel.ι (conormalComparison S₁ S₂) ≫ liftedDifference S₁ S₂ = 0 := sorry

/-- Descend the evaluation difference along the specified conormal comparison.
Mathlib's `epiDesc` uses the unique inverse of the canonical coimage-to-target map
(`Abelian.factorThruCoimage`), followed by the cokernel eliminator. In particular,
its data is pinned to this comparison and the back-minus-front evaluation difference. -/
def conormalDifferenceOf (he : Epi (conormalComparison S₁ S₂)) :
    (Presentation.ofGenerators (generators S₁ S₂) (assignment S₁ S₂)).X (-1) ⟶ G :=
  @Abelian.epiDesc _ _ _ _ _ (conormalComparison S₁ S₂) he _
    (liftedDifference S₁ S₂) (kernel_comp_difference S₁ S₂)

/-- The descended map is pinned to the back-minus-front evaluation difference. -/
@[reassoc]
theorem conormalComparison_comp_conormalDifferenceOf
    (he : Epi (conormalComparison S₁ S₂)) :
    conormalComparison S₁ S₂ ≫ conormalDifferenceOf S₁ S₂ he =
      liftedDifference S₁ S₂ :=
  @Abelian.comp_epiDesc _ _ _ _ _ (conormalComparison S₁ S₂) he _
    (liftedDifference S₁ S₂) (kernel_comp_difference S₁ S₂)

/-- The common-generator map covers O since both projections are locally surjective. -/
theorem assignment_locallySurjective : IsLocallySurjective (assignment S₁ S₂) := by
  letI := S₁.proj_locallySurjective
  letI := S₂.proj_locallySurjective
  constructor
  intro U s
  apply J.superset_covering ?_
    (J.intersection_covering (Presheaf.imageSieve_mem J S₁.proj.hom s)
      (Presheaf.imageSieve_mem J S₂.proj.hom s))
  intro V g hg
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hg
  let F : Sheaf J CommRingCat.{w} ⥤ Type w :=
    sheafToPresheaf J CommRingCat.{w} ⋙
      (CategoryTheory.evaluation Cᵒᵖ CommRingCat.{w}).obj (op V) ⋙
        CategoryTheory.forget CommRingCat.{w}
  have hp := (IsPullback.of_hasPullback S₁.proj S₂.proj).map F
  obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback hp x y (hx.trans hy.symm)
  refine ⟨p, ?_⟩
  change S₁.proj.hom.app (op V)
    ((Limits.pullback.fst S₁.proj S₂.proj).hom.app (op V) p) = _
  change (Limits.pullback.fst S₁.proj S₂.proj).hom.app (op V) p = x at hp₁
  rw [hp₁, hx]
  rfl

/-- The polynomial evaluation on common generators locally covers the target. -/
theorem evaluation_locallySurjective : IsLocallySurjective
    (FreeAlgebra.evaluation (Under.mk fSharp) (generators S₁ S₂) (assignment S₁ S₂)).right := by
  have h := Presentation.evaluation_generator_eq (generators S₁ S₂) (assignment S₁ S₂)
  constructor
  intro U s
  have hs : Presheaf.imageSieve (assignment S₁ S₂).hom s ∈ J U :=
    (assignment_locallySurjective S₁ S₂).imageSieve_mem s
  apply J.superset_covering ?_ hs
  intro V g hg
  obtain ⟨x, hx⟩ := hg
  refine ⟨(FreeAlgebra.generator O_B (generators S₁ S₂)).hom.app (op V) x, ?_⟩
  have hh := congrArg (fun k ↦ k.hom.app (op V) x) h
  exact hh.trans hx

/-- Certificates for the fixed common presentation and its canonical comparison. -/
structure Certificates where
  /-- The specified conormal comparison is an epimorphism. -/
  epi : Epi (conormalComparison S₁ S₂)
  /-- The common generators locally cover the target. -/
  assignment : IsLocallySurjective (Difference.assignment S₁ S₂)
  /-- The polynomial evaluation is locally surjective. -/
  evaluation : IsLocallySurjective
    (FreeAlgebra.evaluation (Under.mk fSharp) (generators S₁ S₂)
      (Difference.assignment S₁ S₂)).right
  /-- The canonical presentation comparison is a quasi-isomorphism. -/
  quasiIso : QuasiIso (Presentation.toCanonicalMap (generators S₁ S₂)
    (Difference.assignment S₁ S₂))

/-- The canonical certificate family for the common presentation of two solutions. -/
def canonicalCertificates : Certificates S₁ S₂ where
  epi := conormalComparison_epi S₁ S₂
  assignment := assignment_locallySurjective S₁ S₂
  evaluation := evaluation_locallySurjective S₁ S₂
  quasiIso := by
    letI := evaluation_locallySurjective S₁ S₂
    exact Presentation.toCanonicalMap_quasiIso _ _

/-- The extension class of the descended back-minus-front conormal difference. -/
def extClassOf (cert : Certificates S₁ S₂) :
    Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G)) :=
  Presentation.derivedComparisonInvOf (generators S₁ S₂) (assignment S₁ S₂) cert.quasiIso ≫
    conormalHomClass fSharp G (generators S₁ S₂) (assignment S₁ S₂)
      (conormalDifferenceOf S₁ S₂ cert.epi)

end Difference
end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
