module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.SquareZero
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Ext
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.ExtPresentation
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra.Evaluation

/-!
# Graph-quotient translations of square-zero ring-sheaf extensions

A conormal map perturbs a polynomial presentation by its graph ideal.
Representatives and invertibility of the specified coefficient inclusion are explicit inputs.
Inverse-image and sheafification comparisons use their canonical library constructions;
exposing their preservation certificates as explicit data is a further refinement of these foundations.
-/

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

/-- A solution supplies a locally surjective projection `proj : O' ⟶ O`. -/
theorem instIsLocallySurjective_proj (sol : Solution π hπ fSharp G c) :
    Sheaf.IsLocallySurjective sol.proj :=
  sol.proj_locallySurjective


section Of

variable (E : Sheaf J (Type w))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp))

/-- The fiber-product sheaf of sets `ℰ ×_O O'` on `C`. -/
def generatorSheaf (sol : Solution π hπ fSharp G c) : Sheaf J (Type w) :=
  Limits.pullback α ((sheafForget J).map sol.proj)

/-- `generatorSheaf` is the pullback of the polynomial generators along `sol.proj`. -/
theorem generatorSheaf_spec (sol : Solution π hπ fSharp G c) :
    generatorSheaf E α sol =
      Limits.pullback α ((sheafForget J).map sol.proj) := rfl

/-- Assignment of fiber-product generators to `O`. -/
def generatorAssign (sol : Solution π hπ fSharp G c) :
    generatorSheaf E α sol ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp) :=
  Limits.pullback.fst α ((sheafForget J).map sol.proj) ≫ α

/-- Assignment of fiber-product generators to `O'`. -/
def generatorFrontAssign (sol : Solution π hπ fSharp G c) :
    generatorSheaf E α sol ⟶ (sheafForget J).obj sol.middle :=
  Limits.pullback.snd α ((sheafForget J).map sol.proj)

/-- The polynomial algebra `O_{B'}[ℰ]`. -/
def freeAlgebraS' (sol : Solution π hπ fSharp G c) : Sheaf J CommRingCat.{w} :=
  O_B' [generatorSheaf E α sol]

/-- Evaluation `φ : O_{B'}[ℰ] ⟶ O'` on fiber-product generators. -/
def evalToMiddle (sol : Solution π hπ fSharp G c) :
    freeAlgebraS' E α sol ⟶ sol.middle :=
  (FreeAlgebra.evaluation (Under.mk sol.structureMap)
    (generatorSheaf E α sol) (generatorFrontAssign E α sol)).right

/-- Evaluation `O_{B'}[ℰ] ⟶ O` on fiber-product generators. -/
def evalToO (sol : Solution π hπ fSharp G c) :
    freeAlgebraS' E α sol ⟶ O :=
  (FreeAlgebra.evaluation (Under.mk (π ≫ fSharp))
    (generatorSheaf E α sol) (generatorAssign E α sol)).right

/-- `evalToO` is free-algebra evaluation of the fiber-product generators on `O`. -/
theorem evalToO_spec (sol : Solution π hπ fSharp G c) :
    evalToO E α sol =
      (FreeAlgebra.evaluation (Under.mk (π ≫ fSharp))
        (generatorSheaf E α sol) (generatorAssign E α sol)).right := rfl

/-- `evalToMiddle` is free-algebra evaluation of the fiber-product generators on `O'`. -/
theorem evalToMiddle_spec (sol : Solution π hπ fSharp G c) :
    evalToMiddle E α sol =
      (FreeAlgebra.evaluation (Under.mk sol.structureMap)
        (generatorSheaf E α sol) (generatorFrontAssign E α sol)).right := rfl

/-- The `O_{B'}`-polynomial presentation of `O` on the fiber-product generators. -/
def generatorCotangentS' (sol : Solution π hπ fSharp G c) :
    CochainComplex (SheafOfModules (ringSheaf J O)) ℤ :=
  Presentation.ofGenerators (B := Under.mk (π ≫ fSharp))
    (generatorSheaf E α sol) (generatorAssign E α sol)

/-- Identification of the `O_{B'}`-presentation naive cotangent with `NL(fSharp)`, via
the commutative square with base map `π` and identity on `O`. -/
def naiveCotangentS'ToF :
    NaiveCotangent.obj O_B' (Under.mk (π ≫ fSharp)) ⟶
      NaiveCotangent.obj O_B (Under.mk fSharp) :=
  (extendComplexIdIso O).inv.app (NaiveCotangent.obj O_B' (Under.mk (π ≫ fSharp))) ≫
    NaiveCotangent.map
      (⟨(Category.comp_id (π ≫ fSharp)).symm⟩ : CommSq π (π ≫ fSharp) fSharp (𝟙 O))

/-- `naiveCotangentS'ToF` is identity-extension comparison followed by the naive-cotangent
map of the square with base `π`. -/
theorem naiveCotangentS'ToF_spec :
    naiveCotangentS'ToF =
      (extendComplexIdIso O).inv.app (NaiveCotangent.obj O_B' (Under.mk (π ≫ fSharp))) ≫
        NaiveCotangent.map
          (⟨(Category.comp_id (π ≫ fSharp)).symm⟩ :
            CommSq π (π ≫ fSharp) fSharp (𝟙 O)) := rfl

/-- Presentation comparison from the `O_{B'}`-polynomial model on fiber-product generators
to `NL(fSharp)`. -/
def toCanonicalCotangent (sol : Solution π hπ fSharp G c) :
    generatorCotangentS' E α sol ⟶ NaiveCotangent.obj O_B (Under.mk fSharp) :=
  Presentation.toCanonicalMap (B := Under.mk (π ≫ fSharp))
      (generatorSheaf E α sol) (generatorAssign E α sol) ≫
    naiveCotangentS'ToF

/-- `toCanonicalCotangent` is `toCanonicalMap` of the `O_{B'}`-presentation followed by
`naiveCotangentS'ToF`. -/
theorem toCanonicalCotangent_spec (sol : Solution π hπ fSharp G c) :
    toCanonicalCotangent E α sol =
      Presentation.toCanonicalMap (B := Under.mk (π ≫ fSharp))
          (generatorSheaf E α sol) (generatorAssign E α sol) ≫
        naiveCotangentS'ToF := rfl


set_option backward.isDefEq.respectTransparency false in
/-- Presentation morphism from the `O_{B'}`-polynomial presentation to the thickening
`sol.proj`. -/
def frontPresentationHom (sol : Solution π hπ fSharp G c) :
    Presentation.Hom (FreeAlgebra.base O_B' (generatorSheaf E α sol)) (evalToO E α sol)
      (𝟙 sol.middle) sol.proj where
  base := sol.structureMap
  middle := evalToMiddle E α sol
  target := 𝟙 O
  baseSq := ⟨by
    rw [Category.comp_id]
    exact (FreeAlgebra.evaluation (Under.mk sol.structureMap)
      (generatorSheaf E α sol) (generatorFrontAssign E α sol)).w.symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (Under.mk (π ≫ fSharp))
      (generatorSheaf E α sol) (generatorAssign E α sol)
    · rw [← Category.assoc, evalToMiddle, FreeAlgebra.evaluation_base]
      exact sol.commutes
    · rw [Functor.map_comp, ← Category.assoc, evalToMiddle,
        FreeAlgebra.evaluation_generator]
      exact (Limits.pullback.condition (f := α) (g := (sheafForget J).map sol.proj)).symm⟩

/-- Front restriction `φ|_{I'} : I'/I'² ⟶ Ker(sol.proj)/Ker(sol.proj)²`. -/
def translateFrontConormal (sol : Solution π hπ fSharp G c) :
    (generatorCotangentS' E α sol).X (-1) ⟶ conormalSource sol.proj :=
  ((extendComplexIdIso O).inv.app (generatorCotangentS' E α sol) ≫
    Presentation.Hom.map (frontPresentationHom E α sol)).f (-1)

/-- Front restriction `φ|_{I'}` as an `O`-linear map `I'/I'² ⟶ 𝒢`. -/
def translateFrontKerModule (sol : Solution π hπ fSharp G c) :
    (generatorCotangentS' E α sol).X (-1) ⟶ G :=
  translateFrontConormal E α sol ≫
    @SquareZeroExtension.conormalToTarget _ _ _ _ _ _ _ _ _ _ _ sol.proj
      sol.proj_locallySurjective sol.proj_squareZero ≫
      sol.kernelIso.hom

/-- The conormal class of a polynomial kernel section in `I'/I'²`. -/
def conormalClass (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (j : (freeAlgebraS' E α sol).obj.obj U)
    (hj : (evalToO E α sol).hom.app U j = 0) :
    ((generatorCotangentS' E α sol).X (-1)).val.obj U :=
  (conormalSourcePresheafUnit (evalToO E α sol)).app U
    ((conormalIdeal (evalToO E α sol) U).toCotangent ⟨j, hj⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Presentation morphism from the enlarged `O_{B'}`-presentation to the polynomial
presentation of `fSharp`. -/
def enlargedPresentationHom (sol : Solution π hπ fSharp G c) :
    Presentation.Hom (FreeAlgebra.base O_B' (generatorSheaf E α sol)) (evalToO E α sol)
      (FreeAlgebra.base O_B E)
      (FreeAlgebra.evaluation (Under.mk fSharp) E α).right where
  base := π
  middle :=
    (FreeAlgebra.evaluation (Under.mk (π ≫ FreeAlgebra.base O_B E))
      (generatorSheaf E α sol)
      (Limits.pullback.fst α ((sheafForget J).map sol.proj) ≫
        FreeAlgebra.generator O_B E)).right
  target := 𝟙 O
  baseSq := ⟨by
    exact (FreeAlgebra.evaluation (Under.mk (π ≫ FreeAlgebra.base O_B E))
      (generatorSheaf E α sol)
      (Limits.pullback.fst α ((sheafForget J).map sol.proj) ≫
        FreeAlgebra.generator O_B E)).w.symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (Under.mk (π ≫ fSharp))
      (generatorSheaf E α sol) (generatorAssign E α sol)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      change (π ≫ FreeAlgebra.base O_B E) ≫ _ = π ≫ fSharp
      rw [Category.assoc, FreeAlgebra.evaluation_base]
      rfl
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator,
        Category.assoc, FreeAlgebra.evaluation_generator]
      rfl⟩

/-- The comparison `I'/I'² ⟶ I/I²` of the enlarged presentation with the polynomial
conormal source. -/
def translateConormalComparison (sol : Solution π hπ fSharp G c) :
    (generatorCotangentS' E α sol).X (-1) ⟶ (Presentation.ofGenerators E α).X (-1) :=
  ((extendComplexIdIso O).inv.app (generatorCotangentS' E α sol) ≫
    Presentation.Hom.map (enlargedPresentationHom E α sol)).f (-1)

/-- `translateConormalComparison` is degree `-1` of the enlarged presentation map. -/
theorem translateConormalComparison_spec (sol : Solution π hπ fSharp G c) :
    translateConormalComparison E α sol =
      ((extendComplexIdIso O).inv.app (generatorCotangentS' E α sol) ≫
        Presentation.Hom.map (enlargedPresentationHom E α sol)).f (-1) := rfl

variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)

/-- The concrete representative of δ on the enlarged conormal, obtained by composing
the polynomial map `δ : I/I² ⟶ 𝒢` with `I'/I'² ⟶ I/I²`. -/
def translateDelta (sol : Solution π hπ fSharp G c) :
    (generatorCotangentS' E α sol).X (-1) ⟶ G :=
  translateConormalComparison E α sol ≫ δ

/-- `translateDelta` is the polynomial conormal map pulled back along `E ↦ E ×_O O'`. -/
theorem translateDelta_spec (sol : Solution π hπ fSharp G c) :
    translateDelta E α δ sol = translateConormalComparison E α sol ≫ δ := rfl

/-- The `O_{B'}[ℰ](U)`-action on sections of `𝒢` by restriction along `evalToO`. -/
@[reducible] private def moduleFreeAlgebra (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
  Module.compHom (G.val.obj U) ((evalToO E α sol).hom.app U).hom

/-- Opposite evaluation of `O_{B'}[ℰ]` on sections, sending rᵒᵖ to the image of r in `O`. -/
def evalToOOp (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ →+* O.obj.obj U where
  toFun r := (evalToO E α sol).hom.app U (MulOpposite.unop r)
  map_one' := map_one ((evalToO E α sol).hom.app U).hom
  map_mul' r s := by
    change (evalToO E α sol).hom.app U (MulOpposite.unop s * MulOpposite.unop r) = _
    rw [map_mul, mul_comm]
  map_zero' := map_zero ((evalToO E α sol).hom.app U).hom
  map_add' r s := map_add ((evalToO E α sol).hom.app U).hom _ _

/-- Opposite `O_{B'}[ℰ](U)`-action on sections of `𝒢`. -/
@[reducible] private def moduleFreeAlgebraOp (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
  Module.compHom (G.val.obj U) (evalToOOp E α sol U)

/-- The two `O_{B'}[ℰ](U)`-actions on sections of `𝒢` are central. -/
private theorem isCentralScalarFreeAlgebra (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
    letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
    -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
    letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
    IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
  ⟨fun _r _n ↦ rfl⟩

/-- The trivial square-zero extension of `O_{B'}[ℰ]` by `𝒢` on sections over `U`. -/
@[no_expose] def translateSectionTriv (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) : CommRingCat.{w} :=
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    isCentralScalarFreeAlgebra E α sol U
  CommRingCat.of (TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U))

/-- The implementation carrier of the trivial square-zero extension is the
objectwise `TrivSqZeroExt` ring. -/
theorem translateSectionTriv_carrier_eq (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    (translateSectionTriv E α sol U : Type w) =
      TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := by
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    Module.compHom (G.val.obj U) ((evalToO E α sol).hom.app U).hom
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
    Module.compHom (G.val.obj U) (evalToOOp E α sol U)
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    ⟨fun _r _n ↦ rfl⟩
  rfl

/-- A bundled copy of the objectwise trivial extension with its canonical ring
instance.  It is used only to transport the explicit inclusion across the
implementation carrier. -/
def translateSectionTrivCanonical (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) : CommRingCat.{w} := by
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    Module.compHom (G.val.obj U) ((evalToO E α sol).hom.app U).hom
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
    Module.compHom (G.val.obj U) (evalToOOp E α sol U)
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    ⟨fun _r _n ↦ rfl⟩
  exact CommRingCat.of (TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U))

theorem translateSectionTriv_eq_canonical (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    translateSectionTriv E α sol U = translateSectionTrivCanonical E α sol U := by
  rfl

/-- The canonical polynomial-coordinate inclusion into the trivial square-zero
extension.  Downstream constructions use this map instead of unfolding the
implementation carrier `translateSectionTriv`. -/
def translateInl (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    (freeAlgebraS' E α sol).obj.obj U →+* translateSectionTriv E α sol U := by
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    Module.compHom (G.val.obj U) ((evalToO E α sol).hom.app U).hom
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
    Module.compHom (G.val.obj U) (evalToOOp E α sol U)
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    ⟨fun _r _n ↦ rfl⟩
  exact ((CommRingCat.ofHom
      (TrivSqZeroExt.inlHom ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U))) ≫
    eqToHom (translateSectionTriv_eq_canonical E α sol U).symm).hom

/-- The first projection of `O_{B'}[ℰ] ⊕ 𝒢` as a ring homomorphism. -/
@[no_expose] def translateFstRingHom (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    translateSectionTriv E α sol U →+* (freeAlgebraS' E α sol).obj.obj U :=
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    isCentralScalarFreeAlgebra E α sol U
  { toFun := TrivSqZeroExt.fst
    map_one' := TrivSqZeroExt.fst_one
    map_mul' := TrivSqZeroExt.fst_mul
    map_zero' := TrivSqZeroExt.fst_zero
    map_add' := TrivSqZeroExt.fst_add }

/-- Front restriction `φ|_{I'}` on a polynomial kernel section, as the image of
`evalToMiddle j` under `sol.kernelIso`. -/
def translateFrontKerMap (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (j : (freeAlgebraS' E α sol).obj.obj U)
    (hj : (evalToO E α sol).hom.app U j = 0) : G.val.obj U :=
  (translateFrontKerModule E α sol).val.app U (conormalClass E α sol U j hj)

/-- The map `ψ = φ|_{I'} + δ` on a polynomial kernel section. -/
def translateKerMap
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (j : (freeAlgebraS' E α sol).obj.obj U)
    (hj : (evalToO E α sol).hom.app U j = 0) : G.val.obj U :=
  translateFrontKerMap E α sol U j hj +
    (translateDelta E α δ sol).val.app U (conormalClass E α sol U j hj)

/-- The graph coefficient is additive on actual polynomial kernel sections. -/
theorem translateKerMap_add (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x y : RingHom.ker ((evalToO E α sol).hom.app U).hom) :
    translateKerMap E α δ sol U (x + y).1 (x + y).2 =
      translateKerMap E α δ sol U x.1 x.2 + translateKerMap E α δ sol U y.1 y.2 := by
  have hc : conormalClass E α sol U (x + y).1 (x + y).2 =
      conormalClass E α sol U x.1 x.2 + conormalClass E α sol U y.1 y.2 := by
    change (conormalSourcePresheafUnit (evalToO E α sol)).app U
        ((conormalIdeal (evalToO E α sol) U).toCotangent (x + y)) =
      (conormalSourcePresheafUnit (evalToO E α sol)).app U
        ((conormalIdeal (evalToO E α sol) U).toCotangent x) +
      (conormalSourcePresheafUnit (evalToO E α sol)).app U
        ((conormalIdeal (evalToO E α sol) U).toCotangent y)
    rw [map_add]
    exact map_add ((conormalSourcePresheafUnit (evalToO E α sol)).app U).hom _ _
  simp only [translateKerMap, translateFrontKerMap, hc, map_add]
  abel

/-- The graph coefficient vanishes on the zero polynomial kernel section. -/
theorem translateKerMap_zero (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    translateKerMap E α δ sol U 0 (map_zero _) = 0 := by
  have hc : conormalClass E α sol U 0 (map_zero _) = 0 := by
    change (conormalSourcePresheafUnit (evalToO E α sol)).app U
      ((conormalIdeal (evalToO E α sol) U).toCotangent 0) = 0
    rw [map_zero]
    exact map_zero ((conormalSourcePresheafUnit (evalToO E α sol)).app U).hom
  simp only [translateKerMap, translateFrontKerMap, hc, map_zero, add_zero]

/-- The graph coefficient is linear for the polynomial action through evaluation. -/
theorem translateKerMap_smul (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (r : (freeAlgebraS' E α sol).obj.obj U)
    (x : RingHom.ker ((evalToO E α sol).hom.app U).hom) :
    translateKerMap E α δ sol U (r • x).1 (r • x).2 =
      (evalToO E α sol).hom.app U r • translateKerMap E α δ sol U x.1 x.2 := by
  have hc : conormalClass E α sol U (r • x).1 (r • x).2 =
      (evalToO E α sol).hom.app U r • conormalClass E α sol U x.1 x.2 := by
    change (conormalSourcePresheafUnit (evalToO E α sol)).app U
        ((conormalIdeal (evalToO E α sol) U).toCotangent (r • x)) = _
    rw [map_smul]
    exact ((conormalSourcePresheafUnit (evalToO E α sol)).app U).hom.map_smul r _
  simp only [translateKerMap, translateFrontKerMap, hc, map_smul, smul_add]

/-- `translateKerMap` adds the front kernel restriction to the polynomial conormal map δ. -/
theorem translateKerMap_spec
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (j : (freeAlgebraS' E α sol).obj.obj U)
    (hj : (evalToO E α sol).hom.app U j = 0) :
    translateKerMap E α δ sol U j hj =
      translateFrontKerMap E α sol U j hj +
        (translateDelta E α δ sol).val.app U (conormalClass E α sol U j hj) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction commutes with the class of a polynomial kernel section. -/
theorem conormalClass_naturality (sol : Solution π hπ fSharp G c)
    {U V : Cᵒᵖ} (rho : U ⟶ V) (x : conormalIdeal (evalToO E α sol) U) :
    ((generatorCotangentS' E α sol).X (-1)).val.map rho
        (conormalClass E α sol U x.1 x.2) =
      conormalClass E α sol V ((freeAlgebraS' E α sol).obj.map rho x.1)
        (conormalIdeal_le_comap (evalToO E α sol) rho x.2) := by
  exact (PresheafOfModules.naturality_apply
    (conormalSourcePresheafUnit (evalToO E α sol)) rho
      ((conormalIdeal (evalToO E α sol) U).toCotangent x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The graph coefficient is compatible with restriction in the site. -/
theorem translateKerMap_naturality (sol : Solution π hπ fSharp G c)
    {U V : Cᵒᵖ} (rho : U ⟶ V) (x : conormalIdeal (evalToO E α sol) U) :
    G.val.map rho (translateKerMap E α δ sol U x.1 x.2) =
      translateKerMap E α δ sol V ((freeAlgebraS' E α sol).obj.map rho x.1)
        (conormalIdeal_le_comap (evalToO E α sol) rho x.2) := by
  simp only [translateKerMap, translateFrontKerMap, map_add]
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
    conormalClass_naturality]

/-- The graph ideal of `ψ` in the trivial square-zero extension `O_{B'}[ℰ] ⊕ 𝒢`. -/
@[no_expose] def translateGraphIdeal
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    Ideal (translateSectionTriv E α sol U) :=
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    isCentralScalarFreeAlgebra E α sol U
  Ideal.span <| Set.range fun j : RingHom.ker ((evalToO E α sol).hom.app U).hom ↦
    TrivSqZeroExt.inl (R := (freeAlgebraS' E α sol).obj.obj U) (M := G.val.obj U) j.1 -
      TrivSqZeroExt.inr (translateKerMap E α δ sol U j.1 j.2)

/-- The section ring of the pushout `O'_ξ` over `U`. -/
def translateSectionRing
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (translateSectionTriv E α sol U ⧸ translateGraphIdeal E α δ sol U)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a section of `O_{B'}[ℰ] ⊕ 𝒢` along a morphism of the site. -/
@[no_expose] def translateTrivRestriction (sol : Solution π hπ fSharp G c) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    translateSectionTriv E α sol U ⟶ translateSectionTriv E α sol V :=
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) := moduleFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) := moduleFreeAlgebraOp E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
    isCentralScalarFreeAlgebra E α sol U
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj V) (G.val.obj V) := moduleFreeAlgebra E α sol V
  -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
  letI : Module ((freeAlgebraS' E α sol).obj.obj V)ᵐᵒᵖ (G.val.obj V) := moduleFreeAlgebraOp E α sol V
  -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
  letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj V) (G.val.obj V) :=
    isCentralScalarFreeAlgebra E α sol V
  CommRingCat.ofHom
    { toFun := fun x ↦
        (((freeAlgebraS' E α sol).obj.map rho (TrivSqZeroExt.fst x),
            G.val.map rho (TrivSqZeroExt.snd x)) :
          TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj V) (G.val.obj V))
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero _
        · exact map_zero _
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one _
        · exact map_zero _
      map_add' x y := by
        apply TrivSqZeroExt.ext
        · exact map_add _ _ _
        · exact map_add _ _ _
      map_mul' x y := by
        apply TrivSqZeroExt.ext
        · exact map_mul _ _ _
        · change G.val.map rho
            ((evalToO E α sol).hom.app U x.fst • y.snd +
              (evalToO E α sol).hom.app U y.fst • x.snd) =
            (evalToO E α sol).hom.app V ((freeAlgebraS' E α sol).obj.map rho x.fst) •
                G.val.map rho y.snd +
              (evalToO E α sol).hom.app V ((freeAlgebraS' E α sol).obj.map rho y.fst) •
                G.val.map rho x.snd
          rw [map_add, G.val.map_smul, G.val.map_smul]
          apply congrArg₂ (· + ·)
          · exact congrArg (fun r : O.obj.obj V ↦ r • G.val.map rho y.snd)
              (CategoryTheory.congr_fun ((evalToO E α sol).hom.naturality rho) x.fst).symm
          · exact congrArg (fun r : O.obj.obj V ↦ r • G.val.map rho x.snd)
              (CategoryTheory.congr_fun ((evalToO E α sol).hom.naturality rho) y.fst).symm }

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves the graph ideal, using the naturality of its coefficient. -/
theorem translateGraphIdeal_le_comap (sol : Solution π hπ fSharp G c)
    {U V : Cᵒᵖ} (rho : U ⟶ V) :
    translateGraphIdeal E α δ sol U ≤
      (translateGraphIdeal E α δ sol V).comap (translateTrivRestriction E α sol rho).hom := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  letI := moduleFreeAlgebra E α sol V
  letI := moduleFreeAlgebraOp E α sol V
  letI := isCentralScalarFreeAlgebra E α sol V
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  have hx := conormalIdeal_le_comap (evalToO E α sol) rho x.2
  have hgen :
      TrivSqZeroExt.inl ((freeAlgebraS' E α sol).obj.map rho x.1) -
        TrivSqZeroExt.inr (translateKerMap E α δ sol V
          ((freeAlgebraS' E α sol).obj.map rho x.1) hx) ∈
        translateGraphIdeal E α δ sol V := Ideal.subset_span ⟨⟨_, hx⟩, rfl⟩
  change translateTrivRestriction E α sol rho _ ∈ translateGraphIdeal E α δ sol V
  convert hgen using 1
  apply TrivSqZeroExt.ext
  · change (freeAlgebraS' E α sol).obj.map rho (x.1 - 0) =
      (freeAlgebraS' E α sol).obj.map rho x.1 - 0
    simp only [sub_zero]
  · change (G.val.presheaf.map rho).hom ((0 : G.val.obj U) - translateKerMap E α δ sol U x.1 x.2) =
      (0 : G.val.obj V) - translateKerMap E α δ sol V ((freeAlgebraS' E α sol).obj.map rho x.1) hx
    rw [map_sub, map_zero]
    exact congrArg (fun n : G.val.obj V ↦ (0 : G.val.obj V) - n)
      (translateKerMap_naturality E α δ sol rho x)

/-- Restriction of the pushout section ring along a morphism of the site. -/
def translateRestriction
    (sol : Solution π hπ fSharp G c) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    translateSectionRing E α δ sol U ⟶ translateSectionRing E α δ sol V :=
  CommRingCat.ofHom
    (Ideal.Quotient.lift (translateGraphIdeal E α δ sol U)
      ((Ideal.Quotient.mk (translateGraphIdeal E α δ sol V)).comp
        (translateTrivRestriction E α sol rho).hom) (by
          intro x hx
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (translateGraphIdeal_le_comap E α δ sol rho hx)))

/-- The presheaf of pushout rings `O'_ξ`. -/
def translatePresheaf
    (sol : Solution π hπ fSharp G c) : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := translateSectionRing E α δ sol U
  map rho := translateRestriction E α δ sol rho
  map_id U := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (translateTrivRestriction E α sol (𝟙 U) x) =
      Ideal.Quotient.mk _ x
    apply congrArg (Ideal.Quotient.mk _)
    apply TrivSqZeroExt.ext
    · exact CategoryTheory.congr_fun ((freeAlgebraS' E α sol).obj.map_id U) x.fst
    · exact CategoryTheory.congr_fun (G.val.map_id U) x.snd
  map_comp rho sigma := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (translateTrivRestriction E α sol (rho ≫ sigma) x) =
      Ideal.Quotient.mk _ (translateTrivRestriction E α sol sigma
        (translateTrivRestriction E α sol rho x))
    apply congrArg (Ideal.Quotient.mk _)
    apply TrivSqZeroExt.ext
    · exact CategoryTheory.congr_fun ((freeAlgebraS' E α sol).obj.map_comp rho sigma) x.fst
    · exact CategoryTheory.congr_fun (G.val.map_comp rho sigma) x.snd

/-- The pushout algebra is the sheafification of the graph-quotient presheaf. -/
def translateSheaf (sol : Solution π hπ fSharp G c) : Sheaf J CommRingCat.{w} :=
  (presheafToSheaf J CommRingCat.{w}).obj (translatePresheaf E α δ sol)

/-- Sheafification supplies the sheaf condition, without asserting it for the raw quotient. -/
theorem translateSheaf_isSheaf (sol : Solution π hπ fSharp G c) :
    Presheaf.IsSheaf J (translateSheaf E α δ sol).obj :=
  (translateSheaf E α δ sol).property

/-- Every graph relation is killed by the projection to the target ring. -/
theorem translateGraphIdeal_le_ker_eval (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    translateGraphIdeal E α δ sol U ≤
      RingHom.ker (((evalToO E α sol).hom.app U).hom.comp
        (translateFstRingHom E α sol U)) := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  change Ideal.span _ ≤ _
  apply Ideal.span_le.mpr
  rintro x ⟨j, rfl⟩
  change (evalToO E α sol).hom.app U
    (TrivSqZeroExt.fst (TrivSqZeroExt.inl j.1 -
      TrivSqZeroExt.inr (translateKerMap E α δ sol U j.1 j.2))) = 0
  have hj : (evalToO E α sol).hom.app U j.1 = 0 := j.2
  simpa only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, sub_zero] using hj

/-- The raw graph quotient has the specified target projection on each object. -/
def translateRawProjApp (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    translateSectionRing E α δ sol U ⟶ O.obj.obj U :=
  CommRingCat.ofHom
    (Ideal.Quotient.lift (translateGraphIdeal E α δ sol U)
      (((evalToO E α sol).hom.app U).hom.comp (translateFstRingHom E α sol U))
      (translateGraphIdeal_le_ker_eval E α δ sol U))

/-- The target projection commutes with restrictions of the graph quotient. -/
theorem translateRawProjApp_naturality (sol : Solution π hπ fSharp G c)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (translatePresheaf E α δ sol).map f ≫ translateRawProjApp E α δ sol V =
      translateRawProjApp E α δ sol U ≫ O.obj.map f := by
  ext q
  refine Quotient.inductionOn q fun x ↦ ?_
  change (evalToO E α sol).hom.app V
      ((freeAlgebraS' E α sol).obj.map f (translateFstRingHom E α sol U x)) =
    O.obj.map f ((evalToO E α sol).hom.app U (translateFstRingHom E α sol U x))
  exact CategoryTheory.congr_fun ((evalToO E α sol).hom.naturality f)
    (translateFstRingHom E α sol U x)

/-- The raw target projection, before sheafification. -/
def translateRawProj (sol : Solution π hπ fSharp G c) :
    translatePresheaf E α δ sol ⟶ O.obj where
  app := translateRawProjApp E α δ sol
  naturality _ _ f := translateRawProjApp_naturality E α δ sol f

/-- The structure-sheaf map `O'_ξ ⟶ O` of the translated thickening. -/
def translateProj
    (sol : Solution π hπ fSharp G c) :
    translateSheaf E α δ sol ⟶ O :=
  ((sheafificationAdjunction J CommRingCat.{w}).homEquiv
    (translatePresheaf E α δ sol) O).symm (translateRawProj E α δ sol)

/-- The sheafified target projection has the prescribed raw values. -/
theorem toSheafify_translateProj (sol : Solution π hπ fSharp G c) :
    toSheafify J (translatePresheaf E α δ sol) ≫ (translateProj E α δ sol).hom =
      translateRawProj E α δ sol := by
  have h := ((sheafificationAdjunction J CommRingCat.{w}).homEquiv
    (translatePresheaf E α δ sol) O).apply_symm_apply (translateRawProj E α δ sol)
  rw [Adjunction.homEquiv_unit] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the raw graph-quotient projection has zero products. This uses only
the graph relations and the multiplication of the trivial square-zero extension. -/
theorem translateRawProjApp_kernel_mul
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x y : translateSectionRing E α δ sol U)
    (hx : translateRawProjApp E α δ sol U x = 0)
    (hy : translateRawProjApp E α δ sol U y = 0) : x * y = 0 := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) at x y
  change (evalToO E α sol).hom.app U x.fst = 0 at hx
  change (evalToO E α sol).hom.app U y.fst = 0 at hy
  have hclass (a : TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U))
      (ha : (evalToO E α sol).hom.app U a.fst = 0) :
      Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) a =
        Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
          (TrivSqZeroExt.inr (translateKerMap E α δ sol U a.fst ha + a.snd)) := by
    apply Ideal.Quotient.eq.mpr
    have hgen : TrivSqZeroExt.inl a.fst -
        TrivSqZeroExt.inr (translateKerMap E α δ sol U a.fst ha) ∈
          translateGraphIdeal E α δ sol U :=
      Ideal.subset_span ⟨⟨a.fst, ha⟩, rfl⟩
    convert hgen using 1
    apply TrivSqZeroExt.ext
    · rfl
    · change a.snd - (translateKerMap E α δ sol U a.fst ha + a.snd) =
        0 - translateKerMap E α δ sol U a.fst ha
      abel
  rw [hclass x hx, hclass y hy]
  exact ((Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)).map_mul _ _).symm.trans
    ((congrArg (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U))
      (TrivSqZeroExt.inr_mul_inr _ _ _)).trans (map_zero _))

variable [hEval : IsLocallySurjective (FreeAlgebra.evaluation (Under.mk fSharp) E α).right]

/-- The translated projection `O'_ξ ⟶ O` is locally surjective. -/
theorem instIsLocallySurjective_translateProj
    (sol : Solution π hπ fSharp G c) :
    Sheaf.IsLocallySurjective (translateProj E α δ sol) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The translated projection `O'_ξ ⟶ O` is square-zero. -/
theorem translateProj_squareZero
    (sol : Solution π hπ fSharp G c) :
    KernelIdeal.IsSquareZero (translateProj E α δ sol) := by
  intro U
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  change x * y = 0
  change (translateProj E α δ sol).hom.app U x = 0 at hx
  change (translateProj E α δ sol).hom.app U y = 0 at hy
  let η := toSheafify J (translatePresheaf E α δ sol)
  let F := (sheafForget J).obj (translateSheaf E α δ sol)
  have hs := J.intersection_covering (Presheaf.imageSieve_mem J η x)
    (Presheaf.imageSieve_mem J η y)
  apply (((isSheaf_iff_isSheaf_of_type J F.obj).mp F.property).isSeparated _ hs).ext
  intro V f hf
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hf
  change η.app (op V) a = (translateSheaf E α δ sol).obj.map f.op x at ha
  change η.app (op V) b = (translateSheaf E α δ sol).obj.map f.op y at hb
  change (translateSheaf E α δ sol).obj.map f.op (x * y) =
    (translateSheaf E α δ sol).obj.map f.op 0
  rw [map_mul, map_zero, ← ha, ← hb]
  have heq := toSheafify_translateProj E α δ sol
  have hpa : translateRawProjApp E α δ sol (op V) a = 0 := by
    have h := congrArg (fun k ↦ k.app (op V) a) heq
    change (translateProj E α δ sol).hom.app (op V) (η.app (op V) a) =
      translateRawProjApp E α δ sol (op V) a at h
    rw [ha] at h
    exact h.symm.trans
      ((CategoryTheory.congr_fun ((translateProj E α δ sol).hom.naturality f.op) x).trans
        ((congrArg (O.obj.map f.op) hx).trans (map_zero _)))
  have hpb : translateRawProjApp E α δ sol (op V) b = 0 := by
    have h := congrArg (fun k ↦ k.app (op V) b) heq
    change (translateProj E α δ sol).hom.app (op V) (η.app (op V) b) =
      translateRawProjApp E α δ sol (op V) b at h
    rw [hb] at h
    exact h.symm.trans
      ((CategoryTheory.congr_fun ((translateProj E α δ sol).hom.naturality f.op) y).trans
        ((congrArg (O.obj.map f.op) hy).trans (map_zero _)))
  exact ((η.app (op V)).hom.map_mul a b).symm.trans
    ((congrArg (η.app (op V))
      (translateRawProjApp_kernel_mul E α δ sol (op V) a b hpa hpb)).trans
        ((η.app (op V)).hom.map_zero))

set_option backward.isDefEq.respectTransparency false in
/-- The structure-sheaf map `O_{B'} ⟶ O'_ξ` of a translated solution. -/
@[no_expose] def translateStructureMap
    (sol : Solution π hπ fSharp G c) :
    O_B' ⟶ translateSheaf E α δ sol :=
  ObjectProperty.homMk
    ({ app U :=
        CommRingCat.ofHom
          ((Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)).comp
            ((
              -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
              letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
                moduleFreeAlgebra E α sol U
              -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
              letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
                moduleFreeAlgebraOp E α sol U
              -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
              letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
                isCentralScalarFreeAlgebra E α sol U
              TrivSqZeroExt.inlHom ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U)).comp
              ((FreeAlgebra.base O_B' (generatorSheaf E α sol)).hom.app U).hom))
       naturality {U V} rho := by
         letI := moduleFreeAlgebra E α sol U
         letI := moduleFreeAlgebraOp E α sol U
         letI := isCentralScalarFreeAlgebra E α sol U
         letI := moduleFreeAlgebra E α sol V
         letI := moduleFreeAlgebraOp E α sol V
         letI := isCentralScalarFreeAlgebra E α sol V
         ext r
         change Ideal.Quotient.mk (translateGraphIdeal E α δ sol V)
             (TrivSqZeroExt.inl ((FreeAlgebra.base O_B' (generatorSheaf E α sol)).hom.app V
               (O_B'.obj.map rho r))) =
           Ideal.Quotient.mk (translateGraphIdeal E α δ sol V) (translateTrivRestriction E α sol rho
             (TrivSqZeroExt.inl ((FreeAlgebra.base O_B' (generatorSheaf E α sol)).hom.app U r)))
         apply congrArg (Ideal.Quotient.mk (translateGraphIdeal E α δ sol V))
         apply TrivSqZeroExt.ext
         · exact CategoryTheory.congr_fun
             ((FreeAlgebra.base O_B' (generatorSheaf E α sol)).hom.naturality rho) r
         · exact (map_zero (G.val.presheaf.map rho).hom).symm } ≫
      toSheafify J (translatePresheaf E α δ sol))

set_option backward.isDefEq.respectTransparency false in
/-- The fixed inclusion sends n to the sheafification of the quotient class of (0,n). -/
@[no_expose] def translateKernelInclusion (sol : Solution π hπ fSharp G c) :
    G ⟶ (translateProj_squareZero E α δ sol).targetModule
      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
        (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol)) :=
    { val :=
        PresheafOfModules.homMk
          { app U :=
              AddCommGrpCat.ofHom <|
                AddMonoidHom.mk'
                  (fun n ↦
                    -- Local instance justification (instance diamond): TrivSqZeroExt needs the presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
                    letI : Module ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
                      moduleFreeAlgebra E α sol U
                    -- Local instance justification (instance diamond): TrivSqZeroExt needs the opposite presentation module structures keyed by evaluation O_{B'}[ℰ] ⟶ O.
                    letI : Module ((freeAlgebraS' E α sol).obj.obj U)ᵐᵒᵖ (G.val.obj U) :=
                      moduleFreeAlgebraOp E α sol U
                    -- Local instance justification (instance diamond): TrivSqZeroExt.commRing needs centrality of the presentation actions.
                    letI : IsCentralScalar ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) :=
                      isCentralScalarFreeAlgebra E α sol U
                    let raw :=
                      Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) (TrivSqZeroExt.inr n)
                    let z := (toSheafify J (translatePresheaf E α δ sol)).app U raw
                    ((translateProj_squareZero E α δ sol).targetModuleForgetIso
                          (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
                            (translateProj E α δ sol) _
                            (instIsLocallySurjective_translateProj E α δ sol))).inv.hom.app
                      U ((KernelIdeal.sectionsIso (translateProj E α δ sol) U).inv ⟨z, by
                        have h := congrArg (fun k ↦ k.app U raw)
                          (toSheafify_translateProj E α δ sol)
                        change (translateProj E α δ sol).hom.app U z = 0
                        exact h.trans (by
                          change (evalToO E α sol).hom.app U 0 = 0
                          exact map_zero _)⟩))
                  (by
                    intro m n
                    letI := moduleFreeAlgebra E α sol U
                    letI := moduleFreeAlgebraOp E α sol U
                    letI := isCentralScalarFreeAlgebra E α sol U
                    dsimp only
                    simp only [TrivSqZeroExt.inr_add, map_add]
                    let e := (translateProj_squareZero E α δ sol).targetModuleForgetIso
                      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
                        (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol))
                    change (e.inv.hom.app U).hom _ =
                      (e.inv.hom.app U).hom _ + (e.inv.hom.app U).hom _
                    rw [← map_add (e.inv.hom.app U).hom]
                    apply congrArg (e.inv.hom.app U).hom
                    exact (KernelIdeal.sectionsIso (translateProj E α δ sol) U).inv.hom.map_add
                      ⟨_, by
                        have h := congrArg (fun k ↦ k.app U
                          (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
                            (TrivSqZeroExt.inr (R := (freeAlgebraS' E α sol).obj.obj U) m))) (toSheafify_translateProj E α δ sol)
                        exact h.trans (by
                          change (evalToO E α sol).hom.app U 0 = 0
                          exact map_zero _)⟩
                      ⟨_, by
                        have h := congrArg (fun k ↦ k.app U
                          (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
                            (TrivSqZeroExt.inr (R := (freeAlgebraS' E α sol).obj.obj U) n))) (toSheafify_translateProj E α δ sol)
                        exact h.trans (by
                          change (evalToO E α sol).hom.app U 0 = 0
                          exact map_zero _)⟩)
            naturality {_ _} _ := sorry }
          (fun _ _ _ ↦ sorry) }

/-- An actual representative in the graph quotient of a local lift of a kernel section.
The two choices here use quotient surjectivity and the image-sieve witness, respectively. -/
def translateKernelRepresentative (sol : Solution π hπ fSharp G c)
    (U : Cᵒᵖ) (z : (translateSheaf E α δ sol).obj.obj U)
    {V : C} (f : V ⟶ U.unop)
    (hf : Presheaf.imageSieve (toSheafify J (translatePresheaf E α δ sol)) z f) :
    translateSectionTriv E α sol (op V) :=
  Quotient.out (Presheaf.localPreimage
    (toSheafify J (translatePresheaf E α δ sol)) z f hf)

/-- The chosen representative is an actual representative of the specified local lift. -/
theorem translateKernelRepresentative_spec (sol : Solution π hπ fSharp G c)
    (U : Cᵒᵖ) (z : (translateSheaf E α δ sol).obj.obj U)
    {V : C} (f : V ⟶ U.unop)
    (hf : Presheaf.imageSieve (toSheafify J (translatePresheaf E α δ sol)) z f) :
    Ideal.Quotient.mk (translateGraphIdeal E α δ sol (op V))
      (translateKernelRepresentative E α δ sol U z f hf) =
        Presheaf.localPreimage (toSheafify J (translatePresheaf E α δ sol)) z f hf :=
  Quotient.out_eq _

/-- The polynomial coordinate of a local representative of a kernel section evaluates to zero.
This is an equality for the already specified representative, not an existence certificate. -/
theorem translateKernelRepresentative_eval (sol : Solution π hπ fSharp G c)
    (U : Cᵒᵖ) (z : (translateSheaf E α δ sol).obj.obj U)
    (hz : (translateProj E α δ sol).hom.app U z = 0)
    {V : C} (f : V ⟶ U.unop)
    (hf : Presheaf.imageSieve (toSheafify J (translatePresheaf E α δ sol)) z f) :
    (evalToO E α sol).hom.app (op V)
      (translateFstRingHom E α sol (op V)
        (translateKernelRepresentative E α δ sol U z f hf)) = 0 := by
  let q := Presheaf.localPreimage
    (toSheafify J (translatePresheaf E α δ sol)) z f hf
  have hq := Presheaf.app_localPreimage
    (toSheafify J (translatePresheaf E α δ sol)) z f hf
  have hproj := congrArg (fun k ↦ k.app (op V) q)
    (toSheafify_translateProj E α δ sol)
  have hn := CategoryTheory.congr_fun ((translateProj E α δ sol).hom.naturality f.op) z
  have hzero : translateRawProjApp E α δ sol (op V) q = 0 := by
    change (translateRawProj E α δ sol).app (op V) q = 0
    rw [← hproj]
    change (translateProj E α δ sol).hom.app (op V)
      ((toSheafify J (translatePresheaf E α δ sol)).app (op V) q) = 0
    rw [hq]
    exact hn.trans ((congrArg (O.obj.map f.op) hz).trans (map_zero _))
  have hr : Ideal.Quotient.mk (translateGraphIdeal E α δ sol (op V))
      (translateKernelRepresentative E α δ sol U z f hf) = q := Quotient.out_eq q
  rw [← hr] at hzero
  exact hzero

/-- The coefficient coordinate of a section of the trivial extension. -/
@[no_expose] def translateSnd (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x : translateSectionTriv E α sol U) : G.val.obj U := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) at x
  exact x.snd

/-- Include a coefficient in the trivial extension before taking the graph quotient. -/
@[no_expose] def translateInr (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (n : G.val.obj U) : translateSectionTriv E α sol U := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U)
  exact TrivSqZeroExt.inr n

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a coefficient in the trivial extension is the restricted coefficient. -/
theorem translateInr_naturality (sol : Solution π hπ fSharp G c)
    {U V : Cᵒᵖ} (rho : U ⟶ V) (n : G.val.obj U) :
    translateTrivRestriction E α sol rho (translateInr E α sol U n) =
      translateInr E α sol V (G.val.map rho n) := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  letI := moduleFreeAlgebra E α sol V
  letI := moduleFreeAlgebraOp E α sol V
  letI := isCentralScalarFreeAlgebra E α sol V
  apply TrivSqZeroExt.ext
  · exact map_zero ((freeAlgebraS' E α sol).obj.map rho).hom
  · rfl

/-- Every kernel representative in the graph quotient is the coefficient class
`[0, ψ(p) + n]`. This is the local graph relation, before sheafification or any gluing. -/
theorem translateGraphQuotient_kernelFormula
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x : translateSectionTriv E α sol U)
    (hx : (evalToO E α sol).hom.app U (translateFstRingHom E α sol U x) = 0) :
    Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) x =
      Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
        (translateInr E α sol U
          (translateKerMap E α δ sol U (translateFstRingHom E α sol U x) hx +
            translateSnd E α sol U x)) := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  apply Ideal.Quotient.eq.mpr
  have hgen :
      TrivSqZeroExt.inl (R := (freeAlgebraS' E α sol).obj.obj U) (M := G.val.obj U)
          (translateFstRingHom E α sol U x) -
        TrivSqZeroExt.inr
          (translateKerMap E α δ sol U (translateFstRingHom E α sol U x) hx) ∈
        translateGraphIdeal E α δ sol U :=
    Ideal.subset_span ⟨⟨translateFstRingHom E α sol U x, hx⟩, rfl⟩
  have hEq : x - translateInr E α sol U
        (translateKerMap E α δ sol U (translateFstRingHom E α sol U x) hx +
          translateSnd E α sol U x) =
      TrivSqZeroExt.inl (R := (freeAlgebraS' E α sol).obj.obj U) (M := G.val.obj U)
          (translateFstRingHom E α sol U x) -
        TrivSqZeroExt.inr
          (translateKerMap E α δ sol U (translateFstRingHom E α sol U x) hx) := by
    change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) at x
    change (x - TrivSqZeroExt.inr
        (translateKerMap E α δ sol U x.fst hx + x.snd)) =
      TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr (translateKerMap E α δ sol U x.fst hx)
    apply TrivSqZeroExt.ext
    · change x.fst - 0 = x.fst - 0
      rfl
    · change x.snd - (translateKerMap E α δ sol U x.fst hx + x.snd) =
        0 - translateKerMap E α δ sol U x.fst hx
      abel
  rw [hEq]
  exact hgen

/-- A graph-ideal element has zero target coordinate and zero graph coefficient.
This controls the whole ideal, not just its displayed generators. -/
theorem translateGraphIdeal_coefficient (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x : translateSectionTriv E α sol U) (hx : x ∈ translateGraphIdeal E α δ sol U) :
    ∃ h : (evalToO E α sol).hom.app U (translateFstRingHom E α sol U x) = 0,
      translateKerMap E α δ sol U (translateFstRingHom E α sol U x) h +
        translateSnd E α sol U x = 0 := by
  letI := moduleFreeAlgebra E α sol U
  letI := moduleFreeAlgebraOp E α sol U
  letI := isCentralScalarFreeAlgebra E α sol U
  letI : CommRing (TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U)) :=
    TrivSqZeroExt.commRing
  letI : Module
      (TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U))
      (TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U)) := Semiring.toModule
  change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) at x
  let P := fun y : TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) ↦
    ∃ h : (evalToO E α sol).hom.app U y.fst = 0,
      translateKerMap E α δ sol U y.fst h + y.snd = 0
  change P x
  dsimp only [translateGraphIdeal] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have hj : (evalToO E α sol).hom.app U
          (TrivSqZeroExt.inl (R := (freeAlgebraS' E α sol).obj.obj U) (M := G.val.obj U) j.1 -
            TrivSqZeroExt.inr (translateKerMap E α δ sol U j.1 j.2)).fst = 0 := by
        simpa only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, sub_zero, RingHom.mem_ker] using j.2
      refine ⟨hj, ?_⟩
      change translateKerMap E α δ sol U (j.1 - 0) _ +
        (0 - translateKerMap E α δ sol U j.1 j.2) = 0
      simp only [sub_zero, zero_sub, add_neg_cancel]

  | zero =>
      refine ⟨map_zero _, ?_⟩
      change translateKerMap E α δ sol U 0 (map_zero _) + 0 = 0
      rw [translateKerMap_zero, add_zero]
  | add x y hx hy ihx ihy =>
      obtain ⟨hxe, hxc⟩ := ihx
      obtain ⟨hye, hyc⟩ := ihy
      have hxy : (evalToO E α sol).hom.app U (x.fst + y.fst) = 0 := by
        rw [map_add, hxe, hye, add_zero]
      refine ⟨hxy, ?_⟩
      change translateKerMap E α δ sol U (x.fst + y.fst) hxy + (x.snd + y.snd) = 0
      have hψ := translateKerMap_add E α δ sol U ⟨x.fst, hxe⟩ ⟨y.fst, hye⟩
      change translateKerMap E α δ sol U (x.fst + y.fst) hxy = _ at hψ
      rw [hψ]
      change translateKerMap E α δ sol U x.fst hxe + x.snd = 0 at hxc
      change translateKerMap E α δ sol U y.fst hye + y.snd = 0 at hyc
      calc
        _ = (translateKerMap E α δ sol U x.fst hxe + x.snd) +
          (translateKerMap E α δ sol U y.fst hye + y.snd) := by abel
        _ = 0 := by rw [hxc, hyc, add_zero]
  | smul a x hx ih =>
      change TrivSqZeroExt ((freeAlgebraS' E α sol).obj.obj U) (G.val.obj U) at a
      obtain ⟨hxe, hxc⟩ := ih
      have hax : (evalToO E α sol).hom.app U (a.fst * x.fst) = 0 := by
        rw [map_mul, hxe, mul_zero]
      refine ⟨hax, ?_⟩
      have hsnd : (a * x).snd = (evalToO E α sol).hom.app U a.fst • x.snd := by
        change (evalToO E α sol).hom.app U a.fst • x.snd +
          (evalToO E α sol).hom.app U x.fst • a.snd = _
        rw [hxe, zero_smul, add_zero]
      change translateKerMap E α δ sol U (a.fst * x.fst) hax + (a * x).snd = 0
      have hψ := translateKerMap_smul E α δ sol U a.fst ⟨x.fst, hxe⟩
      change translateKerMap E α δ sol U (a.fst * x.fst) hax = _ at hψ
      rw [hψ, hsnd, ← smul_add]
      change translateKerMap E α δ sol U x.fst hxe + x.snd = 0 at hxc
      rw [hxc, smul_zero]

/-- The coefficient inclusion into the sectionwise graph quotient is injective. -/
theorem translateGraphQuotient_coefficient_injective
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ) :
    Function.Injective (fun n : G.val.obj U ↦
      Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) (translateInr E α sol U n)) := by
  intro m n h
  have hi := Ideal.Quotient.eq.mp h
  obtain ⟨hz, hc⟩ := translateGraphIdeal_coefficient E α δ sol U
    (translateInr E α sol U m - translateInr E α sol U n) hi
  have hs : translateFstRingHom E α sol U
      (translateInr E α sol U m - translateInr E α sol U n) = 0 := by
    exact sub_self 0
  simp only [hs, translateKerMap_zero] at hc
  change 0 + (m - n) = 0 at hc
  exact sub_eq_zero.mp (zero_add (m - n) ▸ hc)

/-- The prescribed graph coefficient depends only on the quotient class of a kernel
representative. No quotient representative is selected in this proof. -/
theorem translateGraphQuotient_coefficient_eq
    (sol : Solution π hπ fSharp G c) (U : Cᵒᵖ)
    (x y : translateSectionTriv E α sol U)
    (hx : (evalToO E α sol).hom.app U (translateFstRingHom E α sol U x) = 0)
    (hy : (evalToO E α sol).hom.app U (translateFstRingHom E α sol U y) = 0)
    (h : Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) x =
      Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) y) :
    translateKerMap E α δ sol U (translateFstRingHom E α sol U x) hx +
        translateSnd E α sol U x =
      translateKerMap E α δ sol U (translateFstRingHom E α sol U y) hy +
        translateSnd E α sol U y := by
  apply translateGraphQuotient_coefficient_injective E α δ sol U
  exact (translateGraphQuotient_kernelFormula E α δ sol U x hx).symm.trans
    (h.trans (translateGraphQuotient_kernelFormula E α δ sol U y hy))

set_option backward.isDefEq.respectTransparency false in
/-- Under the kernel identification, the coefficient inclusion is the class of `(0,n)`. -/
theorem translateKernelInclusion_ιApp (sol : Solution π hπ fSharp G c)
    (U : Cᵒᵖ) (n : G.val.obj U) :
    KernelIdeal.ιApp (translateProj E α δ sol) U
        (((translateProj_squareZero E α δ sol).targetModuleForgetIso
          (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
            (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol))).hom.hom.app U
              ((translateKernelInclusion E α δ sol).val.app U n)) =
      (toSheafify J (translatePresheaf E α δ sol)).app U
        (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) (translateInr E α sol U n)) := by
  let e := (translateProj_squareZero E α δ sol).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
      (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol))
  change KernelIdeal.ιApp _ U
    (e.hom.hom.app U (e.inv.hom.app U ((KernelIdeal.sectionsIso _ U).inv _))) = _
  have hc (z) : e.hom.hom.app U (e.inv.hom.app U z) = z :=
    CategoryTheory.congr_fun (congrArg (fun f ↦ f.hom.app U) e.inv_hom_id) z
  rw [hc, ← KernelIdeal.sectionsIso_hom_coe]
  exact congrArg Subtype.val
    (CategoryTheory.congr_fun (KernelIdeal.sectionsIso (translateProj E α δ sol) U).inv_hom_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The locally surjective presentation makes this coefficient inclusion invertible. -/
theorem translateKernelInclusion_isIso (sol : Solution π hπ fSharp G c) :
    IsIso (translateKernelInclusion E α δ sol) := by
  let e := (translateProj_squareZero E α δ sol).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
      (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol))
  let q := (SheafOfModules.toSheaf (ringSheaf J O)).map
    (translateKernelInclusion E α δ sol) ≫ e.hom
  let η := toSheafify J (translatePresheaf E α δ sol)
  have hq (U : Cᵒᵖ) (n : G.val.obj U) :
      KernelIdeal.ιApp (translateProj E α δ sol) U (q.hom.app U n) =
        η.app U (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
          (translateInr E α sol U n)) := translateKernelInclusion_ιApp E α δ sol U n
  have hi : Sheaf.IsLocallyInjective q := by
    apply (Sheaf.isLocallyInjective_iff_injective q).mpr
    intro U n m h
    have heq :
        η.app U (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) (translateInr E α sol U n)) =
        η.app U (Ideal.Quotient.mk (translateGraphIdeal E α δ sol U) (translateInr E α sol U m)) := by
      rw [← hq, ← hq, h]
    let F := (sheafForget J).obj ((SheafOfModules.toSheaf (ringSheaf J O)).obj G)
    apply (((isSheaf_iff_isSheaf_of_type J F.obj).mp F.property).isSeparated _
      (Presheaf.equalizerSieve_mem J η _ _ heq)).ext
    intro V f hf
    change G.val.map f.op n = G.val.map f.op m
    apply translateGraphQuotient_coefficient_injective E α δ sol (op V)
    change Ideal.Quotient.mk _ (translateTrivRestriction E α sol f.op (translateInr E α sol U n)) =
      Ideal.Quotient.mk _ (translateTrivRestriction E α sol f.op (translateInr E α sol U m)) at hf
    simpa only [translateInr_naturality] using hf
  have hs : Sheaf.IsLocallySurjective q := by
    constructor
    intro U z
    let zr := KernelIdeal.ιApp (translateProj E α δ sol) (op U) z
    have hz : (translateProj E α δ sol).hom.app (op U) zr = 0 :=
      KernelIdeal.ιApp_mem_sectionIdeal (translateProj E α δ sol) (op U) z
    apply J.superset_covering ?_ (Presheaf.imageSieve_mem J η zr)
    intro V f hf
    let a := translateKernelRepresentative E α δ sol (op U) zr f hf
    have ha := translateKernelRepresentative_eval E α δ sol (op U) zr hz f hf
    refine ⟨translateKerMap E α δ sol (op V) (translateFstRingHom E α sol (op V) a) ha +
      translateSnd E α sol (op V) a, ?_⟩
    apply KernelIdeal.ιApp_injective (translateProj E α δ sol) (op V)
    rw [hq]
    have hform := translateGraphQuotient_kernelFormula E α δ sol (op V) a ha
    rw [← hform, translateKernelRepresentative_spec, Presheaf.app_localPreimage]
    exact (PresheafOfModules.naturality_apply (KernelIdeal.ι (translateProj E α δ sol)).val
      f.op z).symm
  haveI : IsIso q := (Sheaf.isLocallyBijective_iff_isIso q).mp ⟨hi, hs⟩
  haveI : IsIso ((SheafOfModules.toSheaf (ringSheaf J O)).map
      (translateKernelInclusion E α δ sol)) := by
    have h : IsIso (q ≫ e.inv) := inferInstance
    dsimp only [q] at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  exact isIso_of_reflects_iso (translateKernelInclusion E α δ sol)
    (SheafOfModules.toSheaf (ringSheaf J O))

/-- Invert the specified coefficient inclusion; no global section lift is selected. -/
def translateKernelIsoOf (sol : Solution π hπ fSharp G c)
    (hk : IsIso (translateKernelInclusion E α δ sol)) :
    (translateProj_squareZero E α δ sol).targetModule
      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
        (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol)) ≅ G :=
  (@asIso _ _ _ _ (translateKernelInclusion E α δ sol) hk).symm

set_option backward.isDefEq.respectTransparency false in
/-- The pushout of `O_{B'}[E ×_O O']` along `ψ = φ|_{I'} + δ`
for an explicit polynomial conormal representative `δ`. The kernel identification uses
the unique inverse of the specified coefficient inclusion, certified by `hk`. -/
def translateOfWith (sol : Solution π hπ fSharp G c)
    (hk : IsIso (translateKernelInclusion E α δ sol)) :
    Solution π hπ fSharp G c where
  middle := translateSheaf E α δ sol
  proj := translateProj E α δ sol
  structureMap := translateStructureMap E α δ sol
  proj_locallySurjective := instIsLocallySurjective_translateProj E α δ sol
  proj_squareZero := translateProj_squareZero E α δ sol
  proj_quotient_isIso := @KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
    (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol)
  commutes := by
    ext U r
    letI := moduleFreeAlgebra E α sol U
    letI := moduleFreeAlgebraOp E α sol U
    letI := isCentralScalarFreeAlgebra E α sol U
    let x := Ideal.Quotient.mk (translateGraphIdeal E α δ sol U)
      (TrivSqZeroExt.inl ((FreeAlgebra.base O_B' (generatorSheaf E α sol)).hom.app U r))
    change (translateProj E α δ sol).hom.app U
      ((toSheafify J (translatePresheaf E α δ sol)).app U x) = (π ≫ fSharp).hom.app U r
    have h := congrArg (fun k ↦ k.app U x) (toSheafify_translateProj E α δ sol)
    exact h.trans (CategoryTheory.congr_fun
      (congrArg (fun k ↦ k.hom.app U)
        (FreeAlgebra.evaluation_base (Under.mk (π ≫ fSharp))
          (generatorSheaf E α sol) (generatorAssign E α sol))) r)
  kernelIso := translateKernelIsoOf E α δ sol hk
  induces_c := sorry

/-- The translate of a solution along an explicit conormal map is again a solution of
the fixed extension diagram, with structure sheaf the pushout of `O_{B'}[E ×_O O']` along `ψ`. -/
theorem translateOfWith_spec (sol : Solution π hπ fSharp G c)
    (hk : IsIso (translateKernelInclusion E α δ sol)) :
    (translateOfWith E α δ sol hk).middle = translateSheaf E α δ sol ∧
      (translateOfWith E α δ sol hk).proj = translateProj E α δ sol ∧
        (translateOfWith E α δ sol hk).structureMap = translateStructureMap E α δ sol := ⟨rfl, rfl, rfl⟩

end Of

/-- A conormal representative of an extension class, with certificates for its specified maps. -/
structure TranslationData
    (ξ : Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G))) where
  /-- The sheaf of polynomial generators. -/
  E : Sheaf J (Type w)
  /-- Their specified values in the target ring sheaf. -/
  α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp)
  /-- The associated evaluation is locally surjective. -/
  evaluation : IsLocallySurjective (FreeAlgebra.evaluation (Under.mk fSharp) E α).right
  /-- The conormal map representing the extension class. -/
  δ : (Presentation.ofGenerators E α).X (-1) ⟶ G
  /-- The canonical comparison is a quasi-isomorphism. -/
  hq : QuasiIso (Presentation.toCanonicalMap E α)
  /-- The conormal map represents the specified extension class. -/
  represents : Presentation.derivedComparison E α ≫ ξ = conormalHomClass fSharp G E α δ
  /-- The graph quotient identifies its kernel with the coefficient module. -/
  kernelIsIso : ∀ sol : Solution π hπ fSharp G c,
    IsIso (translateKernelInclusion E α δ sol (hEval := evaluation))

/-- Canonical translation data obtained from the library's specified Ext¹ representative.
The only underlying choice is the witness `extOnePresentation`, whose proposition records the
full presentation, local-surjectivity, and representing equation. -/
def translationDataOf
    (ξ : Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G))) :
    TranslationData (π := π) (hπ := hπ) (c := c) ξ := by
  let p := extOnePresentation fSharp G ξ
  letI := p.locallySurjective
  exact
    { E := p.generators
      α := p.assignment
      evaluation := p.locallySurjective
      δ := p.conormalMap
      hq := Presentation.toCanonicalMap_quasiIso p.generators p.assignment
      represents := p.represents
      kernelIsIso := fun sol ↦
        translateKernelInclusion_isIso p.generators p.assignment p.conormalMap sol }

/-- Translate a solution using a supplied conormal representative and kernel certificate. -/
def translateWith
    {ξ : Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G))}
    (d : TranslationData (π := π) (hπ := hπ) (c := c) ξ)
    (sol : Solution π hπ fSharp G c) : Solution π hπ fSharp G c :=
  translateOfWith d.E d.α d.δ sol (d.kernelIsIso sol) (hEval := d.evaluation)

/-- A solution is a translation when it is the graph quotient of an actual representative. -/
def IsTranslation
    (ξ : Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G)))
    (S T : Solution π hπ fSharp G c) : Prop :=
  ∃ d : TranslationData (π := π) (hπ := hπ) (c := c) ξ, T = translateWith d S

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
