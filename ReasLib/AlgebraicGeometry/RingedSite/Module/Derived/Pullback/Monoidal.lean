module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal derived pullback from good flat models

The canonical comparison on K-flat complexes with flat terms identifies total derived pullback
with ordinary pullback followed by localization. Its invertibility is kept separate from the
comparison data. The generic interfaces accept an `IsIso` certificate for localization lifting.
`canonicalMonoidal` fixes ordinary pullback and obtains both proved certificates internally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.modulePullbackDerived

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JX OX)
  (RingedSite.ofCommRingSheaf JY OY))
variable [(f.modulePushforward.{w}).IsRightAdjoint]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{w} f)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]

namespace GoodModels

/-- The source localization in the good-model comparison, reassociated through the direct
homotopy-category inclusion. -/
noncomputable def sourceIso :
    ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY ⋙
        modulePullbackDerived.{w} f ≅
      (HomotopyCategory.KFlat.termwiseFlat
          (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
        (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY) ⋙
          modulePullbackDerived.{w} f) :=
  Functor.isoWhiskerRight
      (ModuleDerived.KFlat.TermwiseFlat.localizationFunctorIso OY)
      (modulePullbackDerived.{w} f) ≪≫
    Functor.associator _ _ _

/-- The target localization in the good-model comparison, reassociated through restricted
homotopy pullback. -/
noncomputable def targetIso :
    modulePullbackHomotopy.goodModels f ⋙
        ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX ≅
      (HomotopyCategory.KFlat.termwiseFlat
          (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
        (modulePullbackHomotopy f ⋙
          moduleLocalization.{w} (RingedSite.ofCommRingSheaf JX OX)) :=
  Functor.isoWhiskerLeft (modulePullbackHomotopy.goodModels f)
      (ModuleDerived.KFlat.TermwiseFlat.localizationFunctorIso OX) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (modulePullbackHomotopy.goodModels.compιIso f)
      (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JX OX)) ≪≫
    Functor.associator _ _ _

/-- The canonical comparison from derived pullback of localized good models to ordinary
good-model pullback followed by localization. -/
@[stacks 07A4 "derived pullback good-model comparison"]
noncomputable def comparison :
    ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY ⋙
        modulePullbackDerived.{w} f ⟶
      modulePullbackHomotopy.goodModels f ⋙
        ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX :=
  (sourceIso f).hom ≫
    modulePullbackDerived.KFlat.representativeComparison f ≫
    (targetIso f).inv

/-- The good-model comparison is exactly the source localization isomorphism, followed by the
canonical representative comparison, followed by the target localization isomorphism. -/
@[simp]
theorem comparison_eq_source_representative_target :
    GoodModels.comparison f =
      (GoodModels.sourceIso f).hom ≫
        modulePullbackDerived.KFlat.representativeComparison f ≫
          (GoodModels.targetIso f).inv := rfl

/-- The comparison component on a specified good flat model is the target/source transport of
the canonical derived-pullback counit. -/
@[simp]
theorem comparison_app (P : HomotopyCategory.KFlat.TermwiseFlat
    (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))) :
    (GoodModels.comparison f).app P =
      (GoodModels.sourceIso f).hom.app P ≫
        (modulePullbackDerived.KFlat.representativeComparison f).app P ≫
          (GoodModels.targetIso f).inv.app P := by
  rfl

/-- The good-model comparison for derived module pullback is invertible: every good model
computes the total left derived value. This remains a theorem rather than a global instance. -/
@[stacks 07A4 "derived pullback good-model comparison is invertible"]
theorem comparison_isIso : IsIso (comparison f) := by
  let τ := (modulePullbackToDerived.{w} f).totalLeftDerivedCounit
    (moduleLocalization.{w} (RingedSite.ofCommRingSheaf JY OY))
    (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))
  let ι := (HomotopyCategory.KFlat.termwiseFlat
    (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι
  haveI : ∀ K, IsIso ((Functor.whiskerLeft ι τ).app K) := fun K => by
    change IsIso (τ.app K.obj)
    exact (modulePullbackDerived.KFlat.objIso f
      (modulePullbackToDerived.computesAt f K.property)).isIso_hom
  haveI : IsIso (Functor.whiskerLeft ι τ) := NatIso.isIso_of_isIso_app _
  haveI : IsIso (modulePullbackDerived.KFlat.representativeComparison f) := by
    change IsIso (Functor.whiskerLeft ι τ)
    infer_instance
  unfold comparison
  infer_instance

variable [IsIso (comparison f)]

/-- The good-model comparison as an isomorphism, conditional on caller-supplied invertibility. -/
@[stacks 07A4 "derived pullback good-model comparison isomorphism"]
noncomputable abbrev comparisonIso :
    ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY ⋙
        modulePullbackDerived.{w} f ≅
      modulePullbackHomotopy.goodModels f ⋙
        ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX :=
  asIso (comparison f)

/-- The canonical localization lifting of derived pullback through good flat models. -/
@[stacks 07A4 "derived pullback good-model lifting", implicit_reducible]
noncomputable instance lifting :
    Localization.Lifting
      (ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY)
      (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
        (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
      (modulePullbackHomotopy.goodModels f ⋙
        ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX)
      (modulePullbackDerived.{w} f) where
  iso := comparisonIso f

end GoodModels

variable [Functor.Monoidal f.modulePullback.{w}]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.TensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.TensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.IsLocalization (J := JX) OX]
variable [ModuleDerived.KFlat.IsLocalization (J := JY) OY]
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := JY) OY]
variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible f.modulePullback.{w}]
variable [IsIso (GoodModels.comparison f)]

-- Local instance justification (defeq pin): use the canonical restricted pullback
-- monoidal structure, which is deliberately exposed as a named definition.
attribute [local instance] modulePullbackHomotopy.goodModels.monoidal

/-- The strong monoidal core on derived module pullback obtained by descent from good flat
models. -/
@[stacks 07A4 "derived pullback monoidal core"]
noncomputable def coreMonoidal : (modulePullbackDerived.{w} f).CoreMonoidal :=
  Localization.Monoidal.functorCoreMonoidalOfComp
    (ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY)
    (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (modulePullbackDerived.{w} f)
    (modulePullbackHomotopy.goodModels f ⋙
      ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX)

/-- Derived module pullback is strong monoidal once the canonical good-model comparison and
localization boundaries are supplied. -/
@[stacks 07A4 "derived pullback monoidal functor", implicit_reducible]
noncomputable instance monoidal : (modulePullbackDerived.{w} f).Monoidal :=
  (coreMonoidal f).toMonoidal

/-- The canonical good-model comparison preserves the standard tensor and unit. This is the
localization compatibility of the specified comparison, rather than an additional hypothesis
on derived pullback. -/
theorem GoodModels.comparison_isMonoidal :
    letI := monoidal f
    NatTrans.IsMonoidal (GoodModels.comparison f) := by
  letI := monoidal f
  exact Localization.Monoidal.lifting_isMonoidal
    (ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OY)
    (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (modulePullbackDerived.{w} f)
    (modulePullbackHomotopy.goodModels f ⋙
      ModuleDerived.KFlat.TermwiseFlat.localizationFunctor OX)

/-- The unit isomorphism of the strong monoidal derived pullback functor. -/
noncomputable abbrev mapUnitIso :
    𝟙_ (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) ≅
      (modulePullbackDerived.{w} f).obj
        (𝟙_ (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY))) :=
  Functor.Monoidal.εIso (modulePullbackDerived.{w} f)

/-- The bifunctorial tensorator of the strong monoidal derived pullback functor. -/
@[stacks 07A4 "derived pullback tensorator"]
noncomputable abbrev mapTensorNatIso :
    Functor.prod (modulePullbackDerived.{w} f)
          (modulePullbackDerived.{w} f) ⋙
        MonoidalCategory.tensor
          (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) ≅
      MonoidalCategory.tensor
          (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY)) ⋙
        modulePullbackDerived.{w} f :=
  Functor.Monoidal.μNatIso (modulePullbackDerived.{w} f)

/-- The tensorator of the strong monoidal derived pullback functor. -/
noncomputable abbrev mapTensorIso
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY)) :
    (modulePullbackDerived.{w} f).obj K ⊗
        (modulePullbackDerived.{w} f).obj L ≅
      (modulePullbackDerived.{w} f).obj (K ⊗ L) :=
  (mapTensorNatIso f).app (K, L)

namespace TensorPreservation

/-- Lemma 21.18.4 (07A4): the bifunctorial isomorphism from derived pullback of a derived
tensor product to the derived tensor product of the pullbacks. -/
@[stacks 07A4 "derived pullback preserves tensor products"]
noncomputable abbrev natIso :
    MonoidalCategory.tensor
          (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY)) ⋙
        modulePullbackDerived.{w} f ≅
      Functor.prod (modulePullbackDerived.{w} f)
          (modulePullbackDerived.{w} f) ⋙
        MonoidalCategory.tensor
          (ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) :=
  (mapTensorNatIso f).symm

/-- The component of the derived pullback tensor comparison at two objects. -/
@[stacks 07A4 "pointwise derived pullback tensor comparison"]
noncomputable abbrev iso
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY)) :
    (modulePullbackDerived.{w} f).obj (K ⊗ L) ≅
      (modulePullbackDerived.{w} f).obj K ⊗
        (modulePullbackDerived.{w} f).obj L :=
  (natIso f).app (K, L)

/-- The canonical source-facing morphism underlying derived pullback's tensor comparison. -/
@[stacks 07A4 "tensor comparison morphism"]
noncomputable abbrev hom
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JY OY)) :
    (modulePullbackDerived.{w} f).obj (K ⊗ L) ⟶
      (modulePullbackDerived.{w} f).obj K ⊗
        (modulePullbackDerived.{w} f).obj L :=
  (iso f K L).hom

end TensorPreservation

end RingedSite.Hom.modulePullbackDerived


namespace RingedSite.Hom.modulePullbackDerived

section Canonical

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JX OX)
  (RingedSite.ofCommRingSheaf JY OY))
variable [(f.modulePushforward.{w}).IsRightAdjoint]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{w} f)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]

variable [(PresheafOfModules.pushforward.{w} f.structureSheafMap.hom).IsRightAdjoint]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.TensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.TensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.IsLocalization (J := JX) OX]
variable [ModuleDerived.KFlat.IsLocalization (J := JY) OY]
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := JY) OY]

-- Pin ordinary pullback before elaborating either comparison certificate.
attribute [local instance] RingedSite.Hom.commRingModulePullbackMonoidal

/-- The specified good-model descent structure. Its ordinary tensorator is the canonical
commutative pullback tensorator; both comparison certificates are obtained internally.
This is named data, so a supplied oplax structure cannot change this normalization. -/
@[implicit_reducible]
noncomputable def canonicalMonoidal : (modulePullbackDerived.{w} f).Monoidal := by
  letI := modulePullbackHomotopy.TensorComparison.isInvertible f
  letI := GoodModels.comparison_isIso f
  exact monoidal f

end Canonical

end RingedSite.Hom.modulePullbackDerived
