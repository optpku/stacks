module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition.Canonical
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Monoidal

@[expose] public section

/-!
# Monoidal compatibility of derived-pushforward composition

The source-facing composition theorem uses the standard K-flat derived tensor and canonical
pullback tensor comparisons. The generic field-projection lemma is kept separate: monoidality
is a conclusion for the standard structures, not a premise of Stacks 0FPN.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom.modulePushforwardDerived

set_option backward.isDefEq.respectTransparency false in
private theorem isMonoidal_conjugate
    {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A}
    [L₁.Monoidal] [L₂.Monoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal]
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [adj₁.IsMonoidal] [adj₂.IsMonoidal]
    (α : L₂ ⟶ L₁) [NatTrans.IsMonoidal α] :
    NatTrans.IsMonoidal (conjugateEquiv adj₁ adj₂ α) := by
  have h : conjugateEquiv adj₁ adj₂ α =
      R₁.rightUnitor.inv ≫ Functor.whiskerLeft R₁ adj₂.unit ≫
        (Functor.associator R₁ L₂ R₂).inv ≫
        Functor.whiskerRight (Functor.whiskerLeft R₁ α) R₂ ≫
        Functor.whiskerRight adj₁.counit R₂ ≫ R₂.leftUnitor.hom := by
    ext X
    simp only [conjugateEquiv_apply_app, NatTrans.comp_app, Functor.rightUnitor_inv_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Functor.id_obj, Functor.leftUnitor_hom_app, Category.id_comp]
    erw [Category.comp_id]
  rw [h]
  infer_instance

section Generic

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  {Z : RingedSite.{uZ, vZ, w}}
variable (f : RingedSite.Hom X Y) (g : RingedSite.Hom Y Z)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
  [UnivLE.{max uZ vZ, z}]
variable [(f.modulePushforward.{z}).IsRightAdjoint]
variable [(g.modulePushforward.{z}).IsRightAdjoint]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} g) (ModuleQis.{z} Y)]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} (f.comp g)) (ModuleQis.{z} X)]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{z} g) (ModuleQis.{z} Z)]
variable [Functor.HasLeftDerivedFunctor
  (compositePullbackToDerived.{z} f g) (ModuleQis.{z} Z)]
variable [DerivedAdjunction.HasPair.{z} f]
variable [DerivedAdjunction.HasPair.{z} g]
variable [compositeDerivedPair.{z} f g]
set_option backward.isDefEq.respectTransparency false in
/-- The specified pushforward comparison is the mate of the canonical pullback comparison
under the actual composite adjunction. This identifies the constructed map without using a
separate counit-compatibility certificate. -/
theorem compComparison_eq_conjugate
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g)) :
    compComparison f g h_comparison =
      conjugateEquiv (compositeDerivedAdjunction f g)
        ((moduleDerivedAdjunction g).comp (moduleDerivedAdjunction f))
        (modulePullbackDerived.compComparison f g) := by
  ext K
  simp [compComparison, compIso, modulePushforwardDerivedCompIsoOfPullback,
    compositePushforwardAdjunction, Adjunction.rightAdjointUniq,
    conjugateEquiv_apply_app, Adjunction.ofNatIsoLeft]
  erw [Category.id_comp]

variable [MonoidalCategory (ModuleDerived.{z} X)]
variable [MonoidalCategory (ModuleDerived.{z} Y)]
variable [MonoidalCategory (ModuleDerived.{z} Z)]
variable [(modulePullbackDerived.{z} f).OplaxMonoidal]
variable [(modulePullbackDerived.{z} g).OplaxMonoidal]
variable [(compositePullbackDerived.{z} f g).OplaxMonoidal]

/-- The canonical lax monoidal structure on derived pushforward along a composite. -/
@[implicit_reducible]
def compositeLaxMonoidal : (modulePushforwardDerived.{z} (f.comp g)).LaxMonoidal :=
  @laxMonoidal.{z} _ _ (f.comp g) inferInstance inferInstance
    (modulePushforwardComp_isRightAdjoint f g) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance

/-- The canonical derived-pushforward composition comparison is monoidal relative to the
adjunction-induced lax structures and their composite. -/
def compComparisonIsMonoidal
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g)) : Prop :=
  @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ (compComparison f g h_comparison)
    (compositeLaxMonoidal f g)
    (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _
      (modulePushforwardDerived.{z} f) (modulePushforwardDerived.{z} g)
      (laxMonoidal f) (laxMonoidal g))

/-- A monoidal derived-pushforward composition comparison intertwines the relative cup product
for the composite with the iterated relative cup product. -/
theorem genericCupProduct_compComparison
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g))
    (h_monoidal : compComparisonIsMonoidal f g h_comparison)
    (K L : ModuleDerived.{z} X) :
    (@genericCupProduct.{z} _ _ (f.comp g) inferInstance inferInstance
      (modulePushforwardComp_isRightAdjoint f g) inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance K L) ≫
        (compComparison f g h_comparison).app (K ⊗ L) =
      ((compComparison f g h_comparison).app K ⊗ₘ
          (compComparison f g h_comparison).app L) ≫
        genericCupProduct g
          ((modulePushforwardDerived.{z} f).obj K)
          ((modulePushforwardDerived.{z} f).obj L) ≫
        (modulePushforwardDerived.{z} g).map (genericCupProduct f K L) := by
  exact h_monoidal.tensor K L


end Generic

section Canonical

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
  {E : Type uZ} [Category.{vZ} E]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
  {JZ : GrothendieckTopology E}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JZ.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
  {OZ : Sheaf JZ CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JZ AddCommGrpCat.{w}]
variable [JZ.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
  [UnivLE.{max uZ vZ, w}]
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JX OX)
  (RingedSite.ofCommRingSheaf JY OY))
variable (g : RingedSite.Hom (RingedSite.ofCommRingSheaf JY OY)
  (RingedSite.ofCommRingSheaf JZ OZ))
variable [(PresheafOfModules.pushforward.{w} f.structureSheafMap.hom).IsRightAdjoint]
variable [(PresheafOfModules.pushforward.{w} g.structureSheafMap.hom).IsRightAdjoint]
variable [(PresheafOfModules.pushforward.{w} (f.comp g).structureSheafMap.hom).IsRightAdjoint]
variable [(f.modulePushforward.{w}).IsRightAdjoint]
variable [(g.modulePushforward.{w}).IsRightAdjoint]

local instance : ((f.comp g).modulePushforward.{w}).IsRightAdjoint :=
  modulePushforwardComp_isRightAdjoint f g

variable [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{w} f)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JX OX))]
variable [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{w} g)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]
variable [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{w} (f.comp g))
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JX OX))]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{w} f)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]
variable [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{w} g)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JZ OZ))]
variable [Functor.HasLeftDerivedFunctor (compositePullbackToDerived.{w} f g)
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf JZ OZ))]
variable [DerivedAdjunction.HasPair.{w} f] [DerivedAdjunction.HasPair.{w} g]
variable [compositeDerivedPair.{w} f g]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JZ) OZ]
variable [ModuleDerived.KFlat.TensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.TensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.TensorDescends (J := JZ) OZ]
variable [ModuleDerived.KFlat.IsLocalization (J := JX) OX]
variable [ModuleDerived.KFlat.IsLocalization (J := JY) OY]
variable [ModuleDerived.KFlat.IsLocalization (J := JZ) OZ]
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := JY) OY]
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := JZ) OZ]

-- Fix the standard tensor and both the ordinary and derived pullback tensor comparisons.
attribute [local instance] ModuleDerived.monoidalCategory
attribute [local instance] RingedSite.Hom.commRingModulePullbackMonoidal

variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible f.modulePullback.{w}]
variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible g.modulePullback.{w}]
variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible (f.comp g).modulePullback.{w}]
variable [IsIso (modulePullbackDerived.GoodModels.comparison f)]
variable [IsIso (modulePullbackDerived.GoodModels.comparison g)]
variable [IsIso (modulePullbackDerived.GoodModels.comparison (f.comp g))]

attribute [local instance] modulePullbackDerived.monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The formal mate step for composition: monoidality of the standard pullback comparison
implies monoidality of the specified pushforward comparison. Proving the pullback premise is
a separate geometric obligation; the source-facing theorem does not take this premise. -/
theorem compComparison_isMonoidal_of_pullback
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g))
    (h_pullback : NatTrans.IsMonoidal (modulePullbackDerived.compComparison f g)) :
    compComparisonIsMonoidal f g h_comparison := by
  letI := laxMonoidal f
  letI := laxMonoidal g
  letI := compositeLaxMonoidal f g
  letI := h_pullback
  change NatTrans.IsMonoidal (compComparison f g h_comparison)
  rw [compComparison_eq_conjugate f g h_comparison]
  exact isMonoidal_conjugate _ _ _

/-- For the standard derived tensor and canonical pullback comparisons, the canonical
pushforward composition comparison is monoidal. No monoidal compatibility is assumed. -/
theorem compComparison_isMonoidal
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g)) :
    compComparisonIsMonoidal f g h_comparison := sorry

/-- Stacks 0FPN: the standard relative derived cup product is compatible with composition.
The invertibility input supplies the canonical pullback composition isomorphism used to define
the pushforward comparison; it does not assume cup-product compatibility. -/
@[stacks 0FPN]
theorem cupProduct_compComparison
    (h_comparison : IsIso (modulePullbackDerived.compComparison f g))
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) :
    cupProduct (f.comp g) K L ≫
        (compComparison f g h_comparison).app (K ⊗ L) =
      ((compComparison f g h_comparison).app K ⊗ₘ
          (compComparison f g h_comparison).app L) ≫
        cupProduct g ((modulePushforwardDerived.{w} f).obj K)
          ((modulePushforwardDerived.{w} f).obj L) ≫
        (modulePushforwardDerived.{w} g).map (cupProduct f K L) := by
  exact genericCupProduct_compComparison f g h_comparison
    (compComparison_isMonoidal f g h_comparison) K L

end Canonical

end RingedSite.Hom.modulePushforwardDerived
