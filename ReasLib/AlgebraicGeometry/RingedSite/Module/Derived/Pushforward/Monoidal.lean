module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Adjunction.Braided

@[expose] public section

/-!
# Monoidal derived pushforward on a commutative ringed site

The source-facing cup product uses the standard K-flat derived tensor and the tensor
comparison descended from `commRingModulePullbackMonoidal`. Its adjoint is that specified
comparison followed by the two counits, as in Stacks 0B6C.

`genericCupProduct` and `genericCupProductOfComparison` retain the construction for supplied
monoidal structures and comparisons; they are infrastructure interfaces.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom.modulePushforwardDerived

section Generic

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable (f : RingedSite.Hom X Y)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [(f.modulePushforward.{z}).IsRightAdjoint]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{z} f) (ModuleQis.{z} X)]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{z} f) (ModuleQis.{z} Y)]
variable [DerivedAdjunction.HasPair.{z} f]

section Comparison

variable [MonoidalCategory (ModuleDerived.{z} X)]
variable [MonoidalCategory (ModuleDerived.{z} Y)]

/-- The adjoint of a specified pullback tensor comparison followed by the two counits.
This generic interface does not assert that the comparison is the standard derived one. -/
noncomputable def genericCupProductOfComparison
    (comparison : ∀ A B : ModuleDerived.{z} Y,
      (modulePullbackDerived.{z} f).obj (A ⊗ B) ⟶
        (modulePullbackDerived.{z} f).obj A ⊗ (modulePullbackDerived.{z} f).obj B)
    (K L : ModuleDerived.{z} X) :
    (modulePushforwardDerived.{z} f).obj K ⊗
        (modulePushforwardDerived.{z} f).obj L ⟶
      (modulePushforwardDerived.{z} f).obj (K ⊗ L) :=
  (moduleDerivedAdjunction.{z} f).homEquiv _ _
    (comparison ((modulePushforwardDerived.{z} f).obj K)
        ((modulePushforwardDerived.{z} f).obj L) ≫
      ((moduleDerivedAdjunction.{z} f).counit.app K ⊗ₘ
        (moduleDerivedAdjunction.{z} f).counit.app L))

end Comparison

section Monoidal

variable [MonoidalCategory (ModuleDerived.{z} X)]
variable [MonoidalCategory (ModuleDerived.{z} Y)]
variable [(modulePullbackDerived.{z} f).OplaxMonoidal]

/-- The canonical lax monoidal structure on derived pushforward, transported across the derived
pullback-pushforward adjunction. -/
@[implicit_reducible]
noncomputable def laxMonoidal : (modulePushforwardDerived.{z} f).LaxMonoidal :=
  (moduleDerivedAdjunction.{z} f).rightAdjointLaxMonoidal

/-- The tensorator induced by a supplied oplax structure on derived pullback.
Use `cupProduct` for the standard derived tensor comparison of a commutative ringed site. -/
noncomputable abbrev genericCupProduct (K L : ModuleDerived.{z} X) :
    (modulePushforwardDerived.{z} f).obj K ⊗
        (modulePushforwardDerived.{z} f).obj L ⟶
      (modulePushforwardDerived.{z} f).obj (K ⊗ L) :=
  @Functor.LaxMonoidal.μ _ _ _ _ _ _ (modulePushforwardDerived.{z} f)
    (laxMonoidal f) K L

/-- The relative derived cup product satisfies the associativity coherence of the canonical lax
monoidal derived pushforward. -/
theorem genericCupProduct_assoc (K L M : ModuleDerived.{z} X) :
    genericCupProduct f K L ▷ (modulePushforwardDerived.{z} f).obj M ≫
        genericCupProduct f (K ⊗ L) M ≫
        (modulePushforwardDerived.{z} f).map (α_ K L M).hom =
      (α_ ((modulePushforwardDerived.{z} f).obj K)
        ((modulePushforwardDerived.{z} f).obj L)
        ((modulePushforwardDerived.{z} f).obj M)).hom ≫
        (modulePushforwardDerived.{z} f).obj K ◁ genericCupProduct f L M ≫
        genericCupProduct f K (L ⊗ M) := by
  letI := laxMonoidal f
  exact Functor.LaxMonoidal.associativity (modulePushforwardDerived.{z} f) K L M

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint-side characterization of the relative derived cup product: after derived
pullback and the counit, it is the oplax tensor comparison followed by the two counits. -/
theorem map_genericCupProduct_comp_counit (K L : ModuleDerived.{z} X) :
    (modulePullbackDerived.{z} f).map (genericCupProduct f K L) ≫
        (moduleDerivedAdjunction.{z} f).counit.app (K ⊗ L) =
      Functor.OplaxMonoidal.δ (modulePullbackDerived.{z} f)
          ((modulePushforwardDerived.{z} f).obj K)
          ((modulePushforwardDerived.{z} f).obj L) ≫
        ((moduleDerivedAdjunction.{z} f).counit.app K ⊗ₘ
          (moduleDerivedAdjunction.{z} f).counit.app L) := by
  let a : (modulePullbackDerived.{z} f).obj
      ((modulePushforwardDerived.{z} f).obj K ⊗
        (modulePushforwardDerived.{z} f).obj L) ⟶ K ⊗ L :=
    Functor.OplaxMonoidal.δ (modulePullbackDerived.{z} f)
        ((modulePushforwardDerived.{z} f).obj K)
        ((modulePushforwardDerived.{z} f).obj L) ≫
      ((moduleDerivedAdjunction.{z} f).counit.app K ⊗ₘ
        (moduleDerivedAdjunction.{z} f).counit.app L)
  change (modulePullbackDerived.{z} f).map
      ((moduleDerivedAdjunction.{z} f).homEquiv _ (K ⊗ L) a) ≫ _ = a
  exact ((moduleDerivedAdjunction.{z} f).homEquiv_counit _ _
    ((moduleDerivedAdjunction.{z} f).homEquiv _ (K ⊗ L) a)).symm.trans
      (((moduleDerivedAdjunction.{z} f).homEquiv _ (K ⊗ L)).symm_apply_apply a)

end Monoidal

section Braided

variable [MonoidalCategory (ModuleDerived.{z} X)]
variable [BraidedCategory (ModuleDerived.{z} X)]
variable [MonoidalCategory (ModuleDerived.{z} Y)]
variable [BraidedCategory (ModuleDerived.{z} Y)]
variable [(modulePullbackDerived.{z} f).Braided]

/-- The canonical lax braided structure on derived pushforward when derived pullback is braided
monoidal. -/
@[implicit_reducible]
noncomputable def laxBraided : (modulePushforwardDerived.{z} f).LaxBraided :=
  (moduleDerivedAdjunction.{z} f).rightAdjointLaxBraided

end Braided

end Generic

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
variable [(PresheafOfModules.pushforward.{w} f.structureSheafMap.hom).IsRightAdjoint]
variable [(f.modulePushforward.{w}).IsRightAdjoint]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{w} f) (ModuleQis.{w} (RingedSite.ofCommRingSheaf JX OX))]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{w} f) (ModuleQis.{w} (RingedSite.ofCommRingSheaf JY OY))]
variable [DerivedAdjunction.HasPair.{w} f]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.TensorDescends (J := JX) OX]
variable [ModuleDerived.KFlat.TensorDescends (J := JY) OY]
variable [ModuleDerived.KFlat.IsLocalization (J := JX) OX]
variable [ModuleDerived.KFlat.IsLocalization (J := JY) OY]
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := JY) OY]

-- Pin both tensor data and ordinary pullback data before forming any comparison certificates.
-- No caller-supplied monoidal structure is a parameter of the canonical API.
attribute [local instance] ModuleDerived.monoidalCategory
attribute [local instance] RingedSite.Hom.commRingModulePullbackMonoidal

variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible f.modulePullback.{w}]
variable [IsIso (modulePullbackDerived.GoodModels.comparison f)]

/-- Stacks 0B6C: the relative cup product for the standard K-flat derived tensor.
Its adjoint uses the specified standard pullback tensor comparison and the two counits. -/
@[stacks 0B6C "relative derived cup product"]
noncomputable def cupProduct
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) :
    (modulePushforwardDerived.{w} f).obj K ⊗
        (modulePushforwardDerived.{w} f).obj L ⟶
      (modulePushforwardDerived.{w} f).obj (K ⊗ L) :=
  letI := RingedSite.Hom.commRingModulePullbackMonoidal f
  genericCupProductOfComparison f (modulePullbackDerived.TensorPreservation.hom f) K L

/-- Associativity of the standard relative derived cup product. -/
@[stacks 0FPL "associativity of the relative derived cup product"]
theorem cupProduct_assoc
    (K L M : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) :
    cupProduct f K L ▷ (modulePushforwardDerived.{w} f).obj M ≫
        cupProduct f (K ⊗ L) M ≫
        (modulePushforwardDerived.{w} f).map (α_ K L M).hom =
      (α_ ((modulePushforwardDerived.{w} f).obj K)
        ((modulePushforwardDerived.{w} f).obj L)
        ((modulePushforwardDerived.{w} f).obj M)).hom ≫
        (modulePushforwardDerived.{w} f).obj K ◁ cupProduct f L M ≫
        cupProduct f K (L ⊗ M) := by
  letI := RingedSite.Hom.commRingModulePullbackMonoidal f
  letI := modulePullbackDerived.monoidal f
  exact genericCupProduct_assoc f K L M

set_option backward.isDefEq.respectTransparency false in
/-- The defining characterization in 0B6C uses the canonical derived tensor comparison. -/
@[stacks 0B6C "relative derived cup product adjoint characterization"]
theorem map_cupProduct_comp_counit
    (K L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf JX OX)) :
    (modulePullbackDerived.{w} f).map (cupProduct f K L) ≫
        (moduleDerivedAdjunction.{w} f).counit.app (K ⊗ L) =
      modulePullbackDerived.TensorPreservation.hom f
          ((modulePushforwardDerived.{w} f).obj K)
          ((modulePushforwardDerived.{w} f).obj L) ≫
        ((moduleDerivedAdjunction.{w} f).counit.app K ⊗ₘ
          (moduleDerivedAdjunction.{w} f).counit.app L) := by
  letI := RingedSite.Hom.commRingModulePullbackMonoidal f
  letI := modulePullbackDerived.monoidal f
  exact map_genericCupProduct_comp_counit f K L

end Canonical

end RingedSite.Hom.modulePushforwardDerived

-- The canonical ordinary pullback owner still inherits the named invertibility debts
-- `Construction.sheafUnitComparison_isIso` and `Construction.sheafTensorComparison_isIso`.
-- These select the unique inverses of specified maps; no arbitrary tensor or comparison is used.
