module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula

/-!
# The specified mixed projection comparison for change of rings

All tensor products use the K-flat localization model. The oplax structure on derived
extension is fixed by `canonicalMonoidal`, including its specified good-model counit.
The comparison is the actual adjunction mate, not an independently selected isomorphism.

The remaining invertibility obligation is named in Prop. Its intended proof computes on a
K-flat model P for L: P ⊗ restriction(M) identifies termwise with
restriction((O' ⊗ P) ⊗ M), and this identification descends along the derived counit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open RingedSite.Hom

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O O' : Sheaf J CommRingCat.{w}} (α : O ⟶ O')
variable [(PresheafOfModules.pushforward.{w}
  (sameSiteHom α).structureSheafMap.hom).IsRightAdjoint]
variable [Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{w} (sameSiteHom α))
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf J O'))]
variable [Functor.HasLeftDerivedFunctor
  (modulePullbackToDerived.{w} (sameSiteHom α))
  (ModuleQis.{w} (RingedSite.ofCommRingSheaf J O))]
variable [DerivedAdjunction.HasPair.{w} (sameSiteHom α)]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := J) O]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (J := J) O']
variable [ModuleDerived.KFlat.TensorDescends (J := J) O]
variable [ModuleDerived.KFlat.TensorDescends (J := J) O']
variable [ModuleDerived.KFlat.IsLocalization (J := J) O]
variable [ModuleDerived.KFlat.IsLocalization (J := J) O']
variable [ModuleDerived.KFlat.TermwiseFlat.IsLocalization (J := J) O]

-- These local instances fix data; none is an input to the interfaces below.
attribute [local instance] ModuleDerived.monoidalCategory
local instance specifiedPullbackMonoidal :
    (modulePullbackDerived.{w} (sameSiteHom α)).Monoidal :=
  modulePullbackDerived.canonicalMonoidal (sameSiteHom α)

/-- The mixed comparison with the specified good-model normalization. -/
def derivedMixedProjectionFormulaHom
    (L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O))
    (M : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O')) :
    L ⊗ (modulePushforwardDerived.{w} (sameSiteHom α)).obj M ⟶
      (modulePushforwardDerived.{w} (sameSiteHom α)).obj
        ((pullbackDerived α).obj L ⊗ M) :=
  (moduleDerivedAdjunction.{w} (sameSiteHom α)).projectionFormulaMate L M

/-- D1 inverse debt for the specified mate. This is deliberately a theorem, not a global
instance or an existence assertion selecting an unrelated comparison. It covers arbitrary
unbounded inputs, hence also bounded-above L and both single coefficient objects. -/
theorem derivedMixedProjectionFormulaHom_isIso
    (L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O))
    (M : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O')) :
    IsIso (derivedMixedProjectionFormulaHom α L M) := by
  sorry

/-- The inverse is the unique inverse of the actual adjunction mate (D1). -/
def derivedMixedProjectionFormulaIso
    (L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O))
    (M : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O')) :
    L ⊗ (modulePushforwardDerived.{w} (sameSiteHom α)).obj M ≅
      (modulePushforwardDerived.{w} (sameSiteHom α)).obj
        ((pullbackDerived α).obj L ⊗ M) := by
  letI := derivedMixedProjectionFormulaHom_isIso α L M
  exact asIso (derivedMixedProjectionFormulaHom α L M)

/-- Computation in the actual derived adjunction with its fixed oplax tensorator. -/
@[simp]
theorem derivedMixedProjectionFormulaIso_hom
    (L : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O))
    (M : ModuleDerived.{w} (RingedSite.ofCommRingSheaf J O')) :
    (derivedMixedProjectionFormulaIso α L M).hom =
      (moduleDerivedAdjunction.{w} (sameSiteHom α)).projectionFormulaMate L M := rfl

end SheafOfModules.RingedSite.SameSite
