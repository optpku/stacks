module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.DiscreteScalarRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldScalarStalk
variable (k : Type u) [Field k]
variable {S T : Type (u + 1)} [Ring S] [Ring T] (h : S →+* T)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u + 1} h)]

instance restriction_preservesFiltered :
    PreservesFilteredColimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u + 1} h) := by
  letI : (ModuleCat.restrictScalars.{u + 1} h).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).isLeftAdjoint
  infer_instance

-- The Hom universe is already `u`; provide its canonical smallness certificate
-- directly rather than searching through instances for essentially small sites.
local instance : LocallySmall.{u} (Spec (CommRingCat.of k)).Etale :=
  locallySmall_self _

/-- Scalar restriction commutes with the ACTUAL field-point colimit. -/
def iso (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} T)) :
    ((FieldModuleDescent.forward k S).obj
      ((sheafCompose (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} h)).obj F)).obj.V ≅
    (ModuleCat.restrictScalars.{u + 1} h).obj ((FieldModuleDescent.forward k T).obj F).obj.V :=
  ((FieldModuleDescent.point k).presheafFiberCompIso
    (ModuleCat.restrictScalars h : ModuleCat.{u + 1} T ⥤ ModuleCat.{u + 1} S)).app F.obj

/-- The canonical colimit comparison sends each germ to the germ of the
same section, with only its scalars restricted. -/
@[reassoc]
theorem toPresheafFiber_iso_hom
    (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} T))
    (U : (Spec (CommRingCat.of k)).Etale) (x : (FieldModuleDescent.point k).fiber.obj U) :
    (FieldModuleDescent.point k).toPresheafFiber U x
        ((sheafCompose (Spec (CommRingCat.of k)).smallEtaleTopology
          (ModuleCat.restrictScalars.{u + 1} h)).obj F).obj ≫ (iso k h F).hom =
      (ModuleCat.restrictScalars h).map
        ((FieldModuleDescent.point k).toPresheafFiber U x F.obj) :=
  (FieldModuleDescent.point k).toPresheafFiber_presheafFiberCompIso_hom_app
    (ModuleCat.restrictScalars h) U x F.obj

set_option backward.isDefEq.respectTransparency false in
/-- Moving the pointing of a germ commutes with restriction of scalars. -/
theorem iso_equivariant
    (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} T))
    (σ : Gal(AlgebraicClosure k/k)) :
    ((FieldModuleDescent.forward k S).obj
        ((sheafCompose (Spec (CommRingCat.of k)).smallEtaleTopology
          (ModuleCat.restrictScalars.{u + 1} h)).obj F)).obj.ρ σ ≫ (iso k h F).hom =
      (iso k h F).hom ≫ (ModuleCat.restrictScalars h).map
        (((FieldModuleDescent.forward k T).obj F).obj.ρ σ) := by
  apply (FieldModuleDescent.point k).presheafFiber_hom_ext
  intro U x
  rw [← Category.assoc]
  change ((FieldModuleDescent.point k).toPresheafFiber U x _ ≫
    (⟨FieldModuleDescent.fiberMap k σ⟩ : FieldModuleDescent.point k ⟶
      FieldModuleDescent.point k).presheafFiber.app _) ≫ _ = _
  simp only [GrothendieckTopology.Point.Hom.presheafFiber,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  erw [toPresheafFiber_iso_hom, toPresheafFiber_iso_hom_assoc, ← Functor.map_comp]
  congr 1
  change _ = (FieldModuleDescent.point k).toPresheafFiber U x _ ≫
    (⟨FieldModuleDescent.fiberMap k σ⟩ : FieldModuleDescent.point k ⟶
      FieldModuleDescent.point k).presheafFiber.app _
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

/-- The same scalar/stalk comparison with its actual field-point action.
Each group map is induced by the same point-fiber natural automorphism. -/
def discreteIso (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (FieldModuleDescent.forward k S).obj
      ((sheafCompose (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} h)).obj F) ≅
    (DiscreteScalarRestriction.functor h Gal(AlgebraicClosure k/k)).obj ((FieldModuleDescent.forward k T).obj F) :=
  ObjectProperty.isoMk _ (Action.mkIso (iso k h F) (iso_equivariant k h F))

end FieldScalarStalk
