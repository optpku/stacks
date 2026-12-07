module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommLocalHomCoefficient
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

/-- Identity on the local natural transformations, with the required scalar law explicit. -/
def sectionIso (U : Y.Etaleᵒᵖ) :
    (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc)).obj
      ((NoncommLocalHom.obj h hc Y F J).obj.obj U) ≅
        (NoncommLocalHom.underlying h Y F J).obj.obj U :=
  ActualModuleRestriction.restrictionIso (NoncommLocalHom.opScalarHom h hc)
    ((NoncommLocalHom.obj h hc Y F J).obj.obj U)
    ((NoncommLocalHom.underlying h Y F J).obj.obj U) (AddEquiv.refl _)
    (NoncommLocalHom.coefficient_smul h hc Y F J U)

/-- Forgetting the right action recovers the same A-linear internal Hom by identity maps. -/
def underlyingIso :
    (sheafCompose Y.smallEtaleTopology
      (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))).obj
        (NoncommLocalHom.obj h hc Y F J) ≅ NoncommLocalHom.underlying h Y F J where
  hom := ObjectProperty.homMk
    { app := fun U ↦ (sectionIso h hc Y F J U).hom
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        rfl }
  inv := ObjectProperty.homMk
    { app := fun U ↦ (sectionIso h hc Y F J U).inv
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        rfl }
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    rfl
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    rfl

/-- No choice of a comparison map is hidden in scalar rebundling. -/
theorem sectionIso_hom_apply (U : Y.Etaleᵒᵖ)
    (α : NoncommLocalHom.Carrier h Y F J hc U) :
    (sectionIso h hc Y F J U).hom.hom α = α := rfl

/-- The inverse coefficient bridge also keeps the actual local transformation. -/
theorem sectionIso_inv_apply (U : Y.Etaleᵒᵖ)
    (α : (NoncommLocalHom.underlying h Y F J).obj.obj U) :
    (sectionIso h hc Y F J U).inv.hom α = α := rfl

/-- Coefficient rebundling commutes with restriction to each smaller chart. -/
theorem sectionIso_naturality {U V : Y.Etaleᵒᵖ} (f : U ⟶ V) :
    (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc)).map
        ((NoncommLocalHom.obj h hc Y F J).obj.map f) ≫
      (sectionIso h hc Y F J V).hom =
    (sectionIso h hc Y F J U).hom ≫
      (NoncommLocalHom.underlying h Y F J).obj.map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  rfl

end NoncommLocalHomCoefficient
