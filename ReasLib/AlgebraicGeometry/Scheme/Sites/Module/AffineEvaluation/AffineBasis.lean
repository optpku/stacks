module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation.Underlying
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace SheafOfModules.AffineBasis

/-- Open subschemes, with their given structure morphism to the base. -/
noncomputable def opensOver {S : Scheme.{u}} (T : Over S) : T.left.Opens ⥤ Over S :=
  T.left.restrictFunctor ⋙ Over.map T.hom

/-- The restriction of a big-site module sheaf to the opens of an object,
retaining its genuine abelian groups of sections. -/
noncomputable def openRestriction {S : Scheme.{u}} (τ : StandardTopology)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) (T : Over S) :
    T.left.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (opensOver T).op ⋙ G.val.presheaf

/-- The specified small Zariski sheafification unit on a restriction of a big-site
sheaf is invertible. This is the only map inverted in `openRestrictionLift`.
It follows by restricting the big-site sheaf condition to Zariski open covers. -/
theorem openRestriction_unit_isIso {S : Scheme.{u}} (τ : StandardTopology)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) (T : Over S) :
    IsIso (toSheafify (Opens.grothendieckTopology T.left)
      (openRestriction τ G T)) := by
  let J := Opens.grothendieckTopology T.left
  have hrestrict : T.left.restrictFunctor.IsContinuous J (τ.overTopology T.left) := by
    rw [← Scheme.smallZariskiOpenFunctor_comp_forget]
    exact Functor.isContinuous_comp _ _ J T.left.smallZariskiTopology _
  letI := hrestrict
  letI : (Over.map T.hom).IsContinuous (τ.overTopology T.left) (τ.overTopology S) := by
    cases τ <;> infer_instance
  letI : (opensOver T).IsContinuous J (τ.overTopology S) :=
    Functor.isContinuous_comp _ _ J (τ.overTopology T.left) _
  apply isIso_toSheafify
  exact (opensOver T).op_comp_isSheaf_of_isSheaf J (τ.overTopology S)
    G.val.presheaf G.isSheaf

/-- Extend a map on opens by the actual small-site reflector, followed by the
unique inverse of its specified unit on the target restriction. No fullness or
existential presentation of a morphism is used. -/
noncomputable def openRestrictionLift {S : Scheme.{u}} (τ : StandardTopology)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) (T : Over S)
    {P : T.left.Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ openRestriction τ G T) :
    sheafify (Opens.grothendieckTopology T.left) P ⟶
      openRestriction τ G T :=
  sheafifyMap _ φ ≫ @inv _ _ _ _ _ (openRestriction_unit_isIso τ G T)

/-- The extension agrees with the supplied map before sheafification. -/
theorem openRestrictionLift_unit {S : Scheme.{u}} (τ : StandardTopology)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) (T : Over S)
    {P : T.left.Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ openRestriction τ G T) :
    toSheafify _ P ≫ openRestrictionLift τ G T φ = φ := by
  letI := openRestriction_unit_isIso τ G T
  dsimp [openRestrictionLift]
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- The top open is canonically the original object over the base. -/
noncomputable def topOverIso {S : Scheme.{u}} (T : Over S) :
    (opensOver T).obj ⊤ ≅ T :=
  Over.isoMk T.left.topIso (by rfl)

/-- Transport from sections on the top open to sections on the original object. -/
noncomputable def topSections {S : Scheme.{u}} (τ : StandardTopology)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) (T : Over S) :
    (openRestriction τ G T).obj (op ⊤) ⟶ G.val.presheaf.obj (op T) :=
  G.val.presheaf.map (topOverIso T).inv.op

end SheafOfModules.AffineBasis
