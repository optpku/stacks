module

public import Mathlib.Topology.Sheaves.Module
public import Mathlib.Geometry.RingedSpace.Stalks
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.OverStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Module stalks on open subspaces

The additive comparison is the canonical open-embedding colimit comparison from
mathlib. In particular both directions come from the actual neighborhood diagrams.
Isomorphism detection can instead work directly with ambient stalks, avoiding any
change of scalar ring or a second model of module stalks.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- The additive stalk of a module on an open subspace agrees with its ambient stalk.
The restriction on the left is mathlib's canonical equivalence from the slice. -/
noncomputable def moduleOpenStalkAddIso (M : X.Modules) (U : Opens X) (x : U) :
    TopCat.Presheaf.stalk (X := TopCat.of U)
      ((U.sheafOfModulesEquivOver X.ringCatSheaf).functor.obj (M.over U)).val.presheaf x ≅
        TopCat.Presheaf.stalk M.val.presheaf x.1 :=
  PresheafedSpace.restrictStalkIso
    (⟨X.carrier, M.val.presheaf⟩ : PresheafedSpace AddCommGrpCat.{u})
    U.isOpenEmbedding x

set_option maxHeartbeats 800000 in
/-- The forward comparison takes the germ of a section on the subspace to its ambient
germ on the image open. -/
theorem moduleOpenStalkAddIso_hom_germ (M : X.Modules) (U : Opens X) (x : U)
    (V : Opens U) (hx : x ∈ V)
    (m : M.val.obj (op (U.isOpenEmbedding.functor.obj V))) :
    (moduleOpenStalkAddIso M U x).hom
      (TopCat.Presheaf.germ (X := TopCat.of U)
        ((U.sheafOfModulesEquivOver X.ringCatSheaf).functor.obj (M.over U)).val.presheaf
        V x hx m) =
      TopCat.Presheaf.germ M.val.presheaf (U.isOpenEmbedding.functor.obj V) x.1
        ⟨x, hx, rfl⟩ m :=
  PresheafedSpace.restrictStalkIso_hom_eq_germ_apply
    (⟨X.carrier, M.val.presheaf⟩ : PresheafedSpace AddCommGrpCat.{u})
    U.isOpenEmbedding V x hx m

set_option maxHeartbeats 800000 in
/-- On a representative from an image open, the inverse comparison returns the germ on
the subspace. Its well-definedness is supplied by mathlib's neighborhood colimit. -/
theorem moduleOpenStalkAddIso_inv_germ (M : X.Modules) (U : Opens X) (x : U)
    (V : Opens U) (hx : x ∈ V)
    (m : M.val.obj (op (U.isOpenEmbedding.functor.obj V))) :
    (moduleOpenStalkAddIso M U x).inv
      (TopCat.Presheaf.germ M.val.presheaf (U.isOpenEmbedding.functor.obj V) x.1
        ⟨x, hx, rfl⟩ m) =
      TopCat.Presheaf.germ (X := TopCat.of U)
        ((U.sheafOfModulesEquivOver X.ringCatSheaf).functor.obj (M.over U)).val.presheaf
        V x hx m :=
  PresheafedSpace.restrictStalkIso_inv_eq_germ_apply
    (⟨X.carrier, M.val.presheaf⟩ : PresheafedSpace AddCommGrpCat.{u})
    U.isOpenEmbedding V x hx m

/-- The canonical additive unit-stalk comparison sends a germ to the same ring germ.
This proof uses the colimit comparison directly, without the admitted linearity API. -/
theorem unitStalkAddIso_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (r : X.presheaf.obj (op U)) :
    (SheafOfModules.unitStalkAddIso X.sheaf x).hom
      (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hx r) =
        X.presheaf.germ U x hx r := by
  exact ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv
      (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat)
      ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩)) r

/-- Ringed-space specialization of the ambient-stalk criterion for the actual slice
restriction. The hypothesis refers to the canonical additive stalk map. -/
theorem isIso_moduleOver_of_stalk_bijective {M N : X.Modules} (f : M ⟶ N)
    (U : Opens X)
    (h : ∀ x ∈ U, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val))) :
    IsIso (f.over U) :=
  SheafOfModules.RingedSite.isIso_over_of_stalk_bijective f U h

end AlgebraicGeometry.RingedSpace
