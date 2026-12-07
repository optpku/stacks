module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Meromorphic sections reconstructed from generic germs

On an integral scheme, an element of the generic stalk of an invertible module determines a
meromorphic section. This file supplies that construction and its characterizing properties.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The generic-germ map is an isomorphism of additive groups. Its inverse is supplied by
`meromorphicSectionSheaf_genericGerm_bijective`, whose proof uses the canonical comparison to the generic-point
skyscraper and its stalkwise isomorphism certificate. -/
noncomputable def meromorphicSectionGenericGermIso {X : Scheme.{u}} [IsIntegral X]
    (lineBundle : X.Modules) [Invertible lineBundle] :
    (X.meromorphicSectionSheaf lineBundle).val.presheaf.obj (op ⊤) ≅
      TopCat.Presheaf.stalk (X.meromorphicSectionSheaf lineBundle).val.presheaf (genericPoint X) := by
  let g := TopCat.Presheaf.Γgerm (X.meromorphicSectionSheaf lineBundle).val.presheaf (genericPoint X)
  -- Invert the fixed generic-germ map using its named bijectivity certificate.
  letI : IsIso g := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact Scheme.meromorphicSectionSheaf_genericGerm_bijective lineBundle
  exact asIso g

/-- The meromorphic section whose canonical generic germ is induced by an element of the
generic stalk of an invertible module on an integral scheme. The inverse of the generic-germ
isomorphism recovers a top-open value, and restriction gives the compatible global section. -/
noncomputable def meromorphicSectionOfGenericGerm {X : Scheme.{u}} [IsIntegral X]
    (lineBundle : X.Modules) [Invertible lineBundle]
    (germ : RingedSpace.stalkModuleCat lineBundle (genericPoint X)) :
    X.toLocallyRingedSpace.meromorphicSections lineBundle :=
  let K := X.meromorphicFunctionSheaf
  let Y : RingedSpace.{u} :=
    { carrier := X.toTopCat
      presheaf := K.1
      IsSheaf := K.2 }
  RingedSpace.sectionFromTop (X := Y) (X.meromorphicSectionSheaf lineBundle)
    ((meromorphicSectionGenericGermIso lineBundle).inv
      (X.toLocallyRingedSpace.meromorphicSectionStalkMap
        lineBundle (genericPoint X) germ))

/-- The selected meromorphic section has the canonical meromorphic-stalk image of the supplied
generic germ. -/
theorem meromorphicSectionOfGenericGerm_spec {X : Scheme.{u}} [IsIntegral X]
    (lineBundle : X.Modules) [Invertible lineBundle]
    (germ : RingedSpace.stalkModuleCat lineBundle (genericPoint X)) :
    SheafOfModules.sectionGermOfCommRing
        (meromorphicSectionOfGenericGerm lineBundle germ) (genericPoint X) =
      X.toLocallyRingedSpace.meromorphicSectionStalkMap
        lineBundle (genericPoint X) germ := by
  change TopCat.Presheaf.Γgerm (X.meromorphicSectionSheaf lineBundle).val.presheaf (genericPoint X)
    ((meromorphicSectionOfGenericGerm lineBundle germ).1 (op ⊤)) = _
  rw [meromorphicSectionOfGenericGerm, RingedSpace.sectionFromTop_eval_top]
  exact ConcreteCategory.congr_hom
    (meromorphicSectionGenericGermIso lineBundle).inv_hom_id _

/-- A meromorphic section with the prescribed canonical generic germ is the reconstructed
section. -/
theorem meromorphicSectionOfGenericGerm_unique {X : Scheme.{u}} [IsIntegral X]
    (lineBundle : X.Modules) [Invertible lineBundle]
    (germ : RingedSpace.stalkModuleCat lineBundle (genericPoint X))
    (section_ : X.toLocallyRingedSpace.meromorphicSections lineBundle)
    (hsection : SheafOfModules.sectionGermOfCommRing section_ (genericPoint X) =
      X.toLocallyRingedSpace.meromorphicSectionStalkMap
        lineBundle (genericPoint X) germ) :
    section_ = meromorphicSectionOfGenericGerm lineBundle germ := by
  have htop : section_.1 (op ⊤) =
      (meromorphicSectionOfGenericGerm lineBundle germ).1 (op ⊤) := by
    apply (Scheme.meromorphicSectionSheaf_genericGerm_bijective lineBundle).1
    exact hsection.trans (meromorphicSectionOfGenericGerm_spec lineBundle germ).symm
  apply PresheafOfModules.sections_ext
  intro U
  let i : op (⊤ : TopologicalSpace.Opens X.toTopCat) ⟶ U := (homOfLE le_top).op
  exact (section_.2 i).symm.trans
    ((congrArg (fun m ↦ (X.meromorphicSectionSheaf lineBundle).val.map i m) htop).trans
      ((meromorphicSectionOfGenericGerm lineBundle germ).2 i))

/-- The meromorphic section selected from a generic germ vanishes exactly when the germ does. -/
theorem meromorphicSectionOfGenericGerm_eq_zero_iff {X : Scheme.{u}} [IsIntegral X]
    (lineBundle : X.Modules) [Invertible lineBundle]
    (germ : RingedSpace.stalkModuleCat lineBundle (genericPoint X)) :
    meromorphicSectionOfGenericGerm lineBundle germ = 0 ↔ germ = 0 := by
  constructor
  · intro hs
    apply Scheme.meromorphicSectionStalkMap_generic_injective_of_isIntegral lineBundle
    have h := meromorphicSectionOfGenericGerm_spec lineBundle germ
    rw [hs] at h
    have hz : SheafOfModules.sectionGermOfCommRing
        (0 : X.toLocallyRingedSpace.meromorphicSections lineBundle) (genericPoint X) = 0 := by
      change (TopCat.Presheaf.Γgerm
        (X.meromorphicSectionSheaf lineBundle).val.presheaf (genericPoint X)) 0 = 0
      exact map_zero _
    have hu : X.toLocallyRingedSpace.meromorphicSectionStalkMap
        lineBundle (genericPoint X) 0 = 0 := by
      unfold LocallyRingedSpace.meromorphicSectionStalkMap
      exact map_zero _
    exact h.symm.trans (hz.trans hu.symm)
  · rintro rfl
    symm
    apply meromorphicSectionOfGenericGerm_unique lineBundle 0 0
    change (TopCat.Presheaf.Γgerm
      (X.meromorphicSectionSheaf lineBundle).val.presheaf (genericPoint X)) 0 = _
    rw [map_zero]
    unfold LocallyRingedSpace.meromorphicSectionStalkMap
    exact (map_zero _).symm

end AlgebraicGeometry.Scheme.Modules
