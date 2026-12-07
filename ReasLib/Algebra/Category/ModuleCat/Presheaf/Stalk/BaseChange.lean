module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar extension and stalks of module presheaves

This file owns the comparison between the stalk of `PresheafOfModules.pullback` and extension of
scalars on the stalk.  The pullback functor itself remains the mathlib owner.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf Opposite TopCat TopologicalSpace
open scoped ChangeOfRings

noncomputable section

universe u

namespace TopCat.Presheaf

/- At the presheaf level, `PresheafOfModules.pullback` is extension of scalars; at the stalk
level, `ModuleCat.extendScalars` is tensor product. The comparison morphism below identifies
these two constructions. -/

/-- The underlying stalk map induced by a morphism to a restricted-scalars presheaf module. -/
noncomputable abbrev stalkUnderlyingMapToRestricted
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶
      (PresheafOfModules.restrictScalars
        (commRingPresheafHomOverId p)).obj 𝒢) (x : X) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x →
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x :=
  (stalkFunctor Ab x).map
    ((PresheafOfModules.toPresheaf (ringPresheafOfComm 𝒪)).map φ)

/-- The stalk map to a restricted-scalars target preserves addition. -/
theorem stalkUnderlyingMapToRestricted_map_add
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶
      (PresheafOfModules.restrictScalars
        (commRingPresheafHomOverId p)).obj 𝒢) (x : X) :
    ∀ m n : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x,
      stalkUnderlyingMapToRestricted p φ x (m + n) =
        stalkUnderlyingMapToRestricted p φ x m +
          stalkUnderlyingMapToRestricted p φ x n := by
  intro m n
  exact ((stalkFunctor Ab x).map
    ((PresheafOfModules.toPresheaf (ringPresheafOfComm 𝒪)).map φ)).hom.map_add m n

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map to a restricted-scalars target is linear over the induced map on stalk rings. -/
theorem stalkUnderlyingMapToRestricted_map_smul
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶
      (PresheafOfModules.restrictScalars
        (commRingPresheafHomOverId p)).obj 𝒢) (x : X) :
    ∀ (r : 𝒪.stalk x)
      (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x),
      stalkUnderlyingMapToRestricted p φ x (r • m) =
        ((· • ·) : 𝒪'.stalk x →
          TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x →
          TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x)
          (((stalkFunctor CommRingCat x).map p) r)
          (stalkUnderlyingMapToRestricted p φ x m) := by
  intro r m
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq 𝒪 r
  obtain ⟨V, hVU, hV, b, rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq ℱ.presheaf m hU
  rw [← 𝒪.germ_res_apply (homOfLE hVU) x hV a,
    ← PresheafOfModules.germ_smul ℱ x V hV]
  have hmap (s : ℱ.obj (op V)) :
      stalkUnderlyingMapToRestricted p φ x (germ ℱ.presheaf V x hV s) =
        germ 𝒢.presheaf V x hV (φ.app (op V) s) :=
    stalkFunctor_map_germ_apply V x hV
      ((PresheafOfModules.toPresheaf _).map φ) s
  have hp : (stalkFunctor CommRingCat x).map p
      (𝒪.germ V x hV (𝒪.map (homOfLE hVU).op a)) =
        𝒪'.germ V x hV (p.app (op V) (𝒪.map (homOfLE hVU).op a)) :=
    stalkFunctor_map_germ_apply V x hV p _
  rw [hmap, hmap, hp]
  exact (congrArg (fun s => germ 𝒢.presheaf V x hV s)
    ((φ.app (op V)).hom.map_smul (𝒪.map (homOfLE hVU).op a) b)).trans
      (PresheafOfModules.germ_smul 𝒢 x V hV _ _)

/-- The stalk-linear map into a restricted-scalars target induced by a morphism of presheaf
modules. -/
noncomputable def stalkModuleMapToRestrict
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶
      (PresheafOfModules.restrictScalars
        (commRingPresheafHomOverId p)).obj 𝒢) (x : X) :
    ModuleCat.of (𝒪.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x) ⟶
      (ModuleCat.restrictScalars (((stalkFunctor CommRingCat x).map p).hom)).obj
        (ModuleCat.of (𝒪'.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x)) :=
  ConcreteCategory.ofHom
    { toFun := stalkUnderlyingMapToRestricted p φ x
      map_add' := stalkUnderlyingMapToRestricted_map_add p φ x
      map_smul' := stalkUnderlyingMapToRestricted_map_smul p φ x }

set_option backward.isDefEq.respectTransparency false in
/-- The stalk map to a restricted target agrees with scalar change under the explicit
stalk-skyscraper Hom equivalences. -/
theorem stalkModuleMapToRestrict_homEquiv
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    {ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)}
    {𝒢 : PresheafOfModules (ringPresheafOfComm 𝒪')}
    (φ : ℱ ⟶ (PresheafOfModules.restrictScalars
      (commRingPresheafHomOverId p)).obj 𝒢) (x : X)
    {N : ModuleCat (𝒪'.stalk x)}
    (h : PresheafOfModules.stalkModuleCatOfCommRing 𝒢 x ⟶ N) :
    PresheafOfModules.Skyscraper.homEquiv 𝒪 x ℱ _
        (stalkModuleMapToRestrict p φ x ≫
          (ModuleCat.restrictScalars (((stalkFunctor CommRingCat x).map p).hom)).map h) =
      φ ≫ (PresheafOfModules.restrictScalars (ringPresheafOfCommMap p)).map
        (PresheafOfModules.Skyscraper.homEquiv 𝒪' x 𝒢 N h) ≫
        (PresheafOfModules.Skyscraper.RestrictScalars.objIso p x N).hom := by
  apply PresheafOfModules.hom_ext
  intro U
  classical
  by_cases hU : x ∈ U.unop
  · ext m
    change (PresheafOfModules.Skyscraper.toApp 𝒪 x _ U) m =
      (PresheafOfModules.Skyscraper.RestrictScalars.appIso p x N U).hom
        ((PresheafOfModules.Skyscraper.toApp 𝒪' x h U) (φ.app U m))
    rw [PresheafOfModules.Skyscraper.toApp_of_mem 𝒪 x _ U hU,
      PresheafOfModules.Skyscraper.RestrictScalars.appIso_hom_apply_of_mem p x N U hU,
      PresheafOfModules.Skyscraper.toApp_of_mem 𝒪' x h U hU]
    let e := PresheafOfModules.Skyscraper.obj_eq_of_mem 𝒪 x
      ((ModuleCat.restrictScalars (((stalkFunctor CommRingCat x).map p).hom)).obj N) U hU
    let e' := PresheafOfModules.Skyscraper.obj_eq_of_mem 𝒪' x N U hU
    change (eqToHom e.symm)
        (h (stalkUnderlyingMapToRestricted p φ x (germ ℱ.presheaf U.unop x hU m))) =
      (eqToHom e.symm) ((eqToHom e') ((eqToHom e'.symm)
        (h (germ 𝒢.presheaf U.unop x hU (φ.app U m)))))
    have hc (n : N) : (eqToHom e') ((eqToHom e'.symm) n) = n :=
      ModuleCat.inv_hom_apply (eqToIso e').symm n
    rw [hc]
    apply congrArg (fun n : N => (eqToHom e.symm) n)
    exact congrArg (fun n => h n) (stalkFunctor_map_germ_apply U.unop x hU
      ((PresheafOfModules.toPresheaf _).map φ) m)
  · apply (PresheafOfModules.Skyscraper.obj_isZero_of_not_mem 𝒪 x _ U hU).eq_of_tgt

/-- The canonical comparison from the extended-scalar stalk `ℱ_x ⊗[𝒪_x] 𝒪'_x` to the stalk of
the canonically extended presheaf. -/
@[stacks 03CU "stalk base-change comparison"]
noncomputable def stalkBaseChangeComparison
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    (ModuleCat.extendScalars (((stalkFunctor CommRingCat x).map p).hom)).obj
      (ModuleCat.of (𝒪.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x)) ⟶
        ModuleCat.of (𝒪'.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
            ((PresheafOfModules.pullback
              (commRingPresheafHomOverId p)).obj ℱ).presheaf x) :=
  ((ModuleCat.extendRestrictScalarsAdj (((stalkFunctor CommRingCat x).map p).hom)).homEquiv
      _ _).symm
    (stalkModuleMapToRestrict p
      ((PresheafOfModules.pullbackPushforwardAdjunction
        (commRingPresheafHomOverId p)).unit.app ℱ) x)

/-- The stalk base-change comparison sends `1 ⊗ₜ m` to the stalk of the extension adjunction
unit applied to `m`. -/
@[stacks 03CU "stalk base-change comparison on generators"]
theorem stalkBaseChangeComparison_one_tmul
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X)
    (m : PresheafOfModules.stalkModuleCatOfCommRing ℱ x) :
    stalkBaseChangeComparison p ℱ x
        ((1 : 𝒪'.stalk x) ⊗ₜ[𝒪.stalk x,
          ((stalkFunctor CommRingCat x).map p).hom] m) =
      stalkUnderlyingMapToRestricted p
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (commRingPresheafHomOverId p)).unit.app ℱ) x m := by
  change ((ModuleCat.extendRestrictScalarsAdj
    (((stalkFunctor CommRingCat x).map p).hom)).homEquiv _ _
      (stalkBaseChangeComparison p ℱ x)) m = _
  rw [stalkBaseChangeComparison, Equiv.apply_symm_apply] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is the map corresponding to the three scalar-change and stalk
adjunctions. This formula also characterizes it against every target stalk module. -/
theorem stalkBaseChangeComparison_homEquiv
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X)
    {N : ModuleCat (𝒪'.stalk x)}
    (h : PresheafOfModules.stalkModuleCatOfCommRing
      ((PresheafOfModules.pullback (commRingPresheafHomOverId p)).obj ℱ) x ⟶ N) :
    (ModuleCat.extendRestrictScalarsAdj
      (((stalkFunctor CommRingCat x).map p).hom)).homEquiv _ _
        (stalkBaseChangeComparison p ℱ x ≫ h) =
      (PresheafOfModules.Skyscraper.homEquiv 𝒪 x ℱ _).symm
        ((PresheafOfModules.ChangeOfRings.extensionRestrictionAdjunction
          (ringPresheafOfCommMap p)).homEquiv ℱ _
          (PresheafOfModules.Skyscraper.homEquiv 𝒪' x _ N h) ≫
          (PresheafOfModules.Skyscraper.RestrictScalars.objIso p x N).hom) := by
  rw [Adjunction.homEquiv_naturality_right, stalkBaseChangeComparison,
    Equiv.apply_symm_apply, Equiv.eq_symm_apply]
  rw [stalkModuleMapToRestrict_homEquiv]
  simp [PresheafOfModules.ChangeOfRings.extensionRestrictionAdjunction,
    PresheafOfModules.ChangeOfRings.pushforwardIso, Adjunction.homEquiv_apply,
    Category.assoc] <;> rfl

/-- The explicit inverse to the stalk base-change comparison.  It is obtained by transporting
the extension-of-scalars unit through the stalk-skyscraper and extension-restriction Hom
equivalences. -/
@[stacks 03CU "inverse stalk base-change comparison"]
noncomputable def stalkBaseChangeComparisonInv
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    ModuleCat.of (𝒪'.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          ((PresheafOfModules.pullback
            (commRingPresheafHomOverId p)).obj ℱ).presheaf x) ⟶
      (ModuleCat.extendScalars
        (((stalkFunctor CommRingCat x).map p).hom)).obj
        (ModuleCat.of (𝒪.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x)) :=
  (PresheafOfModules.Skyscraper.homEquiv 𝒪' x
    ((PresheafOfModules.pullback
      (commRingPresheafHomOverId p)).obj ℱ)
    ((ModuleCat.extendScalars
      (((stalkFunctor CommRingCat x).map p).hom)).obj
      (PresheafOfModules.stalkModuleCatOfCommRing ℱ x))).symm
    (((PresheafOfModules.ChangeOfRings.extensionRestrictionAdjunction
      (ringPresheafOfCommMap p)).homEquiv ℱ
      (PresheafOfModules.Skyscraper.atPoint 𝒪' x
        ((ModuleCat.extendScalars
          (((stalkFunctor CommRingCat x).map p).hom)).obj
          (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)))).symm
      (PresheafOfModules.Skyscraper.homEquiv 𝒪 x ℱ
        ((ModuleCat.restrictScalars
          (((stalkFunctor CommRingCat x).map p).hom)).obj
          ((ModuleCat.extendScalars
            (((stalkFunctor CommRingCat x).map p).hom)).obj
            (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)))
        ((ModuleCat.extendRestrictScalarsAdj
          (((stalkFunctor CommRingCat x).map p).hom)).unit.app
          (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)) ≫
        (PresheafOfModules.Skyscraper.RestrictScalars.objIso p x
          ((ModuleCat.extendScalars
            (((stalkFunctor CommRingCat x).map p).hom)).obj
            (PresheafOfModules.stalkModuleCatOfCommRing ℱ x))).inv))

/-- Under the stalk-skyscraper equivalence, the inverse stalk base-change map is the
extension-restriction transpose of the scalar-restricted skyscraper map. -/
theorem stalkBaseChangeComparisonInv_adjunct
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    PresheafOfModules.Skyscraper.homEquiv 𝒪' x
        ((PresheafOfModules.pullback
          (commRingPresheafHomOverId p)).obj ℱ)
        ((ModuleCat.extendScalars
          (((stalkFunctor CommRingCat x).map p).hom)).obj
          (PresheafOfModules.stalkModuleCatOfCommRing ℱ x))
        (stalkBaseChangeComparisonInv p ℱ x) =
      ((PresheafOfModules.ChangeOfRings.extensionRestrictionAdjunction
        (ringPresheafOfCommMap p)).homEquiv ℱ
        (PresheafOfModules.Skyscraper.atPoint 𝒪' x
          ((ModuleCat.extendScalars
            (((stalkFunctor CommRingCat x).map p).hom)).obj
            (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)))).symm
        (PresheafOfModules.Skyscraper.homEquiv 𝒪 x ℱ
          ((ModuleCat.restrictScalars
            (((stalkFunctor CommRingCat x).map p).hom)).obj
            ((ModuleCat.extendScalars
              (((stalkFunctor CommRingCat x).map p).hom)).obj
              (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)))
          ((ModuleCat.extendRestrictScalarsAdj
            (((stalkFunctor CommRingCat x).map p).hom)).unit.app
            (PresheafOfModules.stalkModuleCatOfCommRing ℱ x)) ≫
          (PresheafOfModules.Skyscraper.RestrictScalars.objIso p x
            ((ModuleCat.extendScalars
              (((stalkFunctor CommRingCat x).map p).hom)).obj
              (PresheafOfModules.stalkModuleCatOfCommRing ℱ x))).inv) := by
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- The stalk base-change comparison followed by its explicit inverse is the identity. -/
theorem stalkBaseChangeComparison_hom_inv_id
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    stalkBaseChangeComparison p ℱ x ≫ stalkBaseChangeComparisonInv p ℱ x = 𝟙 _ := by
  apply ((ModuleCat.extendRestrictScalarsAdj
    (((stalkFunctor CommRingCat x).map p).hom)).homEquiv _ _).injective
  rw [stalkBaseChangeComparison_homEquiv, stalkBaseChangeComparisonInv_adjunct,
    Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply,
    Adjunction.homEquiv_id]


set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison is an epimorphism, since its action on Hom sets is a
composition of the scalar-change and stalk-skyscraper equivalences. -/
theorem stalkBaseChangeComparison_epi
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    Epi (stalkBaseChangeComparison p ℱ x) := by
  constructor
  intro N h k heq
  apply (PresheafOfModules.Skyscraper.homEquiv 𝒪' x _ N).injective
  apply ((PresheafOfModules.ChangeOfRings.extensionRestrictionAdjunction
    (ringPresheafOfCommMap p)).homEquiv ℱ _).injective
  rw [← cancel_mono (PresheafOfModules.Skyscraper.RestrictScalars.objIso p x N).hom]
  apply (PresheafOfModules.Skyscraper.homEquiv 𝒪 x ℱ _).symm.injective
  rw [← stalkBaseChangeComparison_homEquiv, ← stalkBaseChangeComparison_homEquiv, heq]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse followed by the stalk base-change comparison is the identity. -/
theorem stalkBaseChangeComparison_inv_hom_id
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    stalkBaseChangeComparisonInv p ℱ x ≫ stalkBaseChangeComparison p ℱ x = 𝟙 _ := by
  letI := stalkBaseChangeComparison_epi p ℱ x
  rw [← cancel_epi (stalkBaseChangeComparison p ℱ x), ← Category.assoc,
    stalkBaseChangeComparison_hom_inv_id]
  simp


/-- Extension of scalars on stalks is canonically isomorphic to the stalk of extension of
scalars of module presheaves. -/
@[stacks 03CU "stalk base-change isomorphism"]
noncomputable def stalkBaseChangeComparisonIso
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    (ModuleCat.extendScalars (((stalkFunctor CommRingCat x).map p).hom)).obj
        (ModuleCat.of (𝒪.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x)) ≅
      ModuleCat.of (𝒪'.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          ((PresheafOfModules.pullback
            (commRingPresheafHomOverId p)).obj ℱ).presheaf x) where
  hom := stalkBaseChangeComparison p ℱ x
  inv := stalkBaseChangeComparisonInv p ℱ x
  hom_inv_id := stalkBaseChangeComparison_hom_inv_id p ℱ x
  inv_hom_id := stalkBaseChangeComparison_inv_hom_id p ℱ x

/-- The forward map of the stalk base-change isomorphism is the canonical comparison. -/
theorem stalkBaseChangeComparisonIso_hom
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    (stalkBaseChangeComparisonIso p ℱ x).hom = stalkBaseChangeComparison p ℱ x := by
  rfl

/-- The inverse map of the stalk base-change isomorphism is the explicit comparison inverse. -/
theorem stalkBaseChangeComparisonIso_inv
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    (stalkBaseChangeComparisonIso p ℱ x).inv = stalkBaseChangeComparisonInv p ℱ x := by
  rfl

/-- The canonical comparison between extension of scalars on stalks and the stalk of the
extended presheaf is an isomorphism. -/
instance stalkBaseChangeComparison_isIso
    {X : TopCat.{u}} {𝒪 𝒪' : X.Presheaf CommRingCat.{u}} (p : 𝒪 ⟶ 𝒪')
    (ℱ : PresheafOfModules (ringPresheafOfComm 𝒪)) (x : X) :
    IsIso (stalkBaseChangeComparison p ℱ x) :=
  (stalkBaseChangeComparisonIso p ℱ x).isIso_hom

end TopCat.Presheaf
