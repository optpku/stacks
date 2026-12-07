module

public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor

/-!
# Properties of presheaf extension by an initial object

This module owns the adjunction and full-faithfulness API for extension by an initial object
along an open-subspace inclusion. The underlying construction is owned by
`TopCat.Presheaf.ExtensionByInitial`.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w v u

variable {X : TopCat.{w}}

namespace TopCat.Presheaf.ExtensionByInitial.Properties

section Restriction

variable {C : Type u} [Category.{v} C] [HasInitial C]

namespace Restriction

/-- Ordinary restriction to an open subspace, by precomposition with its image-open functor.
No colimits in the coefficient category are needed. -/
abbrev functor (U : Opens X) : X.Presheaf C ⥤ (space U).Presheaf C :=
  (Functor.whiskeringLeft _ _ C).obj (subspaceInclusionFunctor U).op

/-- On an open of the subspace, extension by the initial object recovers the original value. -/
noncomputable def unitApp (U : Opens X) (ℱ : (space U).Presheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ℱ.obj V ⟶ ((functor U).obj
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).obj V :=
  let hImage : (subspaceInclusionFunctor U).obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let hValue :
      (TopCat.Presheaf.ExtensionByInitial.presheaf U ℱ).obj
          (op ((subspaceInclusionFunctor U).obj (unop V))) =
        ℱ.obj (op (preimageOpen U ((subspaceInclusionFunctor U).obj (unop V)))) := by
    classical
    change (if (subspaceInclusionFunctor U).obj (unop V) ≤ U then
      ℱ.obj (op (preimageOpen U ((subspaceInclusionFunctor U).obj (unop V)))) else ⊥_ C) = _
    rw [if_pos hImage]
  let hObj := hValue.trans
    (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop V))))
  eqToHom hObj.symm

set_option backward.isDefEq.respectTransparency false in
/-- The restriction unit components commute with restriction maps. -/
theorem unitApp_naturality (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    ℱ.map i ≫ unitApp U ℱ W =
      unitApp U ℱ V ≫
        ((functor U).obj ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i := by
  classical
  have hV : U.isOpenEmbedding.functor.obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  have hW : U.isOpenEmbedding.functor.obj (unop W) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  change ℱ.map i ≫ unitApp U ℱ W = unitApp U ℱ V ≫
    TopCat.Presheaf.ExtensionByInitial.map U ℱ (U.isOpenEmbedding.functor.op.map i)
  dsimp only [unitApp]
  rw [TopCat.Presheaf.ExtensionByInitial.map,
    dif_pos (show unop (U.isOpenEmbedding.functor.op.obj V) ≤ U from hV)]
  apply (cancel_mono (eqToHom
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hW))).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id]
  change ℱ.map i ≫
      eqToHom (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop W)))).symm =
    eqToHom (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop V)))).symm ≫
      ℱ.map ((Opens.map (inclusion U)).map (U.isOpenEmbedding.functor.map i.unop)).op
  rw [← eqToHom_map ℱ (congrArg op (Opens.map_functor_eq (unop W))).symm,
    ← eqToHom_map ℱ (congrArg op (Opens.map_functor_eq (unop V))).symm,
    ← Functor.map_comp, ← Functor.map_comp]
  apply Functor.congr_map
  exact Subsingleton.elim _ _

/-- The unit for extension by initial and ordinary restriction. -/
noncomputable def unit (U : Opens X) (ℱ : (space U).Presheaf C) :
    ℱ ⟶ (functor U).obj ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) where
  app := unitApp U ℱ
  naturality := fun _ _ i => unitApp_naturality U ℱ i

/-- Restrict a morphism out of extension by the initial object. -/
noncomputable def toRestriction (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    ℱ ⟶ (functor U).obj 𝒢 :=
  unit U ℱ ≫ (functor U).map η

open Classical in
/-- Extend a restricted morphism: use its given component inside `U`, and the unique map from
the initial object on every ambient open not contained in `U`. -/
noncomputable def liftApp (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (functor U).obj 𝒢) (V : (Opens X)ᵒᵖ) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).obj V ⟶ 𝒢.obj V :=
  if hV : unop V ≤ U then
    let hImage :
        (subspaceInclusionFunctor U).obj (preimageOpen U (unop V)) = unop V :=
      (Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV)
    eqToHom (by
      change (if unop V ≤ U then ℱ.obj (op (preimageOpen U (unop V))) else ⊥_ C) = _
      rw [if_pos hV]) ≫
      η.app (op (preimageOpen U (unop V))) ≫ 𝒢.map (eqToHom (congrArg op hImage))
  else
    eqToHom (by
      change (if unop V ≤ U then ℱ.obj (op (preimageOpen U (unop V))) else ⊥_ C) = _
      rw [if_neg hV]) ≫
      initial.to (𝒢.obj V)

set_option backward.isDefEq.respectTransparency false in
/-- The extended components commute with ambient restriction maps. -/
theorem liftApp_naturality (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (functor U).obj 𝒢)
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).map i ≫ liftApp U η W =
      liftApp U η V ≫ 𝒢.map i := by
  classical
  by_cases hV : unop V ≤ U
  · have hW : unop W ≤ U := i.unop.le.trans hV
    let k := ((Opens.map (inclusion U)).map i.unop).op
    let eV : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))) = V :=
      congrArg op ((Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV))
    let eW : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop W))) = W :=
      congrArg op ((Opens.functor_map_eq_inf U (unop W)).trans (inf_eq_left.mpr hW))
    change TopCat.Presheaf.ExtensionByInitial.map U ℱ i ≫ liftApp U η W = _
    rw [TopCat.Presheaf.ExtensionByInitial.map, dif_pos hV]
    simp only [liftApp, dif_pos hV, dif_pos hW, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [η.naturality_assoc]
    have hm : 𝒢.map (U.isOpenEmbedding.functor.op.map k) ≫ 𝒢.map (eqToHom eW) =
        𝒢.map (eqToHom eV) ≫ 𝒢.map i := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply Functor.congr_map
      exact Subsingleton.elim _ _
    simpa only [functor, Functor.whiskeringLeft, Functor.comp_map,
      Category.assoc] using congrArg
      (fun f ↦ eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hV) ≫
        η.app (op (preimageOpen U (unop V))) ≫ f) hm
  · apply (cancel_epi (eqToHom
      (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ hV).symm)).1
    exact initial.hom_ext _ _

/-- Extend a morphism into ordinary restriction. -/
noncomputable def lift (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C} (η : ℱ ⟶ (functor U).obj 𝒢) :
    (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢 where
  app := liftApp U η
  naturality := fun _ _ i => liftApp_naturality U η i

set_option backward.isDefEq.respectTransparency false in
/-- The explicit extension and restriction maps are inverse, and extension is natural in its
source. These are the only proof obligations in the componentwise construction. -/
theorem restriction_laws (U : Opens X) :
    (∀ {ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢),
      lift U (toRestriction U η) = η) ∧
    (∀ {ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (η : ℱ ⟶ (functor U).obj 𝒢), toRestriction U (lift U η) = η) ∧
    (∀ {ℱ' ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
      (f : ℱ' ⟶ ℱ) (g : ℱ ⟶ (functor U).obj 𝒢),
      lift U (f ≫ g) =
        (TopCat.Presheaf.ExtensionByInitial.functor U).map f ≫ lift U g) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro ℱ 𝒢 η
    apply NatTrans.ext
    funext V
    by_cases hV : unop V ≤ U
    · let e : op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))) = V :=
        congrArg op ((Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV))
      change liftApp U (toRestriction U η) V = η.app V
      simp only [liftApp, dif_pos hV]
      change eqToHom (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hV) ≫
        (unitApp U ℱ (op (preimageOpen U (unop V))) ≫
          η.app (op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V))))) ≫
            𝒢.map (eqToHom e) = η.app V
      simp only [Category.assoc]
      dsimp only [unitApp]
      simp only [eqToHom_trans_assoc]
      change eqToHom (congrArg ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).obj e.symm) ≫
        η.app (op (U.isOpenEmbedding.functor.obj (preimageOpen U (unop V)))) ≫
          𝒢.map (eqToHom e) = η.app V
      rw [← eqToHom_map ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) e.symm]
      exact (NatTrans.congr η e.symm).symm
    · apply (cancel_epi (eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ hV).symm)).1
      exact initial.hom_ext _ _
  · intro ℱ 𝒢 η
    apply NatTrans.ext
    funext V
    let A := U.isOpenEmbedding.functor.obj (unop V)
    have hA : A ≤ U :=
      (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
        (Opens.isOpenEmbedding_obj_top U)
    let e : op (preimageOpen U A) = V := congrArg op (Opens.map_functor_eq (unop V))
    let eA : op (U.isOpenEmbedding.functor.obj (preimageOpen U A)) = op A :=
      congrArg op ((Opens.functor_map_eq_inf U A).trans (inf_eq_left.mpr hA))
    change unitApp U ℱ V ≫ liftApp U η (op A) = η.app V
    simp only [liftApp, dif_pos hA]
    dsimp only [unitApp]
    simp only [eqToHom_trans_assoc]
    change eqToHom (congrArg ℱ.obj e.symm) ≫ η.app (op (preimageOpen U A)) ≫
      𝒢.map (eqToHom eA) = η.app V
    rw [← eqToHom_map ℱ e.symm, η.naturality_assoc]
    change η.app V ≫ 𝒢.map (U.isOpenEmbedding.functor.op.map (eqToHom e.symm)) ≫
      𝒢.map (eqToHom eA) = η.app V
    rw [← Functor.map_comp]
    have he : U.isOpenEmbedding.functor.op.map (eqToHom e.symm) ≫ eqToHom eA =
        𝟙 (op A) := Subsingleton.elim _ _
    rw [he]
    exact (congrArg (fun f ↦ η.app V ≫ f) (𝒢.map_id (op A))).trans (Category.comp_id _)
  · intro ℱ' ℱ 𝒢 f g
    apply NatTrans.ext
    funext V
    change liftApp U (f ≫ g) V =
      TopCat.Presheaf.ExtensionByInitial.homApp U f V ≫ liftApp U g V
    by_cases hV : unop V ≤ U
    · simp [liftApp, TopCat.Presheaf.ExtensionByInitial.homApp, hV, Category.assoc]
    · apply (cancel_epi (eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ' hV).symm)).1
      exact initial.hom_ext _ _

/-- The Hom equivalence for extension by initial and ordinary restriction. -/
noncomputable def homEquiv (U : Opens X) (ℱ : (space U).Presheaf C)
    (𝒢 : X.Presheaf C) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (functor U).obj 𝒢) where
  toFun := toRestriction U
  invFun := lift U
  left_inv := fun η => (restriction_laws U).1 η
  right_inv := fun η => (restriction_laws U).2.1 η

/-- Restriction of morphisms is natural in the target presheaf. -/
theorem toRestriction_naturality_right (U : Opens X)
    {ℱ : (space U).Presheaf C} {𝒢 𝒢' : X.Presheaf C}
    (f : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) (g : 𝒢 ⟶ 𝒢') :
    toRestriction U (f ≫ g) = toRestriction U f ≫ (functor U).map g := by
  simp only [toRestriction, Functor.map_comp, Category.assoc]

end Restriction

/-- Extension by an initial object is left adjoint to ordinary restriction to an open subspace.
Only an initial object is required in the coefficient category. The comparison with general
presheaf pullback is provided separately by `pullbackRestrictionIso` and `pullbackAdjunction`. -/
noncomputable def adjunction (U : Opens X) :
    TopCat.Presheaf.ExtensionByInitial.functor U ⊣ Restriction.functor (C := C) U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := Restriction.homEquiv U
      homEquiv_naturality_left_symm := fun f g => (Restriction.restriction_laws U).2.2 f g
      homEquiv_naturality_right := Restriction.toRestriction_naturality_right U }

/-- The Hom equivalence of the restriction adjunction uses the explicit componentwise maps. -/
theorem adjunction_restriction_homEquiv (U : Opens X) (ℱ : (space U).Presheaf C)
    (𝒢 : X.Presheaf C) :
    (adjunction (C := C) U).homEquiv ℱ 𝒢 = Restriction.homEquiv U ℱ 𝒢 := by
  simp only [adjunction, Adjunction.mkOfHomEquiv_homEquiv]

end Restriction

section Pullback

variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C]

/-- Under the colimit hypotheses of general presheaf pullback, its open-subspace specialization
is canonically ordinary restriction. This is mathlib's open-map comparison. -/
noncomputable def pullbackRestrictionIso (U : Opens X) :
    TopCat.Presheaf.pullback C (inclusion U) ≅ Restriction.functor (C := C) U :=
  U.isOpenEmbedding.isOpenMap.pullbackIso

/-- The component on an open of the unit for extension by an initial object. -/
noncomputable def unitApp (U : Opens X) (ℱ : (space U).Presheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ℱ.obj V ⟶
      ((TopCat.Presheaf.pullback C (inclusion U)).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).obj V :=
  let hImage : (subspaceInclusionFunctor U).obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let hObj :=
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hImage).trans
      (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop V))))
  eqToHom hObj.symm ≫
    (U.isOpenEmbedding.isOpenMap.pullbackObjIso
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).inv.app V

set_option backward.isDefEq.respectTransparency false in
/-- The components of the extension-by-initial unit are natural in the subspace open. -/
theorem unitApp_naturality (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    ℱ.map i ≫ unitApp U ℱ W =
      unitApp U ℱ V ≫
        ((TopCat.Presheaf.pullback C (inclusion U)).obj
          ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i := by
  let e := U.isOpenEmbedding.isOpenMap.pullbackObjIso
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)
  change ℱ.map i ≫ (Restriction.unitApp U ℱ W ≫ e.inv.app W) =
    (Restriction.unitApp U ℱ V ≫ e.inv.app V) ≫ _
  have hn :
      ((Restriction.functor U).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i ≫ e.inv.app W =
      e.inv.app V ≫
        ((TopCat.Presheaf.pullback C (inclusion U)).obj
          ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i :=
    e.inv.naturality i
  rw [← Category.assoc, Restriction.unitApp_naturality, Category.assoc,
    hn, ← Category.assoc]

/-- The unit natural transformation for extension by an initial object on presheaves. -/
noncomputable def unit (U : Opens X) (ℱ : (space U).Presheaf C) :
    ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) where
  app := unitApp U ℱ
  naturality := fun _ _ i => unitApp_naturality U ℱ i

/-- The explicit pullback unit is the restriction unit followed by the open-map comparison. -/
theorem unit_eq_restriction (U : Opens X) (ℱ : (space U).Presheaf C) :
    unit U ℱ = Restriction.unit U ℱ ≫
      (pullbackRestrictionIso U).inv.app
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) := by
  apply NatTrans.ext
  funext V
  rfl

/-- The component on an open of the inverse of the extension-by-initial unit: the pullback of
`jₚ! ℱ` to `U` is computed on the image open, where `jₚ! ℱ` recovers the sections of `ℱ`. -/
noncomputable def unitInvApp (U : Opens X) (ℱ : (space U).Presheaf C)
    (V : (Opens (space U))ᵒᵖ) :
    ((TopCat.Presheaf.pullback C (inclusion U)).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).obj V ⟶ ℱ.obj V :=
  let hImage : (subspaceInclusionFunctor U).obj (unop V) ≤ U :=
    (U.isOpenEmbedding.functor.map (homOfLE le_top)).le.trans_eq
      (Opens.isOpenEmbedding_obj_top U)
  let hObj :=
    (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hImage).trans
      (congrArg ℱ.obj (congrArg op (Opens.map_functor_eq (unop V))))
  (U.isOpenEmbedding.isOpenMap.pullbackObjIso
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).hom.app V ≫
    eqToHom hObj

set_option backward.isDefEq.respectTransparency false in
/-- The inverse unit components are natural in the subspace open. -/
theorem unitInvApp_naturality (U : Opens X) (ℱ : (space U).Presheaf C)
    {V W : (Opens (space U))ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.pullback C (inclusion U)).obj
        ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ)).map i ≫ unitInvApp U ℱ W =
      unitInvApp U ℱ V ≫ ℱ.map i := by
  haveI : IsIso (unitApp U ℱ V) := by
    dsimp only [unitApp]
    infer_instance
  apply (cancel_epi (unitApp U ℱ V)).1
  rw [← Category.assoc, ← unitApp_naturality, Category.assoc]
  dsimp only [unitApp, unitInvApp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp]

/-- The explicit inverse of the extension-by-initial unit. -/
noncomputable def unitInv (U : Opens X) (ℱ : (space U).Presheaf C) :
    (TopCat.Presheaf.pullback C (inclusion U)).obj
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) ⟶ ℱ where
  app := unitInvApp U ℱ
  naturality := fun _ _ i ↦ unitInvApp_naturality U ℱ i

set_option backward.isDefEq.respectTransparency false in
/-- The unit followed by its explicit inverse is the identity. -/
theorem unit_comp_unitInv (U : Opens X) (ℱ : (space U).Presheaf C) :
    unit U ℱ ≫ unitInv U ℱ = 𝟙 ℱ := by
  apply NatTrans.ext
  funext V
  change unitApp U ℱ V ≫ unitInvApp U ℱ V = 𝟙 _
  dsimp only [unitApp, unitInvApp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse followed by the unit is the identity. -/
theorem unitInv_comp_unit (U : Opens X) (ℱ : (space U).Presheaf C) :
    unitInv U ℱ ≫ unit U ℱ = 𝟙 _ := by
  apply NatTrans.ext
  funext V
  change unitInvApp U ℱ V ≫ unitApp U ℱ V = 𝟙 _
  dsimp only [unitApp, unitInvApp]
  simp only [Category.assoc, Iso.hom_inv_id_app, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- The extension-by-initial unit `ℱ ≅ j⁻¹ jₚ! ℱ` as an isomorphism with explicit inverse. -/
noncomputable def unitIso (U : Opens X) (ℱ : (space U).Presheaf C) :
    ℱ ≅ (TopCat.Presheaf.pullback C (inclusion U)).obj
      ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ) where
  hom := unit U ℱ
  inv := unitInv U ℱ
  hom_inv_id := unit_comp_unitInv U ℱ
  inv_hom_id := unitInv_comp_unit U ℱ

/-- Transpose a morphism out of extension by initial to a morphism into presheaf pullback. -/
noncomputable def toPullback (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢 :=
  unit U ℱ ≫ (TopCat.Presheaf.pullback C (inclusion U)).map η

/-- The forward transpose is transported along the canonical restriction comparison. -/
theorem toPullback_eq_restriction (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    toPullback U η = Restriction.toRestriction U η ≫
      (pullbackRestrictionIso U).inv.app 𝒢 := by
  rw [toPullback, unit_eq_restriction, Category.assoc,
    ← (pullbackRestrictionIso U).inv.naturality, ← Category.assoc]
  rfl

open Classical in
/-- The component on an ambient open of the inverse adjoint transpose. -/
noncomputable def liftApp (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢)
    (V : (Opens X)ᵒᵖ) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).obj V ⟶ 𝒢.obj V :=
  if hV : unop V ≤ U then
    let hImage :
        (subspaceInclusionFunctor U).obj (preimageOpen U (unop V)) = unop V :=
      (Opens.functor_map_eq_inf U (unop V)).trans (inf_eq_left.mpr hV)
    eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_le U ℱ hV) ≫
      η.app (op (preimageOpen U (unop V))) ≫
        (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒢).hom.app
          (op (preimageOpen U (unop V))) ≫
          𝒢.map (eqToHom (congrArg op hImage))
  else
    eqToHom
        (TopCat.Presheaf.ExtensionByInitial.presheaf_obj_eq_of_not_le U ℱ hV) ≫
      initial.to (𝒢.obj V)

set_option backward.isDefEq.respectTransparency false in
/-- The components of the inverse transpose are natural in the ambient open. -/
theorem liftApp_naturality (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢)
    {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ).map i ≫
        liftApp U η W =
      liftApp U η V ≫ 𝒢.map i := by
  simpa only [liftApp, Restriction.liftApp, TopCat.Presheaf.comp_app,
    pullbackRestrictionIso, IsOpenMap.pullbackIso, NatIso.ofComponents_hom_app, Category.assoc]
    using Restriction.liftApp_naturality U
      (η ≫ (pullbackRestrictionIso U).hom.app 𝒢) i

/-- The inverse adjoint transpose of a morphism into the pullback of a presheaf. -/
noncomputable def lift (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢) :
    (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢 where
  app := liftApp U η
  naturality := fun _ _ i => liftApp_naturality U η i

set_option backward.isDefEq.respectTransparency false in
/-- The inverse transpose uses the explicit ordinary-restriction lift. -/
theorem lift_eq_restriction (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢) :
    lift U η = Restriction.lift U (η ≫ (pullbackRestrictionIso U).hom.app 𝒢) := by
  apply NatTrans.ext
  funext V
  change liftApp U η V = Restriction.liftApp U
    (η ≫ (pullbackRestrictionIso U).hom.app 𝒢) V
  simp only [liftApp, Restriction.liftApp, TopCat.Presheaf.comp_app,
    pullbackRestrictionIso, IsOpenMap.pullbackIso, NatIso.ofComponents_hom_app, Category.assoc]

/-- Inverting the transpose of a morphism out of extension by initial recovers that morphism. -/
theorem lift_toPullback (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    lift U (toPullback U η) = η := by
  rw [lift_eq_restriction, toPullback_eq_restriction]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (Restriction.restriction_laws U).1 η

/-- Transposing `lift U η` back along the unit recovers `η`. -/
theorem unit_comp_lift (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢) :
    unit U ℱ ≫
      (TopCat.Presheaf.pullback C (inclusion U)).map (lift U η) = η := by
  change toPullback U (lift U η) = η
  rw [toPullback_eq_restriction, lift_eq_restriction,
    (Restriction.restriction_laws U).2.1]
  simp

/-- The Hom equivalence characterizing presheaf extension by an initial object. -/
noncomputable def homEquiv (U : Opens X) (ℱ : (space U).Presheaf C)
    (𝒢 : X.Presheaf C) :
    ((TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) ≃
      (ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢) where
  toFun := toPullback U
  invFun := lift U
  left_inv := lift_toPullback U
  right_inv := unit_comp_lift U

/-- The inverse transpose is natural in its source presheaf. -/
theorem lift_naturality_left (U : Opens X)
    {ℱ' ℱ : (space U).Presheaf C} {𝒢 : X.Presheaf C}
    (f : ℱ' ⟶ ℱ)
    (g : ℱ ⟶ (TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢) :
    lift U (f ≫ g) =
      (TopCat.Presheaf.ExtensionByInitial.functor U).map f ≫ lift U g := by
  rw [lift_eq_restriction, lift_eq_restriction, Category.assoc,
    (Restriction.restriction_laws U).2.2]

/-- The forward transpose is natural in its target presheaf. -/
theorem toPullback_naturality_right (U : Opens X)
    {ℱ : (space U).Presheaf C} {𝒢 𝒢' : X.Presheaf C}
    (f : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢)
    (g : 𝒢 ⟶ 𝒢') :
    toPullback U (f ≫ g) =
      toPullback U f ≫ (TopCat.Presheaf.pullback C (inclusion U)).map g := by
  simp only [toPullback, Functor.map_comp, Category.assoc]

/-- The pullback version of `adjunction`, transported along the canonical open-map comparison.
The additional colimits are needed only to express general presheaf pullback. -/
noncomputable def pullbackAdjunction (U : Opens X) :
    TopCat.Presheaf.ExtensionByInitial.functor U ⊣
      (TopCat.Presheaf.pullback C (inclusion U) :
        X.Presheaf C ⥤ (space U).Presheaf C) :=
  (adjunction (C := C) U).ofNatIsoRight (pullbackRestrictionIso U).symm

/-- The pullback transpose is the ordinary restriction transpose followed by the canonical
comparison from ordinary restriction to general pullback. -/
theorem pullbackAdjunction_homEquiv_apply (U : Opens X) {ℱ : (space U).Presheaf C}
    {𝒢 : X.Presheaf C}
    (η : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶ 𝒢) :
    (pullbackAdjunction (C := C) U).homEquiv ℱ 𝒢 η =
      Restriction.homEquiv U ℱ 𝒢 η ≫ (pullbackRestrictionIso U).inv.app 𝒢 := by
  rw [pullbackAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    adjunction_restriction_homEquiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transported adjunction has the explicit componentwise unit. -/
theorem pullbackAdjunction_unit_app_eq (U : Opens X) (ℱ : (space U).Presheaf C) :
    (pullbackAdjunction (C := C) U).unit.app ℱ = unit U ℱ := by
  rw [← Adjunction.homEquiv_id, pullbackAdjunction_homEquiv_apply]
  change Restriction.toRestriction U (𝟙 _) ≫ _ = _
  change (Restriction.unit U ℱ ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  exact (unit_eq_restriction U ℱ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The extension-by-initial unit is natural in the presheaf. -/
theorem unit_naturality (U : Opens X) {ℱ 𝒢 : (space U).Presheaf C}
    (η : ℱ ⟶ 𝒢) :
    η ≫ unit U 𝒢 =
      unit U ℱ ≫
        (TopCat.Presheaf.pullback C (inclusion U)).map
          ((TopCat.Presheaf.ExtensionByInitial.functor U).map η) := by
  simpa only [pullbackAdjunction_unit_app_eq, Functor.id_map, Functor.comp_map] using
    (pullbackAdjunction (C := C) U).unit.naturality η

/-- The explicit unit natural transformation for extension by an initial object. -/
noncomputable def unitNat (U : Opens X) :
    𝟭 ((space U).Presheaf C) ⟶
      TopCat.Presheaf.ExtensionByInitial.functor U ⋙
        TopCat.Presheaf.pullback C (inclusion U) where
  app := unit U
  naturality := fun _ _ η => unit_naturality U η

/-- The component of `unitNat U` is the explicit extension-by-initial unit component. -/
theorem unitNat_app (U : Opens X) (ℱ : (space U).Presheaf C) :
    (unitNat U).app ℱ = unit U ℱ := rfl

/-- The unit of the pullback adjunction is the explicit extension-by-initial unit. -/
theorem adjunction_unit (U : Opens X) :
    (pullbackAdjunction (C := C) U).unit = unitNat U := by
  apply NatTrans.ext
  funext ℱ
  exact pullbackAdjunction_unit_app_eq U ℱ

/-- The component of the pullback adjunction unit is the explicit unit component. -/
theorem adjunction_unit_app (U : Opens X) (ℱ : (space U).Presheaf C) :
    (pullbackAdjunction (C := C) U).unit.app ℱ = unit U ℱ := by
  rw [adjunction_unit]
  rfl

/-- The Hom equivalence of the pullback adjunction is the explicit transpose equivalence. -/
theorem adjunction_homEquiv (U : Opens X) (ℱ : (space U).Presheaf C)
    (𝒢 : X.Presheaf C) :
    (pullbackAdjunction (C := C) U).homEquiv ℱ 𝒢 = homEquiv U ℱ 𝒢 := by
  apply Equiv.ext
  intro η
  rw [Adjunction.homEquiv_apply, adjunction_unit_app]
  rfl

/-- The counit component of the pullback adjunction is the inverse transpose of the identity. -/
theorem adjunction_counit_app (U : Opens X) (𝒢 : X.Presheaf C) :
    (pullbackAdjunction (C := C) U).counit.app 𝒢 =
      lift U (𝟙 ((TopCat.Presheaf.pullback C (inclusion U)).obj 𝒢)) := by
  rw [← Adjunction.homEquiv_symm_id, adjunction_homEquiv]
  rfl

/-- The unit of any adjunction with this extension-by-initial functor is an isomorphism. -/
theorem unit_isIso_of_adj (U : Opens X)
    (adj : TopCat.Presheaf.ExtensionByInitial.functor U ⊣
      TopCat.Presheaf.pullback C (inclusion U)) :
    IsIso adj.unit := by
  haveI : IsIso (pullbackAdjunction (C := C) U).unit := by
    rw [adjunction_unit]
    haveI (ℱ : (space U).Presheaf C) : IsIso ((unitNat (C := C) U).app ℱ) :=
      (unitIso U ℱ).isIso_hom
    exact NatIso.isIso_of_isIso_app _
  rw [← Adjunction.unit_rightAdjointUniq_hom (pullbackAdjunction (C := C) U) adj]
  infer_instance

/-- The unit of the pullback version of the presheaf extension-by-initial adjunction is an
isomorphism. -/
instance unit_isIso (U : Opens X) :
    IsIso (pullbackAdjunction (C := C) U).unit := by
  rw [adjunction_unit]
  have (ℱ : (space U).Presheaf C) : IsIso ((unitNat (C := C) U).app ℱ) :=
    (unitIso U ℱ).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Presheaf extension by an initial object is fully faithful; a morphism
`jₚ! ℱ ⟶ jₚ! 𝒢` is pulled back along the open inclusion and composed with the explicit inverse
unit. -/
noncomputable def fullyFaithful (U : Opens X) :
    (TopCat.Presheaf.ExtensionByInitial.functor (C := C) U).FullyFaithful where
  preimage {_ 𝒢} f := toPullback U f ≫ unitInv U 𝒢
  map_preimage := by
    intro ℱ 𝒢 f
    apply (homEquiv U ℱ ((TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢)).injective
    change toPullback U ((TopCat.Presheaf.ExtensionByInitial.functor U).map
      (toPullback U f ≫ unitInv U 𝒢)) = toPullback U f
    rw [toPullback, ← unit_naturality, Category.assoc, unitInv_comp_unit,
      Category.comp_id]
  preimage_map := by
    intro ℱ 𝒢 f
    change (unit U ℱ ≫ (TopCat.Presheaf.pullback C (inclusion U)).map
      ((TopCat.Presheaf.ExtensionByInitial.functor U).map f)) ≫ unitInv U 𝒢 = f
    rw [← unit_naturality, Category.assoc, unit_comp_unitInv, Category.comp_id]

/-- The preimage of a morphism is restriction followed by the explicit inverse unit. -/
@[simp] theorem fullyFaithful_preimage (U : Opens X) {ℱ 𝒢 : (space U).Presheaf C}
    (f : (TopCat.Presheaf.ExtensionByInitial.functor U).obj ℱ ⟶
      (TopCat.Presheaf.ExtensionByInitial.functor U).obj 𝒢) :
    (fullyFaithful U).preimage f = toPullback U f ≫ unitInv U 𝒢 := rfl

end Pullback

end TopCat.Presheaf.ExtensionByInitial.Properties

end

end
