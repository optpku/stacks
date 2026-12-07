module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pointed

/-!
# Compactly supported direct image of pointed étale sheaves

The pointed compact-support direct image is obtained by sheafifying the colimit of its supported-section diagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}}

open FiniteSupport

theorem pointedLowerShriek_map_comp_apply
    (F : Sheaf X.smallEtaleTopology Pointed.{u})
    {U V T : X.Etale} (g : U ⟶ V) (h : V ⟶ T) (s : F.1.obj (op T)) :
    (F.1.map (g ≫ h).op).toFun s =
      (F.1.map g.op).toFun ((F.1.map h.op).toFun s) := by
  rw [op_comp, F.1.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the identity induces the identity on the colimit. -/
theorem pointedRestriction_colimit_id (f : X ⟶ Y) [LocallyQuasiFinite f]
    (F : Sheaf X.smallEtaleTopology Pointed.{u}) (V : Y.Etale) :
    colimMap (pointedAdmissibleRestriction f F (𝟙 V)) ≫
        colimit.pre (pointedAdmissibleDiagram f F V) (Admissible.pullbackFunctor f (𝟙 V)) =
      𝟙 (colimit (pointedAdmissibleDiagram f F V)) := by
  apply colimit.hom_ext
  intro A
  let h : A ≤ Admissible.pullback f (𝟙 V) A := by
    constructor
    · intro x hx
      change x ∈ (A.subset : Set _) at hx
      change baseChangeSchemeMap f (𝟙 V) x ∈ (A.subset : Set _)
      rw [baseChangeSchemeMap_id]
      exact hx
    · intro x hx
      change baseChangeSchemeMap f (𝟙 V) x ∈ A.ambient at hx
      change x ∈ A.ambient
      rw [baseChangeSchemeMap_id] at hx
      exact hx
  have hr : (pointedAdmissibleRestriction f F (𝟙 V)).app A =
      (pointedAdmissibleDiagram f F V).map (CategoryTheory.homOfLE h) := by
    apply Pointed.Hom.ext
    funext σ
    apply Subtype.ext
    change (F.1.map (preimageHom f (𝟙 V) A.ambient).op).toFun σ.val =
      (F.1.map (homOfLE (baseChangeToSource f V) h.2).op).toFun σ.val
    suffices heq : preimageHom f (𝟙 V) A.ambient =
        homOfLE (baseChangeToSource f V) h.2 by
      exact congrArg (fun k ↦ (F.1.map k.op).toFun σ.val) heq
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono A.ambient.ι).1
    change preimageSchemeHom f (𝟙 V) A.ambient ≫ A.ambient.ι =
      (baseChangeScheme f V).homOfLE h.2 ≫ A.ambient.ι
    calc
      preimageSchemeHom f (𝟙 V) A.ambient ≫ A.ambient.ι =
          (baseChangeSchemeMap f (𝟙 V) ⁻¹ᵁ A.ambient).ι ≫
            baseChangeSchemeMap f (𝟙 V) := IsOpenImmersion.lift_fac _ _ _
      _ = (baseChangeSchemeMap f (𝟙 V) ⁻¹ᵁ A.ambient).ι := by
        rw [baseChangeSchemeMap_id, Category.comp_id]
      _ = (baseChangeScheme f V).homOfLE h.2 ≫ A.ambient.ι :=
        (Scheme.homOfLE_ι (baseChangeScheme f V) h.2).symm
  simp only [Category.comp_id, ι_colimMap_assoc, colimit.ι_pre]
  rw [hr]
  exact colimit.w (pointedAdmissibleDiagram f F V) (CategoryTheory.homOfLE h)

set_option backward.isDefEq.respectTransparency false in
/-- Successive restrictions induce restriction along the composite on the colimit. -/
theorem pointedRestriction_colimit_comp (f : X ⟶ Y) [LocallyQuasiFinite f]
    (F : Sheaf X.smallEtaleTopology Pointed.{u})
    {V₁ V₂ V₃ : Y.Etale} (g : V₁ ⟶ V₂) (h : V₂ ⟶ V₃) :
    colimMap (pointedAdmissibleRestriction f F (g ≫ h)) ≫
        colimit.pre (pointedAdmissibleDiagram f F V₁) (Admissible.pullbackFunctor f (g ≫ h)) =
      (colimMap (pointedAdmissibleRestriction f F h) ≫
          colimit.pre (pointedAdmissibleDiagram f F V₂) (Admissible.pullbackFunctor f h)) ≫
        (colimMap (pointedAdmissibleRestriction f F g) ≫
          colimit.pre (pointedAdmissibleDiagram f F V₁) (Admissible.pullbackFunctor f g)) := by
  apply colimit.hom_ext
  intro A
  let k : Admissible.pullback f (g ≫ h) A ≤
      Admissible.pullback f g (Admissible.pullback f h A) := by
    constructor
    · intro x hx
      change baseChangeSchemeMap f (g ≫ h) x ∈ (A.subset : Set _) at hx
      change baseChangeSchemeMap f h (baseChangeSchemeMap f g x) ∈ (A.subset : Set _)
      simpa only [baseChangeSchemeMap_comp, Scheme.Hom.comp_apply] using hx
    · intro x hx
      change baseChangeSchemeMap f h (baseChangeSchemeMap f g x) ∈ A.ambient at hx
      change baseChangeSchemeMap f (g ≫ h) x ∈ A.ambient
      simpa only [baseChangeSchemeMap_comp, Scheme.Hom.comp_apply] using hx
  have hr : (pointedAdmissibleRestriction f F (g ≫ h)).app A ≫
        (pointedAdmissibleDiagram f F V₁).map (CategoryTheory.homOfLE k) =
      (pointedAdmissibleRestriction f F h).app A ≫
        (pointedAdmissibleRestriction f F g).app (Admissible.pullback f h A) := by
    apply Pointed.Hom.ext
    funext σ
    apply Subtype.ext
    change (F.1.map (homOfLE (baseChangeToSource f V₁) k.2).op).toFun
        ((F.1.map (preimageHom f (g ≫ h) A.ambient).op).toFun σ.val) =
      (F.1.map (preimageHom f g (Admissible.pullback f h A).ambient).op).toFun
        ((F.1.map (preimageHom f h A.ambient).op).toFun σ.val)
    erw [← pointedLowerShriek_map_comp_apply F, ← pointedLowerShriek_map_comp_apply F]
    suffices heq : homOfLE (baseChangeToSource f V₁) k.2 ≫
        preimageHom f (g ≫ h) A.ambient =
      preimageHom f g (Admissible.pullback f h A).ambient ≫
        preimageHom f h A.ambient by
      exact congrArg (fun k ↦ (F.1.map k.op).toFun σ.val) heq
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono A.ambient.ι).1
    change ((baseChangeScheme f V₁).homOfLE k.2 ≫
        preimageSchemeHom f (g ≫ h) A.ambient) ≫ A.ambient.ι =
      (preimageSchemeHom f g (baseChangeSchemeMap f h ⁻¹ᵁ A.ambient) ≫
        preimageSchemeHom f h A.ambient) ≫ A.ambient.ι
    simp only [Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
      baseChangeSchemeMap_comp]
    erw [Scheme.homOfLE_ι_assoc, IsOpenImmersion.lift_fac_assoc] <;>
      simp only [Category.assoc] <;> rfl
  simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_pre_assoc, colimit.ι_pre]
  erw [← Category.assoc, ← hr, Category.assoc, colimit.w]

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of compactly supported pointed sections over admissible supports. -/
def pointedLowerShriekPresheaf (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}] :
    Sheaf X.smallEtaleTopology Pointed.{u} ⥤ Y.Etaleᵒᵖ ⥤ Pointed.{u} where
  obj G :=
    { obj := fun V ↦ colimit (pointedAdmissibleDiagram f G V.unop)
      map := fun {V W} g ↦
        colimMap (pointedAdmissibleRestriction f G g.unop) ≫
          colimit.pre (pointedAdmissibleDiagram f G W.unop)
            (FiniteSupport.Admissible.pullbackFunctor f g.unop)
      map_id V := pointedRestriction_colimit_id f G V.unop
      map_comp g h := pointedRestriction_colimit_comp f G h.unop g.unop }
  map {G H} φ :=
    { app := fun V ↦
        colimMap
          { app := fun A ↦
              { toFun := fun s ↦
                  ⟨(φ.hom.app (op (mk (A.ambient.ι ≫
                      baseChangeToSource f V.unop)))).toFun s.1, by
                    change (H.1.map _).toFun ((φ.hom.app _).toFun s.1) = _
                    have hn := congrArg (fun k : Pointed.Hom _ _ ↦ k.toFun s.1)
                      (φ.hom.naturality
                        (FiniteSupport.homOfLE (baseChangeToSource f V.unop)
                          (TopologicalSpace.Opens.relativeComplement_le
                            (U := A.ambient) (Z := (A.subset : Set _))
                            (by exact A.isClosed_in_ambient))).op)
                    change (φ.hom.app _).toFun ((G.1.map _).toFun s.1) =
                      (H.1.map _).toFun ((φ.hom.app _).toFun s.1) at hn
                    rw [← hn]
                    change (φ.hom.app _).toFun ((G.1.map _).toFun s.1) = _
                    rw [s.2]
                    exact (φ.hom.app _).map_point⟩
                map_point := by
                  apply Subtype.ext
                  exact (φ.hom.app _).map_point }
            naturality := by
              intro A B h
              apply Pointed.Hom.ext
              funext s
              apply Subtype.ext
              exact congrArg (fun k : Pointed.Hom _ _ ↦ k.toFun s.1)
                (φ.hom.naturality
                  (FiniteSupport.homOfLE (baseChangeToSource f V.unop)
                    (leOfHom h).2).op) }
      naturality := by
        intro V W g
        apply colimit.hom_ext
        intro A
        simp only [Category.assoc, ι_colimMap_assoc, ι_colimMap,
          colimit.ι_pre_assoc, colimit.ι_pre]
        simp only [← Category.assoc]
        congr 1
        apply Pointed.Hom.ext
        funext s
        apply Subtype.ext
        exact congrArg (fun k : Pointed.Hom _ _ ↦ k.toFun s.1)
          (φ.hom.naturality (FiniteSupport.preimageHom f g.unop A.ambient).op) }
  map_id G := by
    apply NatTrans.ext
    funext V
    apply colimit.hom_ext
    intro A
    simp only [ι_colimMap, Category.comp_id]
    exact congrArg (fun k ↦ k ≫ colimit.ι (pointedAdmissibleDiagram f G V.unop) A)
      (show _ = 𝟙 _ from by
        apply Pointed.Hom.ext
        funext s
        apply Subtype.ext
        rfl)
  map_comp {G H K} φ ψ := by
    apply NatTrans.ext
    funext V
    apply colimit.hom_ext
    intro A
    simp only [NatTrans.comp_app, Category.assoc, ι_colimMap, ι_colimMap_assoc]
    rw [← Category.assoc]
    congr 1

/-- The value of the compact-support presheaf is the colimit of supported sections. -/
theorem pointedLowerShriekPresheaf_obj (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}]
    (G : Sheaf X.smallEtaleTopology Pointed.{u}) (V : Y.Etale) :
    ((pointedLowerShriekPresheaf f).obj G).obj (op V) =
      colimit (pointedAdmissibleDiagram f G V) := rfl

/-- The compact-support direct image on pointed sheaves. -/
def pointedLowerShriek (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}] :
    Sheaf X.smallEtaleTopology Pointed.{u} ⥤ Sheaf Y.smallEtaleTopology Pointed.{u} :=
  pointedLowerShriekPresheaf f ⋙ presheafToSheaf Y.smallEtaleTopology Pointed.{u}

/-- The value of pointed lower shriek is the sheafification of its presheaf. -/
theorem pointedLowerShriek_obj (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}]
    (G : Sheaf X.smallEtaleTopology Pointed.{u}) :
    (pointedLowerShriek f).obj G =
      (presheafToSheaf Y.smallEtaleTopology Pointed.{u}).obj
        ((pointedLowerShriekPresheaf f).obj G) := rfl

/-- The compact-support direct image on pointed sheaves has a right adjoint. -/
instance pointedLowerShriek_isLeftAdjoint (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}] :
    (pointedLowerShriek f).IsLeftAdjoint := sorry

/-- The stalk of pointed lower shriek is the coproduct of the fibre stalks. -/
theorem pointedLowerShriekStalkIso_nonempty (f : X ⟶ Y) [LocallyQuasiFinite f]
    [HasSheafify Y.smallEtaleTopology Pointed.{u}] (ybar : GeometricPoint Y) :
    Nonempty (pointedLowerShriek f ⋙ (GeometricPoint.toSmallEtalePoint ybar).sheafFiber ≅
      pointedStalkCoproduct f ybar) := sorry

end AlgebraicGeometry.Scheme.Etale

end
