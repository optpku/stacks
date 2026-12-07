module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationTopos

/-!
# Inverse image of abelian sheaves along a fiberwise augmentation

The stage inverse images `a_n⁻¹` of an augmentation towards a site `D` on sheaves
of abelian groups, the identifications `f_φ⁻¹ a_m⁻¹ ≅ a_n⁻¹`, and the assembled
total inverse image `a⁻¹` on the Grothendieck construction.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)
variable [h_fiberwise : IsFiberwiseSite F J]
variable [h_aug : IsAugmentation F J K u0]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
include h_fiberwise
include h_aug

/-- Stage inverse image `a_n⁻¹` of abelian sheaves, i.e. cocontinuous sheaf pullback along the
common composite `u_n`. -/
def IsAugmentation.abelianStageInverseImage (n : SimplexCategory) :
    Sheaf K.toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w} :=
  (IsAugmentation.stageFunctor F u0 n).sheafPullbackCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck K.toGrothendieck

/-- Unsheafified comparison of `a_n⁻¹ G` with the precomposition of `a_m⁻¹ G` along `u_φ`, using
the existing identification `u_φ ⋙ u_m ≅ u_n`. -/
private def IsAugmentation.abelianStageInverseImage_comp_whisker {m n : SimplexCategory}
    (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((IsAugmentation.stageFunctor F u0 n).op ⋙ G.obj) ≅
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) :=
  (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).mapIso
    (isoWhiskerRight (NatIso.op (IsAugmentation.stageFunctor_compIso F J K u0 φ)) G.obj)

/-- Sheafification of the unit identifying precomposition of `a_m⁻¹ G` with `f_φ⁻¹ a_m⁻¹ G`. -/
private def IsAugmentation.abelianStageInverseImage_comp_unit {m n : SimplexCategory}
    (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) ⟶
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) :=
  (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).map
    (whiskerLeft (F.map φ.op).toFunctor.op
      ((sheafificationAdjunction ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).unit.app
        ((IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)))

variable [∀ (m n : SimplexCategory) (φ : m ⟶ n)
    (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- Cocontinuous pushforward of `sheafify(u_φ.op ⋙ u_m.op ⋙ G)` along `u_φ`. -/
private def IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward
    {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w} :=
  ((F.map φ.op).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
      (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
    ((presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj))

/-- RAN unit of `u_m.op ⋙ G` followed by RAN of the sheafification unit of the precomposed
presenting presheaf `u_φ.op ⋙ u_m.op ⋙ G`. -/
private def IsAugmentation.abelianStageInverseImage_comp_unitInv_unit
    {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj ⟶
      (IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward
        F J K u0 φ G).obj :=
  ((F.map φ.op).toFunctor.op.ranAdjunction AddCommGrpCat.{w}).unit.app
      ((IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) ≫
    (F.map φ.op).toFunctor.op.ran.map
      ((sheafificationAdjunction ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).unit.app
        ((F.map φ.op).toFunctor.op ⋙
          (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj))

/-- Sheafification adjunct of `abelianStageInverseImage_comp_unitInv_unit`. -/
private def IsAugmentation.abelianStageInverseImage_comp_unitInv_adjunct
    {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G ⟶
      IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward F J K u0 φ G :=
  ((sheafificationAdjunction ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).homEquiv
      ((IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)
      (IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward
        F J K u0 φ G)).symm
    (IsAugmentation.abelianStageInverseImage_comp_unitInv_unit F J K u0 φ G)

/-- Presheaf map `u_φ.op ⋙ a_m⁻¹ G ⟶ sheafify(u_φ.op ⋙ u_m.op ⋙ G)` given by whiskering the
adjunct and applying the RAN counit of the precomposed sheafification. -/
private def IsAugmentation.abelianStageInverseImage_comp_unitInv_presheaf
    {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (F.map φ.op).toFunctor.op ⋙
        ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G).obj ⟶
      ((presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
        ((F.map φ.op).toFunctor.op ⋙
          (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)).obj :=
  whiskerLeft (F.map φ.op).toFunctor.op
      (IsAugmentation.abelianStageInverseImage_comp_unitInv_adjunct F J K u0 φ G).hom ≫
    ((F.map φ.op).toFunctor.op.ranAdjunction AddCommGrpCat.{w}).counit.app
      ((presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
        ((F.map φ.op).toFunctor.op ⋙
          (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)).obj

/-- Inverse of `abelianStageInverseImage_comp_unit`, as the sheafification adjunct of whiskering
the adjunct of `a_m⁻¹ G` and the RAN counit of the precomposed sheafification. -/
private def IsAugmentation.abelianStageInverseImage_comp_unitInv
    {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ⟶
    (presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) :=
  ((sheafificationAdjunction ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).homEquiv
      ((F.map φ.op).toFunctor.op ⋙
        ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G).obj)
      ((presheafToSheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).obj
        ((F.map φ.op).toFunctor.op ⋙
          (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj))).symm
    (IsAugmentation.abelianStageInverseImage_comp_unitInv_presheaf F J K u0 φ G)

omit h_aug in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Before sheafification, the proposed inverse factors the presenting unit. -/
private theorem IsAugmentation.abelianStageInverseImage_comp_unitInv_fac
    {m n : SimplexCategory} (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    whiskerLeft (F.map φ.op).toFunctor.op
        ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).unit.app
          ((IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj)) ≫
      IsAugmentation.abelianStageInverseImage_comp_unitInv_presheaf F J K u0 φ G =
    (sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
      ((F.map φ.op).toFunctor.op ⋙ (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj) := by
  let t := (F.map φ.op).toFunctor
  let P := (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj
  let a := sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}
  let b := sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}
  let r := t.op.ranAdjunction AddCommGrpCat.{w}
  let Q := IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward F J K u0 φ G
  let k := IsAugmentation.abelianStageInverseImage_comp_unitInv_adjunct F J K u0 φ G
  have hk : a.unit.app P ≫ k.hom =
      r.unit.app P ≫ t.op.ran.map (b.unit.app (t.op ⋙ P)) :=
    (a.homEquiv P Q).apply_symm_apply _
  change whiskerLeft t.op (a.unit.app P) ≫
    (whiskerLeft t.op k.hom ≫ r.counit.app _) = b.unit.app (t.op ⋙ P)
  rw [← Category.assoc, ← whiskerLeft_comp, hk, whiskerLeft_comp, Category.assoc]
  change _ ≫ ((whiskeringLeft _ _ AddCommGrpCat.{w}).obj t.op).map
      (t.op.ran.map (b.unit.app (t.op ⋙ P))) ≫ _ = _
  calc
    _ = whiskerLeft t.op (r.unit.app P) ≫ r.counit.app (t.op ⋙ P) ≫
        b.unit.app (t.op ⋙ P) := by
      exact congrArg (fun z => whiskerLeft t.op (r.unit.app P) ≫ z)
        (r.counit.naturality (b.unit.app (t.op ⋙ P)))
    _ = _ := by
      rw [← Category.assoc]
      have htri := r.left_triangle_components P
      change whiskerLeft t.op (r.unit.app P) ≫ r.counit.app (t.op ⋙ P) = 𝟙 _ at htri
      rw [htri, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward stage comparison followed by its inverse is the identity. -/
private theorem IsAugmentation.abelianStageInverseImage_comp_hom_inv_id
    {m n : SimplexCategory} (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G ≫
      (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).inv) ≫
      ((IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).hom ≫
      IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G) = 𝟙 _ := by
  let b := sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}
  let t := (F.map φ.op).toFunctor
  let P := (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj
  let u := IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G
  let v := IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G
  suffices h : v ≫ u = 𝟙 _ by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
  apply (b.homEquiv _ _).injective
  rw [b.homEquiv_naturality_right]
  erw [b.homEquiv_id (t.op ⋙ ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G).obj)]
  dsimp only [v, IsAugmentation.abelianStageInverseImage_comp_unitInv]
  erw [Equiv.apply_symm_apply]
  change IsAugmentation.abelianStageInverseImage_comp_unitInv_presheaf F J K u0 φ G ≫
    u.hom = b.unit.app _
  let a := sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}
  let r := t.op.ranAdjunction AddCommGrpCat.{w}
  let S := presheafToSheaf (J (op n)).toGrothendieck AddCommGrpCat.{w}
  let Q := t.sheafPushforwardCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck (J (op m)).toGrothendieck
  let k := IsAugmentation.abelianStageInverseImage_comp_unitInv_adjunct F J K u0 φ G
  let P' := ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G).obj
  let d : (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G ⟶
      Q.obj (S.obj (t.op ⋙ P')) :=
    ⟨r.unit.app P' ≫ t.op.ran.map (b.unit.app (t.op ⋙ P'))⟩
  have hk_unit : a.unit.app P ≫ k.hom =
      r.unit.app P ≫ t.op.ran.map (b.unit.app (t.op ⋙ P)) :=
    (a.homEquiv P (IsAugmentation.abelianStageInverseImage_comp_precomposedPushforward
      F J K u0 φ G)).apply_symm_apply _
  have hk : k ≫ Q.map u = d := by
    apply (a.homEquiv P _).injective
    rw [a.homEquiv_naturality_right]
    change (a.unit.app P ≫ k.hom) ≫
        t.op.ran.map (S.map (whiskerLeft t.op (a.unit.app P))).hom =
      a.unit.app P ≫ d.hom
    rw [hk_unit, Category.assoc, ← t.op.ran.map_comp]
    erw [← b.unit.naturality]
    rw [t.op.ran.map_comp, ← Category.assoc]
    have hr := r.unit.naturality (a.unit.app P)
    change a.unit.app P ≫ r.unit.app P' =
      r.unit.app P ≫ t.op.ran.map (whiskerLeft t.op (a.unit.app P)) at hr
    change (r.unit.app P ≫ t.op.ran.map (whiskerLeft t.op (a.unit.app P))) ≫
        t.op.ran.map (b.unit.app (t.op ⋙ P')) =
      a.unit.app P ≫ (r.unit.app P' ≫ t.op.ran.map (b.unit.app (t.op ⋙ P')))
    rw [← hr, Category.assoc]
  change whiskerLeft t.op k.hom ≫ r.counit.app _ ≫ u.hom = _
  erw [← r.counit.naturality u.hom, ← Category.assoc, ← whiskerLeft_comp]
  change whiskerLeft t.op (k ≫ Q.map u).hom ≫ _ = _
  rw [hk]
  change whiskerLeft t.op (r.unit.app P' ≫ t.op.ran.map (b.unit.app (t.op ⋙ P'))) ≫
    r.counit.app (S.obj (t.op ⋙ P')).obj = b.unit.app (t.op ⋙ P')
  rw [whiskerLeft_comp, Category.assoc]
  calc
    _ = whiskerLeft t.op (r.unit.app P') ≫ r.counit.app (t.op ⋙ P') ≫
        b.unit.app (t.op ⋙ P') := by
      exact congrArg (fun z => whiskerLeft t.op (r.unit.app P') ≫ z)
        (r.counit.naturality (b.unit.app (t.op ⋙ P')))
    _ = _ := by
      have htri := r.left_triangle_components P'
      change whiskerLeft t.op (r.unit.app P') ≫ r.counit.app (t.op ⋙ P') = 𝟙 _ at htri
      rw [← Category.assoc, htri, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse stage comparison followed by the forward comparison is the identity. -/
private theorem IsAugmentation.abelianStageInverseImage_comp_inv_hom_id
    {m n : SimplexCategory} (φ : m ⟶ n) (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    ((IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).hom ≫
      IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G) ≫
      (IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G ≫
      (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).inv) = 𝟙 _ := by
  let b := sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}
  let t := (F.map φ.op).toFunctor
  let P := (IsAugmentation.stageFunctor F u0 m).op ⋙ G.obj
  let u := IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G
  let v := IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G
  have h : u ≫ v = 𝟙 _ := by
    apply (b.homEquiv _ _).injective
    change (b.homEquiv _ _) ((presheafToSheaf (J (op n)).toGrothendieck
      AddCommGrpCat.{w}).map (whiskerLeft t.op
        ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).unit.app P)) ≫ v) = _
    rw [b.homEquiv_naturality_left, b.homEquiv_id]
    change whiskerLeft t.op
        ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).unit.app P) ≫
      (b.homEquiv _ _) v = _
    dsimp only [v, IsAugmentation.abelianStageInverseImage_comp_unitInv]
    erw [Equiv.apply_symm_apply]
    exact IsAugmentation.abelianStageInverseImage_comp_unitInv_fac F J K u0 φ G
  change ((IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).hom ≫ u) ≫
    (v ≫ (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).inv) = _
  rw [Category.assoc, ← Category.assoc u, h]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Stage inverse-image comparisons commute with morphisms of abelian sheaves. -/
private theorem IsAugmentation.abelianStageInverseImage_comp_naturality
    {m n : SimplexCategory} (φ : m ⟶ n)
    {G H : Sheaf K.toGrothendieck AddCommGrpCat.{w}} (α : G ⟶ H) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
      (J (op n)).toGrothendieck (J (op m)).toGrothendieck).map
        ((IsAugmentation.abelianStageInverseImage F J K u0 m).map α) ≫
      (IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ H ≫
      (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ H).inv) =
    (IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G ≫
      (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).inv) ≫
      (IsAugmentation.abelianStageInverseImage F J K u0 n).map α := by
  let S := presheafToSheaf (J (op n)).toGrothendieck AddCommGrpCat.{w}
  let t := (F.map φ.op).toFunctor
  let M := IsAugmentation.stageFunctor F u0 m
  let N := IsAugmentation.abelianStageInverseImage F J K u0 n
  let A := IsAugmentation.abelianStageInverseImage F J K u0 m
  let T := t.sheafPullbackCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck (J (op m)).toGrothendieck
  let wG := IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G
  let wH := IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ H
  let uG := IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G
  let uH := IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ H
  let eG : T.obj (A.obj G) ≅ N.obj G :=
    ⟨IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G ≫ wG.inv,
      wG.hom ≫ uG,
      IsAugmentation.abelianStageInverseImage_comp_hom_inv_id F J K u0 φ G,
      IsAugmentation.abelianStageInverseImage_comp_inv_hom_id F J K u0 φ G⟩
  let eH : T.obj (A.obj H) ≅ N.obj H :=
    ⟨IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ H ≫ wH.inv,
      wH.hom ≫ uH,
      IsAugmentation.abelianStageInverseImage_comp_hom_inv_id F J K u0 φ H,
      IsAugmentation.abelianStageInverseImage_comp_inv_hom_id F J K u0 φ H⟩
  have hw : N.map α ≫ wH.hom = wG.hom ≫
      S.map (whiskerLeft t.op (whiskerLeft M.op α.hom)) := by
    change S.map _ ≫ S.map _ = S.map _ ≫ S.map _
    rw [← S.map_comp, ← S.map_comp]
    congr 1
    apply NatTrans.ext
    funext V
    exact (α.hom.naturality _).symm
  have hu : S.map (whiskerLeft t.op (whiskerLeft M.op α.hom)) ≫ uH =
      uG ≫ T.map (A.map α) := by
    change S.map _ ≫ S.map _ = S.map _ ≫ S.map _
    rw [← S.map_comp, ← S.map_comp]
    congr 1
    apply NatTrans.ext
    funext V
    exact congrArg (fun f => f.app (t.op.obj V))
      ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).unit.naturality
        (whiskerLeft M.op α.hom))
  have hf : N.map α ≫ eH.inv = eG.inv ≫ T.map (A.map α) := by
    change N.map α ≫ (wH.hom ≫ uH) = (wG.hom ≫ uG) ≫ _
    rw [← Category.assoc, hw]
    simp only [Category.assoc]
    rw [hu]
  change T.map (A.map α) ≫ eH.hom = eG.hom ≫ N.map α
  haveI : IsIso eH.inv := eH.isIso_inv
  apply (cancel_mono eH.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hf, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]


/-- The inverse image along a simplex operator composed with the stage inverse image is naturally
isomorphic to the inverse image at the target stage. -/
def IsAugmentation.abelianStageInverseImage_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    IsAugmentation.abelianStageInverseImage F J K u0 m ⋙
      (F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck ≅
      IsAugmentation.abelianStageInverseImage F J K u0 n :=
  NatIso.ofComponents
    (fun G ↦
      { hom :=
          IsAugmentation.abelianStageInverseImage_comp_unitInv F J K u0 φ G ≫
            (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).inv
        inv :=
          (IsAugmentation.abelianStageInverseImage_comp_whisker F J K u0 φ G).hom ≫
            IsAugmentation.abelianStageInverseImage_comp_unit F J K u0 φ G
        hom_inv_id := IsAugmentation.abelianStageInverseImage_comp_hom_inv_id F J K u0 φ G
        inv_hom_id := IsAugmentation.abelianStageInverseImage_comp_inv_hom_id F J K u0 φ G })
    (fun α ↦ IsAugmentation.abelianStageInverseImage_comp_naturality F J K u0 φ α)

/-- Restriction of the assembled abelian inverse image along a morphism of the Grothendieck
construction. -/
def IsAugmentation.abelianInverseImagePresheafMap
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) {X Y : Grothendieck F} (h : X ⟶ Y) :
    ((IsAugmentation.abelianStageInverseImage F J K u0 Y.base.unop).obj G).obj.obj
      (op Y.fiber) ⟶
    ((IsAugmentation.abelianStageInverseImage F J K u0 X.base.unop).obj G).obj.obj
      (op X.fiber) :=
  ((IsAugmentation.abelianStageInverseImage F J K u0 Y.base.unop).obj G).obj.map h.fiber.op ≫
    ((sheafificationAdjunction (J X.base).toGrothendieck AddCommGrpCat.{w}).unit.app
        ((F.map h.base).toFunctor.op ⋙
          ((IsAugmentation.abelianStageInverseImage F J K u0 Y.base.unop).obj G).obj)).app
      (op X.fiber) ≫
    ((IsAugmentation.abelianStageInverseImage_comp F J K u0 h.base.unop).hom.app G).hom.app
      (op X.fiber)

/-- The total fiberwise restriction maps preserve identities and composition. -/
private theorem IsAugmentation.abelianInverseImagePresheaf_laws
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (∀ U : Grothendieck F,
      IsAugmentation.abelianInverseImagePresheafMap F J K u0 G (𝟙 U) =
        𝟙 (((IsAugmentation.abelianStageInverseImage F J K u0 U.base.unop).obj G).obj.obj
          (op U.fiber))) ∧
    (∀ {U V W : Grothendieck F} (f : U ⟶ V) (g : V ⟶ W),
      IsAugmentation.abelianInverseImagePresheafMap F J K u0 G (f ≫ g) =
        IsAugmentation.abelianInverseImagePresheafMap F J K u0 G g ≫
          IsAugmentation.abelianInverseImagePresheafMap F J K u0 G f) := sorry

/-- The abelian presheaf with value at `U` given by the stage inverse image at its fiber. -/
def IsAugmentation.abelianInverseImagePresheaf
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    (Grothendieck F)ᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj W :=
    ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).obj G).obj.obj
      (op W.unop.fiber)
  map {W Z} η := IsAugmentation.abelianInverseImagePresheafMap F J K u0 G η.unop
  map_id W := (IsAugmentation.abelianInverseImagePresheaf_laws F J K u0 G).1 W.unop
  map_comp f g := (IsAugmentation.abelianInverseImagePresheaf_laws F J K u0 G).2 g.unop f.unop

/-- The stagewise assembled abelian inverse-image presheaf is a sheaf. -/
private theorem IsAugmentation.abelianInverseImage_isSheaf
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) :
    Presheaf.IsSheaf (topology F J)
      (IsAugmentation.abelianInverseImagePresheaf F J K u0 G) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Stagewise inverse images of a sheaf morphism commute with total fiberwise restriction. -/
private theorem IsAugmentation.abelianInverseImage_map_naturality
    {G H : Sheaf K.toGrothendieck AddCommGrpCat.{w}} (α : G ⟶ H)
    {W Z : (Grothendieck F)ᵒᵖ} (η : W ⟶ Z) :
    (IsAugmentation.abelianInverseImagePresheaf F J K u0 G).map η ≫
        ((IsAugmentation.abelianStageInverseImage F J K u0 Z.unop.base.unop).map α).hom.app
          (op Z.unop.fiber) =
      ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map α).hom.app
          (op W.unop.fiber) ≫
        (IsAugmentation.abelianInverseImagePresheaf F J K u0 H).map η := by
  let t := (F.map η.unop.base).toFunctor
  let A := IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop
  let B := IsAugmentation.abelianStageInverseImage F J K u0 Z.unop.base.unop
  let S := presheafToSheaf (J Z.unop.base).toGrothendieck AddCommGrpCat.{w}
  let adj := sheafificationAdjunction (J Z.unop.base).toGrothendieck AddCommGrpCat.{w}
  let e := IsAugmentation.abelianStageInverseImage_comp F J K u0 η.unop.base.unop
  have he := congrArg (fun f => f.hom.app (op Z.unop.fiber)) (e.hom.naturality α)
  have hu := congrArg (fun f => f.app (op Z.unop.fiber))
    (adj.unit.naturality (whiskerLeft t.op (A.map α).hom))
  have ha := (A.map α).hom.naturality η.unop.fiber.op
  change (A.obj G).obj.map η.unop.fiber.op ≫
      (adj.unit.app (t.op ⋙ (A.obj G).obj)).app (op Z.unop.fiber) ≫
      (e.hom.app G).hom.app (op Z.unop.fiber) ≫ (B.map α).hom.app (op Z.unop.fiber) =
    (A.map α).hom.app (op W.unop.fiber) ≫ (A.obj H).obj.map η.unop.fiber.op ≫
      (adj.unit.app (t.op ⋙ (A.obj H).obj)).app (op Z.unop.fiber) ≫
      (e.hom.app H).hom.app (op Z.unop.fiber)
  simp only [Functor.comp_map, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, whiskerLeft] at he hu
  calc
    _ = (A.obj G).obj.map η.unop.fiber.op ≫
        (adj.unit.app (t.op ⋙ (A.obj G).obj)).app (op Z.unop.fiber) ≫
        (S.map (whiskerLeft t.op (A.map α).hom)).hom.app (op Z.unop.fiber) ≫
        (e.hom.app H).hom.app (op Z.unop.fiber) := by
      exact congrArg (fun f => (A.obj G).obj.map η.unop.fiber.op ≫
        (adj.unit.app (t.op ⋙ (A.obj G).obj)).app (op Z.unop.fiber) ≫ f) he.symm
    _ = (A.obj G).obj.map η.unop.fiber.op ≫
        (A.map α).hom.app (t.op.obj (op Z.unop.fiber)) ≫
        (adj.unit.app (t.op ⋙ (A.obj H).obj)).app (op Z.unop.fiber) ≫
        (e.hom.app H).hom.app (op Z.unop.fiber) := by
      simpa only [Category.assoc, S, t, whiskerLeft, Functor.op, sheafToPresheaf, ObjectProperty.ι_map] using
        congrArg (fun f => (A.obj G).obj.map η.unop.fiber.op ≫ f ≫
          (e.hom.app H).hom.app (op Z.unop.fiber)) hu.symm
    _ = _ := by
      simpa only [Category.assoc, S, t, whiskerLeft, Functor.op, sheafToPresheaf, ObjectProperty.ι_map] using
        congrArg (fun f => f ≫
          (adj.unit.app (t.op ⋙ (A.obj H).obj)).app (op Z.unop.fiber) ≫
          (e.hom.app H).hom.app (op Z.unop.fiber)) ha


/-- The sheaf morphism obtained by applying inverse image at each stage. -/
private def IsAugmentation.abelianInverseImageMap
    {G H : Sheaf K.toGrothendieck AddCommGrpCat.{w}} (α : G ⟶ H) :
    (⟨IsAugmentation.abelianInverseImagePresheaf F J K u0 G,
      IsAugmentation.abelianInverseImage_isSheaf F J K u0 G⟩ :
        Sheaf (topology F J) AddCommGrpCat.{w}) ⟶
      ⟨IsAugmentation.abelianInverseImagePresheaf F J K u0 H,
        IsAugmentation.abelianInverseImage_isSheaf F J K u0 H⟩ :=
  ObjectProperty.homMk
    { app := fun W ↦
        ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map α).hom.app
          (op W.unop.fiber)
      naturality := fun _ _ η ↦
        IsAugmentation.abelianInverseImage_map_naturality F J K u0 α η }

/-- Stagewise inverse image of sheaf morphisms preserves identities and composition. -/
private theorem IsAugmentation.abelianInverseImage_map_laws :
    (∀ G : Sheaf K.toGrothendieck AddCommGrpCat.{w},
      IsAugmentation.abelianInverseImageMap F J K u0 (𝟙 G) =
        𝟙 (⟨IsAugmentation.abelianInverseImagePresheaf F J K u0 G,
          IsAugmentation.abelianInverseImage_isSheaf F J K u0 G⟩ :
            Sheaf (topology F J) AddCommGrpCat.{w})) ∧
    (∀ {G H L : Sheaf K.toGrothendieck AddCommGrpCat.{w}} (α : G ⟶ H) (β : H ⟶ L),
      IsAugmentation.abelianInverseImageMap F J K u0 (α ≫ β) =
        IsAugmentation.abelianInverseImageMap F J K u0 α ≫
          IsAugmentation.abelianInverseImageMap F J K u0 β) := by
  constructor
  · intro G
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    change ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map
      (𝟙 G)).hom.app (op W.unop.fiber) = 𝟙 _
    simp
  · intro G H L α β
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    change ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map
      (α ≫ β)).hom.app (op W.unop.fiber) =
        (((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map α).hom ≫
          ((IsAugmentation.abelianStageInverseImage F J K u0 W.unop.base.unop).map β).hom).app
            (op W.unop.fiber)
    simp


/-- Inverse image of abelian sheaves along the total augmentation. -/
def IsAugmentation.abelianInverseImage :
    Sheaf K.toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf (topology F J) AddCommGrpCat.{w} where
  obj G := ⟨IsAugmentation.abelianInverseImagePresheaf F J K u0 G,
    IsAugmentation.abelianInverseImage_isSheaf F J K u0 G⟩
  map α := IsAugmentation.abelianInverseImageMap F J K u0 α
  map_id := (IsAugmentation.abelianInverseImage_map_laws F J K u0).1
  map_comp := (IsAugmentation.abelianInverseImage_map_laws F J K u0).2

/-- Sections of `a⁻¹ G` over `X` are the sections of `a_{deg X}⁻¹ G` over the fiber of `X`. -/
theorem IsAugmentation.abelianInverseImage_obj_app
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (X : Grothendieck F) :
    ((IsAugmentation.abelianInverseImage F J K u0).obj G).obj.obj (op X) =
      ((IsAugmentation.abelianStageInverseImage F J K u0 X.base.unop).obj G).obj.obj
        (op X.fiber) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the total inverse image and the stage inverse image have identical restriction
maps. -/
private theorem IsAugmentation.restrictAbelianInverseImage_naturality
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (n : SimplexCategory)
    {U V : (F.obj (op n))ᵒᵖ} (f : U ⟶ V) :
    ((fiberRestrict F J AddCommGrpCat.{w} n).obj
      ((IsAugmentation.abelianInverseImage F J K u0).obj G)).obj.map f ≫ 𝟙 _ =
      𝟙 _ ≫ ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G).obj.map f := by
  let A := ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G).obj
  have h := (IsAugmentation.abelianInverseImagePresheaf_laws F J K u0 G).1
    ((ι F (op n)).obj V.unop)
  simp only [Category.comp_id, Category.id_comp]
  change IsAugmentation.abelianInverseImagePresheafMap F J K u0 G
    ((ι F (op n)).map f.unop) = A.map f
  simpa only [IsAugmentation.abelianInverseImagePresheafMap, ι, id_base, id_fiber, op_comp,
    Quiver.Hom.op_unop, Quiver.Hom.unop_op, op_unop, A, Functor.map_comp,
    Category.assoc, Category.comp_id] using
    congrArg (fun z => A.map f ≫ z) h

/-- Identity-on-sections identification of the degree-`n` restriction of `a⁻¹ G` with `a_n⁻¹ G`. -/
def IsAugmentation.restrictAbelianInverseImageIso
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (n : SimplexCategory) :
    (fiberRestrict F J AddCommGrpCat.{w} n).obj
      ((IsAugmentation.abelianInverseImage F J K u0).obj G) ≅
    (IsAugmentation.abelianStageInverseImage F J K u0 n).obj G :=
  ObjectProperty.isoMk _
    (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun f ↦ IsAugmentation.restrictAbelianInverseImage_naturality F J K u0 G n f))

/-- The forward map of `restrictAbelianInverseImageIso` is identity on sections. -/
theorem IsAugmentation.restrictAbelianInverseImageIso_hom_app
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (n : SimplexCategory)
    (U : (F.obj (op n))ᵒᵖ) :
    ((IsAugmentation.restrictAbelianInverseImageIso F J K u0 G n).hom.hom.app U) =
      𝟙 _ := rfl

/-- The inverse map of `restrictAbelianInverseImageIso` is identity on sections. -/
theorem IsAugmentation.restrictAbelianInverseImageIso_inv_app
    (G : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (n : SimplexCategory)
    (U : (F.obj (op n))ᵒᵖ) :
    ((IsAugmentation.restrictAbelianInverseImageIso F J K u0 G n).inv.hom.app U) =
      𝟙 _ := rfl

end CategoryTheory.Grothendieck

