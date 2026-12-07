module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import ReasLib.CategoryTheory.Sites.Topos.EqualizerFunctor
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmentation
public import ReasLib.CategoryTheory.Sites.Grothendieck.SheafComparison
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek

/-!
# Augmentation morphisms of topoi, fiberwise case

A cocontinuous augmentation `u0` of a fiberwise simplicial site induces stage
morphisms of topoi `a_n` and a total morphism `a : Sh(C_total) ⟶ Sh(D)` whose
inverse image is the sheaf system of the functors `a_n⁻¹` and whose direct image
is the equalizer of the two coface maps `a_{0,*} F_0 ⇉ a_{1,*} F_1`. The total
morphism is presented by the cocontinuous functor sending a degree-`n` object
`U` to `u_n(U)`.
-/

-- Public constructions use private component maps without adding public implementation API.
set_option backward.privateInPublic true

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn Simplicial

noncomputable section

namespace CategoryTheory.Grothendieck

/- The following private lemmas characterize the existing comparisons after forgetting to
presheaves. They supply the coherence proofs without changing any comparison data. -/
namespace IsAugmentation.ComparisonCoherence

open Functor

universe t u1 u2 u3 u4 v1 v2 v3 v4

set_option backward.isDefEq.respectTransparency false in
private theorem ranHomEquiv_ofNatIsoLeft
    {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R R' : D ⥤ C}
    (a : L ⊣ R) (b : L' ⊣ R') (e : L ≅ L') {X : C} {Y : D}
    (f : L.obj X ⟶ Y) :
    a.homEquiv X Y f ≫ ((a.ofNatIsoLeft e).rightAdjointUniq b).hom.app Y =
      b.homEquiv X Y (e.inv.app X ≫ f) := by
  have h : (a.ofNatIsoLeft e).homEquiv X Y (e.inv.app X ≫ f) ≫
      ((a.ofNatIsoLeft e).rightAdjointUniq b).hom.app Y =
        b.homEquiv X Y (e.inv.app X ≫ f) := by
    rw [Adjunction.homEquiv_unit, Category.assoc,
      ((a.ofNatIsoLeft e).rightAdjointUniq b).hom.naturality,
      ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app,
      ← Adjunction.homEquiv_unit]
  simpa only [Adjunction.homEquiv_ofNatIsoLeft_apply, Iso.hom_inv_id_app_assoc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem ranHom_ext
    {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {Y : D} {Z : C} {g h : R.obj Y ⟶ Z}
    (w : ∀ (X : C) (f : L.obj X ⟶ Y), a.homEquiv X Y f ≫ g = a.homEquiv X Y f ≫ h) :
    g = h := by
  simpa using w (R.obj Y) ((a.homEquiv _ _).symm (𝟙 _))

variable {C : Type u1} [Category.{v1} C]
variable {D : Type u2} [Category.{v2} D]
variable {E : Type u3} [Category.{v3} E]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (L : GrothendieckTopology E)
variable (u : C ⥤ D) (v : D ⥤ E)
variable [u.IsCocontinuous J K] [v.IsCocontinuous K L]
variable {A : Type t} [Category A]
variable [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
variable [∀ P : Dᵒᵖ ⥤ A, v.op.HasPointwiseRightKanExtension P]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the specified identity comparison gives its defining Ran comparison. -/
private theorem sheafPushforwardCocontinuousId_hom [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousId A J).hom.app P).hom =
      (((((𝟭 C).op.ranAdjunction A).ofNatIsoLeft
        (eqToIso whiskeringLeft_obj_id)).rightAdjointUniq Adjunction.id).hom.app P.obj) := by
  rw [sheafPushforwardCocontinuousId, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf J A).map ((sheafToPresheaf J A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting transport along a site-functor isomorphism gives the specified Ran comparison. -/
private theorem sheafPushforwardCocontinuousIso_hom {u' : C ⥤ D} (e : u ≅ u') [u'.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom =
      (((u.op.ranAdjunction A).ofNatIsoLeft
        ((whiskeringLeft _ _ _).mapIso (NatIso.op e.symm))).rightAdjointUniq
          (u'.op.ranAdjunction A)).hom.app P.obj := by
  rw [sheafPushforwardCocontinuousIso, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf K A).map ((sheafToPresheaf K A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the composition comparison gives the comparison of the composite Ran adjunction. -/
private theorem sheafPushforwardCocontinuousComp_hom [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom =
      ((((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)).ofNatIsoLeft
        (whiskeringLeftObjCompIso u.op v.op).symm).rightAdjointUniq
          ((u ⋙ v).op.ranAdjunction A)).hom.app P.obj := by
  rw [sheafPushforwardCocontinuousComp, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf L A).map ((sheafToPresheaf L A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified identity comparison takes the Ran transpose back to the original morphism. -/
private theorem sheafPushforwardCocontinuousId_homEquiv
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Cᵒᵖ ⥤ A) (f : (𝟭 C).op ⋙ Q ⟶ P.obj) :
    ((𝟭 C).op.ranAdjunction A).homEquiv Q P.obj f ≫
      ((sheafPushforwardCocontinuousId A J).hom.app P).hom = f := by
  rw [sheafPushforwardCocontinuousId_hom]
  have h := ranHomEquiv_ofNatIsoLeft
    ((𝟭 C).op.ranAdjunction A) Adjunction.id (eqToIso whiskeringLeft_obj_id) f
  change _ = (𝟙 Q) ≫ (𝟙 Q) ≫ f at h
  simpa only [Category.id_comp] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of the presenting functor commutes with Ran transposition. -/
private theorem sheafPushforwardCocontinuousIso_homEquiv
    {u' : C ⥤ D} (e : u ≅ u') [u'.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Dᵒᵖ ⥤ A) (f : u.op ⋙ Q ⟶ P.obj) :
    (u.op.ranAdjunction A).homEquiv Q P.obj f ≫
      ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom =
    (u'.op.ranAdjunction A).homEquiv Q P.obj
      (((whiskeringLeft _ _ A).mapIso (NatIso.op e.symm)).inv.app Q ≫ f) := by
  rw [sheafPushforwardCocontinuousIso_hom]
  exact ranHomEquiv_ofNatIsoLeft
    (u.op.ranAdjunction A) (u'.op.ranAdjunction A)
    ((whiskeringLeft _ _ A).mapIso (NatIso.op e.symm)) f
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Two successive Ran transposes agree with the composite transpose under the specified comparison. -/
private theorem sheafPushforwardCocontinuousComp_homEquiv
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Eᵒᵖ ⥤ A) (f : (u ⋙ v).op ⋙ Q ⟶ P.obj) :
    (v.op.ranAdjunction A).homEquiv Q _ ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫
      ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom =
    ((u ⋙ v).op.ranAdjunction A).homEquiv Q P.obj f := by
  rw [sheafPushforwardCocontinuousComp_hom]
  have h := ranHomEquiv_ofNatIsoLeft
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A))
    ((u ⋙ v).op.ranAdjunction A) (whiskeringLeftObjCompIso u.op v.op).symm f
  rw [Adjunction.comp_homEquiv] at h
  change (v.op.ranAdjunction A).homEquiv Q _
    ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫ _ =
      ((u ⋙ v).op.ranAdjunction A).homEquiv Q P.obj (𝟙 _ ≫ f) at h
  simpa only [Category.id_comp] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The internal transported Kan-existence witness gives the same formula as any ambient witness.
Existence is a proposition, so this equality uses proof irrelevance without choosing a new extension. -/
private theorem sheafPushforwardCocontinuousComp'_eq
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv) [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P] :
    letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
    sheafPushforwardCocontinuousComp' (A := A) J K L u v euv =
      sheafPushforwardCocontinuousComp J K L u v ≪≫
        sheafPushforwardCocontinuousIso J L (u ⋙ v) euv := by
  rfl
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom formula for the presented composite, using exactly the Kan instance transported internally.
No pointwise Kan-existence hypothesis for the intermediate composite is required. -/
private theorem sheafPushforwardCocontinuousComp'_homEquiv
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv) [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Eᵒᵖ ⥤ A) (f : (u ⋙ v).op ⋙ Q ⟶ P.obj) :
    (v.op.ranAdjunction A).homEquiv Q _ ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫
      ((sheafPushforwardCocontinuousComp' J K L u v euv).hom.app P).hom =
    (uv.op.ranAdjunction A).homEquiv Q P.obj
      (((whiskeringLeft _ _ A).mapIso (NatIso.op euv.symm)).inv.app Q ≫ f) := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  rw [sheafPushforwardCocontinuousComp'_eq]
  change _ ≫ (((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousIso J L (u ⋙ v) euv).hom.app P).hom) = _
  rw [← Category.assoc, sheafPushforwardCocontinuousComp_homEquiv,
    sheafPushforwardCocontinuousIso_homEquiv]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Successive changes of presentation compose as the specified comparison. -/
private theorem sheafPushforwardCocontinuousIso_trans
    {u' u'' : C ⥤ D} (e : u ≅ u') (e' : u' ≅ u'')
    [u'.IsCocontinuous J K] [u''.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u''.op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousIso (A := A) J K u (e ≪≫ e') =
      sheafPushforwardCocontinuousIso J K u e ≪≫
        sheafPushforwardCocontinuousIso J K u' e' := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousIso J K u (e ≪≫ e')).hom.app P).hom =
    ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom ≫
      ((sheafPushforwardCocontinuousIso J K u' e').hom.app P).hom
  apply ranHom_ext (u.op.ranAdjunction A) (Y := P.obj)
  intro Q f
  rw [sheafPushforwardCocontinuousIso_homEquiv J K u (e ≪≫ e') P Q f,
    ← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv J K u e P Q f,
    sheafPushforwardCocontinuousIso_homEquiv J K u' e' P Q _]
  congr 1
  ext X
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The left identity comparison satisfies the unit law for cocontinuous pushforward. -/
private theorem sheafPushforwardCocontinuousComp'_id_left
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousComp' (A := A) J J K (𝟭 C) u (Functor.leftUnitor u) =
      isoWhiskerRight (sheafPushforwardCocontinuousId A J) (u.sheafPushforwardCocontinuous A J K) ≪≫
        Functor.leftUnitor _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousComp' J J K (𝟭 C) u (Functor.leftUnitor u)).hom.app P).hom =
    u.op.ran.map ((sheafPushforwardCocontinuousId A J).hom.app P).hom ≫ 𝟙 _
  apply ranHom_ext ((u.op.ranAdjunction A).comp ((𝟭 C).op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  rw [sheafPushforwardCocontinuousComp'_homEquiv, Category.comp_id,
    ← Adjunction.homEquiv_naturality_right, sheafPushforwardCocontinuousId_homEquiv]
  congr 1
  ext X
  simp
variable {B : Type u4} [Category.{v4} B]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two comparisons for three cocontinuous pushforwards agree, including the presenting associator. -/
private theorem sheafPushforwardCocontinuousComp'_assoc
    (M : GrothendieckTopology B) (w : E ⥤ B) [w.IsCocontinuous L M]
    [∀ P : Eᵒᵖ ⥤ A, w.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, (v ⋙ w).op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ (v ⋙ w)).op.HasPointwiseRightKanExtension P] :
    letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
    letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
    letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
    isoWhiskerRight (sheafPushforwardCocontinuousComp (A := A) J K L u v)
        (w.sheafPushforwardCocontinuous A L M) ≪≫
      sheafPushforwardCocontinuousComp' J L M (u ⋙ v) w (Functor.associator u v w) =
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousComp K L M v w) ≪≫
      sheafPushforwardCocontinuousComp J K M u (v ⋙ w) := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
  letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf M A).map_injective
  change w.op.ran.map ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousComp' J L M (u ⋙ v) w (Functor.associator u v w)).hom.app P).hom =
      𝟙 _ ≫ ((sheafPushforwardCocontinuousComp K L M v w).hom.app
        ((u.sheafPushforwardCocontinuous A J K).obj P)).hom ≫
          ((sheafPushforwardCocontinuousComp J K M u (v ⋙ w)).hom.app P).hom
  apply ranHom_ext
    ((w.op.ranAdjunction A).comp ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A))) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply, Category.id_comp]
  erw [← Category.assoc, ← Adjunction.homEquiv_naturality_right,
    sheafPushforwardCocontinuousComp_homEquiv J K L u v P (w.op ⋙ Q) f,
    sheafPushforwardCocontinuousComp'_homEquiv J L M (u ⋙ v) w
      (Functor.associator u v w) P Q f,
    ← Category.assoc, sheafPushforwardCocontinuousComp_homEquiv K L M v w
      ((u.sheafPushforwardCocontinuous A J K).obj P) Q
      ((u.op.ranAdjunction A).homEquiv _ P.obj f),
    sheafPushforwardCocontinuousComp_homEquiv J K M u (v ⋙ w) P Q f]
  congr 1
  ext X
  simp


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the presentation of a composite commutes with its pushforward comparison. -/
private theorem sheafPushforwardCocontinuousComp'_trans
    {uv uv' : C ⥤ E} (euv : u ⋙ v ≅ uv) (e : uv ≅ uv')
    [uv.IsCocontinuous J L] [uv'.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv'.op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousComp' (A := A) J K L u v (euv ≪≫ e) =
      sheafPushforwardCocontinuousComp' J K L u v euv ≪≫
        sheafPushforwardCocontinuousIso J L uv e := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  erw [sheafPushforwardCocontinuousComp'_eq J K L u v (euv ≪≫ e),
    sheafPushforwardCocontinuousComp'_eq J K L u v euv,
    sheafPushforwardCocontinuousIso_trans J L (u ⋙ v) euv e]
  exact (Iso.trans_assoc _ _ _).symm
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the first site functor commutes with the specified presented composition comparison. -/
private theorem sheafPushforwardCocontinuousComp'_whiskerRight
    {u' : C ⥤ D} {uv : C ⥤ E} (e : u ≅ u') (euv : u' ⋙ v ≅ uv)
    [u'.IsCocontinuous J K] [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P] :
    isoWhiskerRight (sheafPushforwardCocontinuousIso (A := A) J K u e)
        (v.sheafPushforwardCocontinuous A K L) ≪≫
      sheafPushforwardCocontinuousComp' J K L u' v euv =
    sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerRight e v ≪≫ euv) := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf L A).map_injective
  change v.op.ran.map ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousComp' J K L u' v euv).hom.app P).hom =
      ((sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerRight e v ≪≫ euv)).hom.app P).hom
  apply ranHom_ext
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  erw [← Category.assoc, ← Adjunction.homEquiv_naturality_right,
    sheafPushforwardCocontinuousIso_homEquiv J K u e P (v.op ⋙ Q) f,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u' v euv P Q _,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v (isoWhiskerRight e v ≪≫ euv) P Q f]
  congr 1
  ext X
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the second site functor commutes with the specified presented composition comparison. -/
private theorem sheafPushforwardCocontinuousComp'_whiskerLeft
    {v' : D ⥤ E} {uv : C ⥤ E} (e : v ≅ v') (euv : u ⋙ v' ≅ uv)
    [v'.IsCocontinuous K L] [uv.IsCocontinuous J L]
    [∀ P : Dᵒᵖ ⥤ A, v'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P] :
    isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousIso K L v e) ≪≫
      sheafPushforwardCocontinuousComp' J K L u v' euv =
    sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerLeft u e ≪≫ euv) := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf L A).map_injective
  change ((sheafPushforwardCocontinuousIso K L v e).hom.app
    ((u.sheafPushforwardCocontinuous A J K).obj P)).hom ≫
    ((sheafPushforwardCocontinuousComp' J K L u v' euv).hom.app P).hom =
      ((sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerLeft u e ≪≫ euv)).hom.app P).hom
  apply ranHom_ext
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  erw [← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv K L v e
    ((u.sheafPushforwardCocontinuous A J K).obj P) Q ((u.op.ranAdjunction A).homEquiv _ P.obj f),
    ← Adjunction.homEquiv_naturality_left,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v' euv P Q _,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v (isoWhiskerLeft u e ≪≫ euv) P Q f]
  congr 1
  ext X
  simp


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Associativity for arbitrary presented composites whose site-functor comparisons commute.
All intermediate Kan witnesses are transported from the displayed presentations. -/
private theorem sheafPushforwardCocontinuousComp'_assoc_presented
    (M : GrothendieckTopology B) (w : E ⥤ B) [w.IsCocontinuous L M]
    [∀ P : Eᵒᵖ ⥤ A, w.op.HasPointwiseRightKanExtension P]
    {uv : C ⥤ E} {vw : D ⥤ B} {uvw : C ⥤ B}
    [uv.IsCocontinuous J L] [vw.IsCocontinuous K M] [uvw.IsCocontinuous J M]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, vw.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uvw.op.HasPointwiseRightKanExtension P]
    (euv : u ⋙ v ≅ uv) (evw : v ⋙ w ≅ vw)
    (eleft : uv ⋙ w ≅ uvw) (eright : u ⋙ vw ≅ uvw)
    (h : isoWhiskerRight euv w ≪≫ eleft =
      Functor.associator u v w ≪≫ isoWhiskerLeft u evw ≪≫ eright) :
    isoWhiskerRight (sheafPushforwardCocontinuousComp' (A := A) J K L u v euv)
        (w.sheafPushforwardCocontinuous A L M) ≪≫
      sheafPushforwardCocontinuousComp' J L M uv w eleft =
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousComp' K L M v w evw) ≪≫
      sheafPushforwardCocontinuousComp' J K M u vw eright := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
  letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  letI : ∀ P : Dᵒᵖ ⥤ A, (v ⋙ w).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op evw) (Iso.refl P)
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ (v ⋙ w)).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso
      (NatIso.op (isoWhiskerLeft u evw ≪≫ eright)) (Iso.refl P)
  have hw := sheafPushforwardCocontinuousComp'_whiskerLeft (A := A)
    J K M u (v ⋙ w) evw eright
  rw [sheafPushforwardCocontinuousComp'_eq J K M u (v ⋙ w)
    (isoWhiskerLeft u evw ≪≫ eright)] at hw
  rw [sheafPushforwardCocontinuousComp'_eq J K L u v euv,
    isoWhiskerRight_trans, Iso.trans_assoc,
    sheafPushforwardCocontinuousComp'_whiskerRight J L M (u ⋙ v) w euv eleft, h,
    sheafPushforwardCocontinuousComp'_trans J L M (u ⋙ v) w
      (Functor.associator u v w) (isoWhiskerLeft u evw ≪≫ eright),
    ← Iso.trans_assoc, sheafPushforwardCocontinuousComp'_assoc J K L u v M w,
    sheafPushforwardCocontinuousComp'_eq K L M v w evw, isoWhiskerLeft_trans]
  simp only [Iso.trans_assoc]
  rw [← hw]

section SheafificationMate
variable [HasWeakSheafify J (Type t)]
variable [∀ P : Cᵒᵖ ⥤ Type t, u.op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cocontinuous sheaf adjunction transposes by sheafification followed by the Ran adjunction. -/
private theorem sheafPullbackCocontinuousAdjunction_homEquiv_hom
    (P : Sheaf K (Type t)) (Q : Sheaf J (Type t))
    (f : (u.sheafPullbackCocontinuous (Type t) J K).obj P ⟶ Q) :
    ((u.sheafPullbackCocontinuousAdjunction J K).homEquiv P Q f).hom =
      (u.op.ranAdjunction (Type t)).homEquiv P.obj Q.obj
        ((sheafificationAdjunction J (Type t)).homEquiv (u.op ⋙ P.obj) Q f) := by
  erw [sheafPullbackCocontinuousAdjunction,
    Adjunction.restrictFullyFaithful_homEquiv_apply]
  change (sheafToPresheaf K (Type t)).map
    ((fullyFaithfulSheafToPresheaf K (Type t)).preimage _) = _
  erw [Functor.FullyFaithful.map_preimage]
  dsimp
  simp only [Functor.map_id, Category.id_comp]
  change (u.op.ranAdjunction (Type t)).unit.app P.obj ≫
    u.op.ran.map (toSheafify J (u.op ⋙ P.obj)) ≫ u.op.ran.map f.hom =
      (u.op.ranAdjunction (Type t)).unit.app P.obj ≫
        u.op.ran.map (toSheafify J (u.op ⋙ P.obj) ≫ f.hom)
  simp only [Functor.map_comp]

variable (g : C ⥤ C) [g.IsCocontinuous J J]
variable [∀ P : Cᵒᵖ ⥤ Type t, g.op.HasPointwiseRightKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ Type t, (𝟭 C).op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified Ran identity comparison is the mate of the sheafification identity comparison.
The right side is the inverse sheafification comparison followed by the given morphism. -/
private theorem sheafPushforwardCocontinuousId_sheafification_homEquiv
    (e : g ≅ 𝟭 C) (P Q : Sheaf J (Type t))
    (f : (g.sheafPullbackCocontinuous (Type t) J J).obj P ⟶ Q) :
    (g.sheafPullbackCocontinuousAdjunction J J).homEquiv P Q f ≫
      (sheafPushforwardCocontinuousIso J J g e ≪≫
        sheafPushforwardCocontinuousId (Type t) J).hom.app Q =
    (sheafificationIso P).hom ≫ (presheafToSheaf J (Type t)).map
      (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫ f := by
  apply (sheafToPresheaf J (Type t)).map_injective
  change ((g.sheafPullbackCocontinuousAdjunction J J).homEquiv P Q f).hom ≫
    (((sheafPushforwardCocontinuousIso J J g e).hom.app Q).hom ≫
      ((sheafPushforwardCocontinuousId (Type t) J).hom.app Q).hom) = _
  erw [sheafPullbackCocontinuousAdjunction_homEquiv_hom]
  erw [← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv J J g e Q P.obj _,
    sheafPushforwardCocontinuousId_homEquiv J Q P.obj _]
  change _ ≫ ((sheafificationAdjunction J (Type t)).homEquiv _ Q f) =
    (sheafificationIso P).hom.hom ≫
      ((presheafToSheaf J (Type t)).map _).hom ≫ f.hom
  erw [Adjunction.homEquiv_unit]
  simp only [sheafificationIso_hom_hom, isoSheafify_hom]
  change (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫
    toSheafify J (g.op ⋙ P.obj) ≫ f.hom =
      toSheafify J P.obj ≫ sheafifyMap J
        (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫ f.hom
  exact toSheafify_naturality_assoc J _ f.hom
end SheafificationMate

end IsAugmentation.ComparisonCoherence

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)

namespace IsAugmentation

/-- The common composite `u_n = u0 ∘ u_φ` is cocontinuous. -/
instance stageFunctor_isCocontinuous [K.IsSite] [IsFiberwiseSite F J]
    [IsAugmentation F J K u0] (n : SimplexCategory) :
    (stageFunctor F u0 n).IsCocontinuous
      (J (op n)).toGrothendieck K.toGrothendieck := by
  letI : u0.IsCocontinuous (J (op ⦋0⦌)).toGrothendieck K.toGrothendieck :=
    Functor.Precoverage.IsCocontinuous.toCocontinuousOfCoverBasis
      (fun h ↦ (Precoverage.IsSite.mem_toGrothendieck_iff K).mp h)
  exact isCocontinuous_comp
    (F.map (SimplexCategory.const ⦋0⦌ n 0).op).toFunctor u0
    (J (op n)).toGrothendieck (J (op ⦋0⦌)).toGrothendieck

end IsAugmentation

variable [K.IsSite]
variable [∀ n, (J n).IsSite]
variable [HasWeakSheafify K.toGrothendieck (Type w)]
variable [HasSheafify K.toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ (n : SimplexCategory) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    (IsAugmentation.stageFunctor F u0 n).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck (Type w))]
variable [h_fiberwise : IsFiberwiseSite F J]
variable [h_aug : IsAugmentation F J K u0]
include h_fiberwise
include h_aug


namespace IsAugmentation

/-- Identification `u_φ ⋙ u_m ≅ u_n` of presenting functors along a simplex operator. -/
def stageFunctor_compIso {m n : SimplexCategory} (φ : m ⟶ n) :
    (F.map φ.op).toFunctor ⋙ stageFunctor F u0 m ≅
      stageFunctor F u0 n :=
  (Functor.associator (F.map φ.op).toFunctor
      ((F.map (SimplexCategory.const ⦋0⦌ m 0).op).toFunctor) u0).symm ≪≫
    NatIso.hcomp (map_comp_toFunctor F (SimplexCategory.const ⦋0⦌ m 0) φ) (Iso.refl u0) ≪≫
    eqToIso (h_aug.map_eq (SimplexCategory.const ⦋0⦌ m 0 ≫ φ)
      (SimplexCategory.const ⦋0⦌ n 0))

section PresentingCoherence

omit h_fiberwise [K.IsSite] [∀ n, (J n).IsSite]
  [HasWeakSheafify K.toGrothendieck (Type w)]
  [HasSheafify K.toGrothendieck (Type w)]
  [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
  [HasWeakSheafify (topology F J) (Type w)]
  [∀ (n : SimplexCategory) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    (stageFunctor F u0 n).op.HasPointwiseRightKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
  [HasEqualizers (Sheaf K.toGrothendieck (Type w))]

omit h_aug in
private theorem cat_eq_iso {C D : Cat.{v, u}} {f g : C ⟶ D} (h : f = g) :
    Cat.Hom.toNatIso (eqToIso h) = eqToIso (congrArg Cat.Hom.toFunctor h) := by
  subst h
  rfl
omit h_aug in
private theorem cat_eq_iso_symm {C D : Cat.{v, u}} {f g : C ⟶ D} (h : f = g) :
    Cat.Hom.toNatIso (eqToIso h).symm = eqToIso (congrArg Cat.Hom.toFunctor h.symm) := by
  subst h
  rfl

omit h_aug in
private theorem hcomp_eq_iso {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] {f g : C ⥤ D} (h : f = g) (k : D ⥤ E) :
    NatIso.hcomp (eqToIso h) (Iso.refl k) =
      eqToIso (congrArg (fun f ↦ f ⋙ k) h) := by
  subst h
  ext X
  simp
/-- The augmentation gives an equality of the presenting composite functors. -/
theorem stageFunctor_comp_eq {m n : SimplexCategory} (φ : m ⟶ n) :
    (F.map φ.op).toFunctor ⋙ stageFunctor F u0 m = stageFunctor F u0 n := by
  unfold stageFunctor
  change ((F.map φ.op).toFunctor ⋙ (F.map (SimplexCategory.const ⦋0⦌ m 0).op).toFunctor) ⋙ u0 = _
  rw [← Cat.Hom.comp_toFunctor, ← F.map_comp]
  exact h_aug.map_eq _ _
omit h_aug in
private theorem whiskerRight_eq_iso {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] {f g : C ⥤ D} (h : f = g) (k : D ⥤ E) :
    Functor.isoWhiskerRight (eqToIso h) k =
      eqToIso (congrArg (fun f ↦ f ⋙ k) h) := by
  subst h
  ext X
  simp

omit h_aug in
private theorem whiskerLeft_eq_iso {C D E : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] (f : C ⥤ D) {g h : D ⥤ E} (e : g = h) :
    Functor.isoWhiskerLeft f (eqToIso e) = eqToIso (congrArg (fun g ↦ f ⋙ g) e) := by
  subst e
  rfl

omit h_aug in
private theorem associator_eq_iso {C D E T : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} E] [Category.{v} T] (f : C ⥤ D) (g : D ⥤ E) (h : E ⥤ T) :
    Functor.associator f g h = eqToIso (Functor.assoc f g h) := by
  rfl

omit h_aug in
private theorem eq_iso_symm {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    (eqToIso h).symm = eqToIso h.symm := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed comparison is the isomorphism induced by the augmentation equality. -/
theorem stageFunctor_compIso_eqToIso {m n : SimplexCategory} (φ : m ⟶ n) :
    stageFunctor_compIso F J K u0 φ = eqToIso (stageFunctor_comp_eq F J K u0 φ) := by
  unfold stageFunctor_compIso map_comp_toFunctor
  rw [cat_eq_iso_symm, hcomp_eq_iso, associator_eq_iso]
  rw [eq_iso_symm, eqToIso_trans, eqToIso_trans]
set_option backward.isDefEq.respectTransparency false in
/-- The presenting comparison at an identity is the specified identity comparison. -/
theorem stageFunctor_compIso_id (n : SimplexCategory) :
    stageFunctor_compIso F J K u0 (𝟙 n) =
      Functor.isoWhiskerRight
        (Cat.Hom.toNatIso (eqToIso (F.map_id (op n))) ≪≫ eqToIso Cat.Hom.id_toFunctor)
        (stageFunctor F u0 n) ≪≫ Functor.leftUnitor (stageFunctor F u0 n) := by
  rw [stageFunctor_compIso_eqToIso, cat_eq_iso, eqToIso_trans, whiskerRight_eq_iso]
  change eqToIso _ = eqToIso _ ≪≫ eqToIso (Functor.id_comp (stageFunctor F u0 n))
  rw [eqToIso_trans]
set_option backward.isDefEq.respectTransparency false in
/-- The presenting comparisons respect composition of simplex operators. -/
theorem stageFunctor_compIso_comp {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    Functor.isoWhiskerRight (map_comp_toFunctor F ψ φ) (stageFunctor F u0 l) ≪≫
        stageFunctor_compIso F J K u0 (ψ ≫ φ) =
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (F.map φ.op).toFunctor (stageFunctor_compIso F J K u0 ψ) ≪≫
        stageFunctor_compIso F J K u0 φ := by
  rw [stageFunctor_compIso_eqToIso, stageFunctor_compIso_eqToIso, stageFunctor_compIso_eqToIso]
  unfold map_comp_toFunctor
  rw [cat_eq_iso_symm, whiskerRight_eq_iso, whiskerLeft_eq_iso, associator_eq_iso,
    eqToIso_trans, eqToIso_trans, eqToIso_trans]

end PresentingCoherence

/-- The morphism of topoi `a_n : Sh(C_n) ⟶ Sh(D)` presented by the common
composite `u_n`. -/
def stageTopos (n : SimplexCategory) :
    MorphismOfTopoiIn K.toGrothendieck (J (op n)).toGrothendieck :=
  (stageFunctor F u0 n).morphismOfTopoiInOfCocontinuous
    (J (op n)).toGrothendieck K.toGrothendieck

/-- Inverse image of `a_n` is cocontinuous sheaf pullback along `u_n`. -/
theorem stageTopos_inverseImage (n : SimplexCategory) :
    (stageTopos F J K u0 n)⁻¹ =
      (stageFunctor F u0 n).sheafPullbackCocontinuous (Type w)
        (J (op n)).toGrothendieck K.toGrothendieck :=
  rfl

/-- Direct image of `a_n` is cocontinuous sheaf pushforward along `u_n`. -/
theorem stageTopos_pushforward (n : SimplexCategory) :
    (stageTopos F J K u0 n).pushforward =
      (stageFunctor F u0 n).sheafPushforwardCocontinuous (Type w)
        (J (op n)).toGrothendieck K.toGrothendieck :=
  rfl

/-- Inverse-image form of `a_m ∘ f_φ = a_n`. -/
def stageTopos_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageTopos F J K u0 m)⁻¹ ⋙ (Grothendieck.toposMap F J φ)⁻¹ ≅
      (stageTopos F J K u0 n)⁻¹ :=
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
        ((stageFunctor F u0 m).sheafPullbackCocontinuousAdjunction
          (J (op m)).toGrothendieck K.toGrothendieck)
        ((F.map φ.op).toFunctor.sheafPullbackCocontinuousAdjunction
          (J (op n)).toGrothendieck (J (op m)).toGrothendieck)).ofNatIsoRight
      (Functor.sheafPushforwardCocontinuousComp'
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck K.toGrothendieck
        (F.map φ.op).toFunctor (stageFunctor F u0 m)
        (stageFunctor_compIso F J K u0 φ)))
    ((stageFunctor F u0 n).sheafPullbackCocontinuousAdjunction
      (J (op n)).toGrothendieck K.toGrothendieck)

/-- Direct-image mate of `a_m ∘ f_φ = a_n`. -/
def stageTopos_pushforward_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (Grothendieck.toposMap F J φ).pushforward ⋙ (stageTopos F J K u0 m).pushforward ≅
      (stageTopos F J K u0 n).pushforward :=
  MorphismOfTopoiIn.pushforwardIsoOfInverseImageIso
    (MorphismOfTopoiIn.comp (stageTopos F J K u0 m) (Grothendieck.toposMap F J φ))
    (stageTopos F J K u0 n)
    (stageTopos_comp F J K u0 φ)

set_option backward.isDefEq.respectTransparency false in
omit h_fiberwise h_aug in
/-- The uniqueness comparison of right adjoints intertwines their Hom equivalences. -/
private theorem homEquiv_rightAdjointUniq_comp
    {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {L : C₁ ⥤ C₂} {R₁ R₂ : C₂ ⥤ C₁}
    (a₁ : L ⊣ R₁) (a₂ : L ⊣ R₂) {X : C₁} {Y : C₂} (f : L.obj X ⟶ Y) :
    a₁.homEquiv X Y f ≫ (Adjunction.rightAdjointUniq a₁ a₂).hom.app Y =
      a₂.homEquiv X Y f := by
  rw [Adjunction.homEquiv_unit, Category.assoc,
    (Adjunction.rightAdjointUniq a₁ a₂).hom.naturality,
    ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
omit [∀ n, (J n).IsSite]
  [HasWeakSheafify K.toGrothendieck (Type w)]
  [HasSheafify K.toGrothendieck (Type w)]
  [HasWeakSheafify (topology F J) (Type w)]
  [HasEqualizers (Sheaf K.toGrothendieck (Type w))] in
/-- Transposition along a stage composite agrees with the direct-image mate. -/
private theorem stageTopos_homEquiv_comp {m n : SimplexCategory} (φ : m ⟶ n)
    (H : Sheaf K.toGrothendieck (Type w)) (N : Sheaf (J (op n)).toGrothendieck (Type w))
    (ξ : (Grothendieck.toposMap F J φ)⁻¹.obj ((stageTopos F J K u0 m)⁻¹.obj H) ⟶ N) :
    (stageTopos F J K u0 m).adjunction.homEquiv _ _
        ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _ ξ) ≫
        (stageTopos_pushforward_comp F J K u0 φ).hom.app N =
      (stageTopos F J K u0 n).adjunction.homEquiv _ _
        ((stageTopos_comp F J K u0 φ).inv.app H ≫ ξ) := by
  have h := homEquiv_rightAdjointUniq_comp
    (((stageTopos F J K u0 m).adjunction.comp
      (Grothendieck.toposMap F J φ).adjunction).ofNatIsoLeft
      (stageTopos_comp F J K u0 φ))
    (stageTopos F J K u0 n).adjunction
    ((stageTopos_comp F J K u0 φ).inv.app H ≫ ξ)
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply,
    Iso.hom_inv_id_app_assoc, Adjunction.comp_homEquiv] at h
  exact h

section StageTransposeCoherence

omit [∀ n, (J n).IsSite]
  [HasWeakSheafify K.toGrothendieck (Type w)]
  [HasSheafify K.toGrothendieck (Type w)]
  [HasWeakSheafify (topology F J) (Type w)]
  [HasEqualizers (Sheaf K.toGrothendieck (Type w))]

set_option backward.isDefEq.respectTransparency false in
omit h_fiberwise h_aug in
/-- The uniqueness comparison of left adjoints intertwines their Hom equivalences. -/
private theorem homEquiv_leftAdjointUniq_comp
    {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {L₁ L₂ : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    (a₁ : L₁ ⊣ R) (a₂ : L₂ ⊣ R) {X : C₁} {Y : C₂} (f : L₂.obj X ⟶ Y) :
    a₁.homEquiv X Y ((Adjunction.leftAdjointUniq a₁ a₂).hom.app X ≫ f) =
      a₂.homEquiv X Y f := by
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
/-- Transposition along the prescribed presenting pushforward comparison. -/
theorem stageTopos_homEquiv_presenting_comp {m n : SimplexCategory} (φ : m ⟶ n)
    (H : Sheaf K.toGrothendieck (Type w)) (N : Sheaf (J (op n)).toGrothendieck (Type w))
    (ξ : (stageTopos F J K u0 n)⁻¹.obj H ⟶ N) :
    (stageTopos F J K u0 m).adjunction.homEquiv _ _
        ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
          ((stageTopos_comp F J K u0 φ).hom.app H ≫ ξ)) ≫
      (Functor.sheafPushforwardCocontinuousComp'
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck K.toGrothendieck
        (F.map φ.op).toFunctor (stageFunctor F u0 m)
        (stageFunctor_compIso F J K u0 φ)).hom.app N =
      (stageTopos F J K u0 n).adjunction.homEquiv _ _ ξ := by
  have h := homEquiv_leftAdjointUniq_comp
    (((stageTopos F J K u0 m).adjunction.comp
      (Grothendieck.toposMap F J φ).adjunction).ofNatIsoRight
        (Functor.sheafPushforwardCocontinuousComp'
          (J (op n)).toGrothendieck (J (op m)).toGrothendieck K.toGrothendieck
          (F.map φ.op).toFunctor (stageFunctor F u0 m)
          (stageFunctor_compIso F J K u0 φ)))
    (stageTopos F J K u0 n).adjunction ξ
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image mate is exactly the prescribed cocontinuous composition comparison. -/
theorem stageTopos_pushforward_comp_eq {m n : SimplexCategory} (φ : m ⟶ n) :
    stageTopos_pushforward_comp F J K u0 φ =
      Functor.sheafPushforwardCocontinuousComp'
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck K.toGrothendieck
        (F.map φ.op).toFunctor (stageFunctor F u0 m)
        (stageFunctor_compIso F J K u0 φ) := by
  apply Iso.ext
  apply NatTrans.ext
  funext N
  let H := (stageTopos F J K u0 m).pushforward.obj
    ((Grothendieck.toposMap F J φ).pushforward.obj N)
  let ξ := ((Grothendieck.toposMap F J φ).adjunction.homEquiv
      ((stageTopos F J K u0 m)⁻¹.obj H) N).symm
    (((stageTopos F J K u0 m).adjunction.homEquiv
      H ((Grothendieck.toposMap F J φ).pushforward.obj N)).symm (𝟙 H))
  have h₁ := stageTopos_homEquiv_comp F J K u0 φ H N ξ
  have h₂ := stageTopos_homEquiv_presenting_comp F J K u0 φ H N
    ((stageTopos_comp F J K u0 φ).inv.app H ≫ ξ)
  rw [Iso.hom_inv_id_app_assoc] at h₂
  have ht : (stageTopos F J K u0 m).adjunction.homEquiv _ _
      ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _ ξ) = 𝟙 H := by
    dsimp only [ξ]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [ht, Category.id_comp] at h₁ h₂
  exact h₁.trans h₂.symm

set_option backward.isDefEq.respectTransparency false in
/-- Transposition through the specified stage inverse-image and direct-image comparisons. -/
theorem stageTopos_comp_homEquiv {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck (Type w)) (N : Sheaf (J (op n)).toGrothendieck (Type w))
    (ξ : (stageTopos F J K u0 n)⁻¹.obj G ⟶ N) :
    (stageTopos F J K u0 m).adjunction.homEquiv _ _
        ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
          ((stageTopos_comp F J K u0 φ).hom.app G ≫ ξ)) ≫
      (stageTopos_pushforward_comp F J K u0 φ).hom.app N =
    (stageTopos F J K u0 n).adjunction.homEquiv _ _ ξ := by
  rw [stageTopos_pushforward_comp_eq]
  exact stageTopos_homEquiv_presenting_comp F J K u0 φ G N ξ

set_option backward.isDefEq.respectTransparency false in
private theorem stageTopos_comp_homEquiv_hom {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf K.toGrothendieck (Type w)) :
    (stageTopos F J K u0 m).adjunction.homEquiv _ _
        ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
          ((stageTopos_comp F J K u0 φ).hom.app G)) ≫
      (stageTopos_pushforward_comp F J K u0 φ).hom.app ((stageTopos F J K u0 n)⁻¹.obj G) =
    (stageTopos F J K u0 n).adjunction.homEquiv _ _ (𝟙 ((stageTopos F J K u0 n)⁻¹.obj G)) := by
  have h := stageTopos_comp_homEquiv F J K u0 φ G ((stageTopos F J K u0 n)⁻¹.obj G) (𝟙 _)
  erw [Category.comp_id] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit h_aug in
/-- The specified inverse-image identity and its right-adjoint mate intertwine transposition. -/
private theorem toposMap_inverseImage_id_homEquiv (n : SimplexCategory)
    (P Q : Sheaf (J (op n)).toGrothendieck (Type w))
    (f : (toposMap F J (𝟙 n)).inverseImage.obj P ⟶ Q) :
    (toposMap F J (𝟙 n)).adjunction.homEquiv P Q f ≫
      (toposMap_pushforward_id F J n).hom.app Q =
    (toposMap_inverseImage_id F J n).inv.app P ≫ f := by
  have h := ComparisonCoherence.ranHomEquiv_ofNatIsoLeft
    (toposMap F J (𝟙 n)).adjunction Adjunction.id (toposMap_inverseImage_id F J n) f
  change _ = 𝟙 P ≫ (toposMap_inverseImage_id F J n).inv.app P ≫ f at h
  simpa only [toposMap_pushforward_id, Functor.id_obj, Category.id_comp] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit h_aug in
/-- The right-adjoint mate of the sheafification identity is the specified cocontinuous Ran comparison.
The identity Kan witness is transported from the given stage functor, using its canonical identity presentation. -/
private theorem toposMap_pushforward_id_eq_cocontinuous (n : SimplexCategory) :
    let e := Cat.Hom.toNatIso (eqToIso (F.map_id (op n))) ≪≫ eqToIso Cat.Hom.id_toFunctor
    letI : ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
        (𝟭 (F.obj (op n))).op.HasPointwiseRightKanExtension P :=
      fun P => Functor.HasPointwiseRightKanExtension.of_iso (NatIso.op e.symm) (Iso.refl P)
    toposMap_pushforward_id F J n =
      Functor.sheafPushforwardCocontinuousIso (J (op n)).toGrothendieck
        (J (op n)).toGrothendieck (F.map (𝟙 n).op).toFunctor e ≪≫
      Functor.sheafPushforwardCocontinuousId (Type w) (J (op n)).toGrothendieck := by
  let e := Cat.Hom.toNatIso (eqToIso (F.map_id (op n))) ≪≫ eqToIso Cat.Hom.id_toFunctor
  letI : ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
      (𝟭 (F.obj (op n))).op.HasPointwiseRightKanExtension P :=
    fun P => Functor.HasPointwiseRightKanExtension.of_iso (NatIso.op e.symm) (Iso.refl P)
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply ComparisonCoherence.ranHom_ext (toposMap F J (𝟙 n)).adjunction (Y := Q)
  intro P f
  refine (toposMap_inverseImage_id_homEquiv F J n P Q f).trans ?_
  have k := ComparisonCoherence.sheafPushforwardCocontinuousId_sheafification_homEquiv
    (J (op n)).toGrothendieck (F.map (𝟙 n).op).toFunctor e P Q f
  simpa [toposMap_inverseImage_id, Functor.whiskeringLeftObjIdIso,
    toposMap, Functor.morphismOfTopoiInOfCocontinuous_spec, Functor.id_comp, e,
    Functor.map_id, Category.id_comp, Category.assoc] using k.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The stage direct-image comparison at an identity is the specified identity comparison. -/
theorem stageTopos_pushforward_comp_id (n : SimplexCategory) :
    stageTopos_pushforward_comp F J K u0 (𝟙 n) =
      Functor.isoWhiskerRight (Grothendieck.toposMap_pushforward_id F J n)
          (stageTopos F J K u0 n).pushforward ≪≫
        Functor.leftUnitor (stageTopos F J K u0 n).pushforward := by
  let e := Cat.Hom.toNatIso (eqToIso (F.map_id (op n))) ≪≫ eqToIso Cat.Hom.id_toFunctor
  letI : ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
      (𝟭 (F.obj (op n))).op.HasPointwiseRightKanExtension P :=
    fun P ↦ Functor.HasPointwiseRightKanExtension.of_iso (NatIso.op e.symm) (Iso.refl P)
  rw [stageTopos_pushforward_comp_eq, stageFunctor_compIso_id,
    ← ComparisonCoherence.sheafPushforwardCocontinuousComp'_whiskerRight,
    ComparisonCoherence.sheafPushforwardCocontinuousComp'_id_left,
    toposMap_pushforward_id_eq_cocontinuous,
    Functor.isoWhiskerRight_trans, Iso.trans_assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two specified stage direct-image comparisons for a composite agree. -/
theorem stageTopos_pushforward_comp_comp {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    Functor.isoWhiskerRight (Grothendieck.toposMap_pushforward_comp F J ψ φ)
        (stageTopos F J K u0 l).pushforward ≪≫
      stageTopos_pushforward_comp F J K u0 (ψ ≫ φ) =
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Grothendieck.toposMap F J φ).pushforward
        (stageTopos_pushforward_comp F J K u0 ψ) ≪≫
      stageTopos_pushforward_comp F J K u0 φ := by
  rw [stageTopos_pushforward_comp_eq, stageTopos_pushforward_comp_eq,
    stageTopos_pushforward_comp_eq]
  exact ComparisonCoherence.sheafPushforwardCocontinuousComp'_assoc_presented
    (J (op n)).toGrothendieck (J (op m)).toGrothendieck (J (op l)).toGrothendieck
    (F.map φ.op).toFunctor (F.map ψ.op).toFunctor K.toGrothendieck
    (stageFunctor F u0 l) (map_comp_toFunctor F ψ φ)
    (stageFunctor_compIso F J K u0 ψ) (stageFunctor_compIso F J K u0 (ψ ≫ φ))
    (stageFunctor_compIso F J K u0 φ) (stageFunctor_compIso_comp F J K u0 ψ φ)

set_option backward.isDefEq.respectTransparency false in
omit h_aug [K.IsSite]
  [∀ (n : SimplexCategory) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    (stageFunctor F u0 n).op.HasPointwiseRightKanExtension P] in
/-- Transposition through the specified simplex-composition comparisons. -/
private theorem toposMap_comp_homEquiv {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n)
    (P : Sheaf (J (op l)).toGrothendieck (Type w))
    (N : Sheaf (J (op n)).toGrothendieck (Type w))
    (ξ : (Grothendieck.toposMap F J (ψ ≫ φ))⁻¹.obj P ⟶ N) :
    (Grothendieck.toposMap F J ψ).adjunction.homEquiv _ _
        ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
          ((Grothendieck.toposMap_inverseImage_comp F J ψ φ).hom.app P ≫ ξ)) ≫
      (Grothendieck.toposMap_pushforward_comp F J ψ φ).hom.app N =
    (Grothendieck.toposMap F J (ψ ≫ φ)).adjunction.homEquiv _ _ ξ := by
  have h := homEquiv_leftAdjointUniq_comp
    (((Grothendieck.toposMap F J ψ).adjunction.comp
      (Grothendieck.toposMap F J φ).adjunction).ofNatIsoRight
      (Grothendieck.toposMap_pushforward_comp F J ψ φ))
    (Grothendieck.toposMap F J (ψ ≫ φ)).adjunction ξ
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At an identity, the stage inverse-image comparison uses the specified sheafification identity. -/
theorem stageTopos_comp_id_hom_app (G : Sheaf K.toGrothendieck (Type w)) (n : SimplexCategory) :
    (stageTopos_comp F J K u0 (𝟙 n)).hom.app G =
      (Grothendieck.toposMap_inverseImage_id F J n).hom.app ((stageTopos F J K u0 n)⁻¹.obj G) := by
  let P := (stageTopos F J K u0 n)⁻¹.obj G
  have hc : (stageTopos_pushforward_comp F J K u0 (𝟙 n)).hom.app P =
      (stageTopos F J K u0 n).pushforward.map
        ((Grothendieck.toposMap_pushforward_id F J n).hom.app P) := by
    have hc := congrArg (fun e ↦ e.hom.app P) (stageTopos_pushforward_comp_id F J K u0 n)
    change _ = (stageTopos F J K u0 n).pushforward.map
      ((Grothendieck.toposMap_pushforward_id F J n).hom.app P) ≫ 𝟙 _ at hc
    simpa only [Category.comp_id] using hc
  have h := stageTopos_comp_homEquiv F J K u0 (𝟙 n) G P (𝟙 P)
  rw [hc, Category.comp_id] at h
  rw [← Adjunction.homEquiv_naturality_right] at h
  have ht := (stageTopos F J K u0 n).adjunction.homEquiv _ _ |>.injective h
  rw [toposMap_inverseImage_id_homEquiv] at ht
  apply (cancel_epi ((Grothendieck.toposMap_inverseImage_id F J n).inv.app P)).mp
  exact ht.trans (Iso.inv_hom_id_app (Grothendieck.toposMap_inverseImage_id F J n) P).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The stage inverse-image comparisons commute with the specified simplex-composition comparison. -/
theorem stageTopos_comp_comp_hom_app (G : Sheaf K.toGrothendieck (Type w))
    {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    (Grothendieck.toposMap_inverseImage_comp F J ψ φ).hom.app
        ((stageTopos F J K u0 l)⁻¹.obj G) ≫
      (stageTopos_comp F J K u0 (ψ ≫ φ)).hom.app G =
    (Grothendieck.toposMap F J φ)⁻¹.map ((stageTopos_comp F J K u0 ψ).hom.app G) ≫
      (stageTopos_comp F J K u0 φ).hom.app G := by
  let N := (stageTopos F J K u0 n)⁻¹.obj G
  let E := ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ N).trans
    (((Grothendieck.toposMap F J ψ).adjunction.homEquiv _ _).trans
      ((stageTopos F J K u0 l).adjunction.homEquiv G _))
  apply E.injective
  apply (cancel_mono ((stageTopos_pushforward_comp F J K u0 ψ).hom.app
      ((Grothendieck.toposMap F J φ).pushforward.obj N) ≫
    (stageTopos_pushforward_comp F J K u0 φ).hom.app N)).mp
  dsimp only [E, Equiv.trans_apply]
  have hc : (stageTopos F J K u0 l).pushforward.map
        ((Grothendieck.toposMap_pushforward_comp F J ψ φ).hom.app N) ≫
      (stageTopos_pushforward_comp F J K u0 (ψ ≫ φ)).hom.app N =
    (stageTopos_pushforward_comp F J K u0 ψ).hom.app
        ((Grothendieck.toposMap F J φ).pushforward.obj N) ≫
      (stageTopos_pushforward_comp F J K u0 φ).hom.app N := by
    have hc := congrArg (fun e ↦ e.hom.app N) (stageTopos_pushforward_comp_comp F J K u0 ψ φ)
    change (stageTopos F J K u0 l).pushforward.map
        ((Grothendieck.toposMap_pushforward_comp F J ψ φ).hom.app N) ≫
      (stageTopos_pushforward_comp F J K u0 (ψ ≫ φ)).hom.app N =
      𝟙 _ ≫ (stageTopos_pushforward_comp F J K u0 ψ).hom.app
      ((Grothendieck.toposMap F J φ).pushforward.obj N) ≫
        (stageTopos_pushforward_comp F J K u0 φ).hom.app N at hc
    simpa only [Category.id_comp] using hc
  calc
    _ = ((stageTopos F J K u0 l).adjunction.homEquiv _ _
          ((Grothendieck.toposMap F J ψ).adjunction.homEquiv _ _
            ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
              ((Grothendieck.toposMap_inverseImage_comp F J ψ φ).hom.app
                  ((stageTopos F J K u0 l)⁻¹.obj G) ≫
                (stageTopos_comp F J K u0 (ψ ≫ φ)).hom.app G))) ≫
        (stageTopos F J K u0 l).pushforward.map
          ((Grothendieck.toposMap_pushforward_comp F J ψ φ).hom.app N)) ≫
        (stageTopos_pushforward_comp F J K u0 (ψ ≫ φ)).hom.app N := by
      rw [Category.assoc, hc]
    _ = (stageTopos F J K u0 l).adjunction.homEquiv _ _
          ((Grothendieck.toposMap F J (ψ ≫ φ)).adjunction.homEquiv _ _
            ((stageTopos_comp F J K u0 (ψ ≫ φ)).hom.app G)) ≫
        (stageTopos_pushforward_comp F J K u0 (ψ ≫ φ)).hom.app N := by
      rw [← Adjunction.homEquiv_naturality_right, toposMap_comp_homEquiv F J]
    _ = (stageTopos F J K u0 n).adjunction.homEquiv G N (𝟙 N) := by
      exact stageTopos_comp_homEquiv_hom F J K u0 (ψ ≫ φ) G
    _ = _ := by
      rw [Adjunction.homEquiv_naturality_left, ← Category.assoc,
        stageTopos_comp_homEquiv F J K u0 ψ]
      exact (stageTopos_comp_homEquiv_hom F J K u0 φ G).symm

end StageTransposeCoherence

/-- Pushforward-form transition of the inverse-image sheaf system at a simplex operator. -/
private def inverseImageSystemMap (G : Sheaf K.toGrothendieck (Type w))
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageTopos F J K u0 m)⁻¹.obj G ⟶
      (Grothendieck.toposMap F J φ).pushforward.obj
        ((stageTopos F J K u0 n)⁻¹.obj G) :=
  ((Grothendieck.toposMap F J φ).adjunction.homEquiv
      ((stageTopos F J K u0 m)⁻¹.obj G)
      ((stageTopos F J K u0 n)⁻¹.obj G))
    ((stageTopos_comp F J K u0 φ).hom.app G)

set_option backward.isDefEq.respectTransparency false in
/-- The stagewise inverse-image transitions respect identities and composition. -/
private theorem inverseImageSystem_obj_laws
    (G : Sheaf K.toGrothendieck (Type w)) :
    (∀ n : SimplexCategory,
      inverseImageSystemMap F J K u0 G (𝟙 n) =
        (SimplicialSites.HasPushforwardFunctoriality.pushforwardIdIso
          (J := fun n ↦ (J (op n)).toGrothendieck) (fHom := fun φ ↦ Grothendieck.toposMap F J φ) n).inv.app
            ((stageTopos F J K u0 n)⁻¹.obj G)) ∧
    (∀ {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n),
      inverseImageSystemMap F J K u0 G (ψ ≫ φ) =
        inverseImageSystemMap F J K u0 G ψ ≫ (Grothendieck.toposMap F J ψ).pushforward.map
          (inverseImageSystemMap F J K u0 G φ) ≫
          (SimplicialSites.HasPushforwardFunctoriality.pushforwardCompIso
            (J := fun n ↦ (J (op n)).toGrothendieck) (fHom := fun φ ↦ Grothendieck.toposMap F J φ)
            ψ φ).hom.app ((stageTopos F J K u0 n)⁻¹.obj G)) := by
  constructor
  · intro n
    change (Grothendieck.toposMap F J (𝟙 n)).adjunction.homEquiv _ _
        ((stageTopos_comp F J K u0 (𝟙 n)).hom.app G) =
      (Grothendieck.toposMap_pushforward_id F J n).inv.app _
    rw [stageTopos_comp_id_hom_app]
    apply (cancel_mono ((Grothendieck.toposMap_pushforward_id F J n).hom.app
      ((stageTopos F J K u0 n)⁻¹.obj G))).mp
    rw [toposMap_inverseImage_id_homEquiv F J n]
    exact (Iso.inv_hom_id_app (Grothendieck.toposMap_inverseImage_id F J n) _).trans
      (Iso.inv_hom_id_app (Grothendieck.toposMap_pushforward_id F J n) _).symm
  · intro l m n ψ φ
    change (Grothendieck.toposMap F J (ψ ≫ φ)).adjunction.homEquiv _ _
        ((stageTopos_comp F J K u0 (ψ ≫ φ)).hom.app G) =
      (Grothendieck.toposMap F J ψ).adjunction.homEquiv _ _
          ((stageTopos_comp F J K u0 ψ).hom.app G) ≫
        (Grothendieck.toposMap F J ψ).pushforward.map
          ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _
            ((stageTopos_comp F J K u0 φ).hom.app G)) ≫
        (Grothendieck.toposMap_pushforward_comp F J ψ φ).hom.app _
    symm
    rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right,
      ← Adjunction.homEquiv_naturality_left,
      ← stageTopos_comp_comp_hom_app F J K u0 G ψ φ]
    exact toposMap_comp_homEquiv F J ψ φ _ _ _

/-- Stage inverse images of a sheaf morphism commute with the system transitions. -/
private theorem inverseImageSystem_map_naturality
    {G H : Sheaf K.toGrothendieck (Type w)} (α : G ⟶ H)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    inverseImageSystemMap F J K u0 G φ ≫ (Grothendieck.toposMap F J φ).pushforward.map
        ((stageTopos F J K u0 n)⁻¹.map α) =
      (stageTopos F J K u0 m)⁻¹.map α ≫
        inverseImageSystemMap F J K u0 H φ := by
  unfold inverseImageSystemMap
  rw [← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  exact congrArg ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _)
    ((stageTopos_comp F J K u0 φ).hom.naturality α).symm

/-- The sheaf system whose stage sheaves are `a_n⁻¹ G` and whose transitions are the
identifications `f_φ⁻¹ a_m⁻¹ G ≅ a_n⁻¹ G`. -/
def inverseImageSystem :
    Sheaf K.toGrothendieck (Type w) ⥤
      SimplicialSites.SheafSystem (fun n ↦ (J (op n)).toGrothendieck)
        (fun φ ↦ Grothendieck.toposMap F J φ) where
  obj G :=
    SimplicialSites.SheafSystem.of
      (fun n ↦ (stageTopos F J K u0 n)⁻¹.obj G)
      (fun {m n} φ ↦ inverseImageSystemMap F J K u0 G φ) ((inverseImageSystem_obj_laws F J K u0 G).1)
      ((inverseImageSystem_obj_laws F J K u0 G).2)
  map {G H} α :=
    SimplicialSites.SheafSystem.homMk
      (fun n ↦ (stageTopos F J K u0 n)⁻¹.map α) (inverseImageSystem_map_naturality F J K u0 α)
  map_id := by
    intro G
    apply SimplicialSites.SheafSystem.Hom.ext
    intro n
    exact (stageTopos F J K u0 n)⁻¹.map_id G
  map_comp := by
    intro G H L α β
    apply SimplicialSites.SheafSystem.Hom.ext
    intro n
    exact (stageTopos F J K u0 n)⁻¹.map_comp α β

/-- The stage sheaf of `inverseImageSystem.obj G` at `n` is `a_n⁻¹ G`. -/
theorem inverseImageSystem_obj (G : Sheaf K.toGrothendieck (Type w))
    (n : SimplexCategory) :
    ((inverseImageSystem F J K u0).obj G).obj n =
      (stageTopos F J K u0 n)⁻¹.obj G :=
  rfl

/-- Inverse image `a⁻¹` of the total augmentation morphism. -/
def inverseImage :
    Sheaf K.toGrothendieck (Type w) ⥤ Sheaf (topology F J) (Type w) :=
  inverseImageSystem F J K u0 ⋙ ofSheafSystem F J

/-- Inverse image of a sheaf `G` is `ofSheafSystem` of the system of the sheaves `a_n⁻¹ G`. -/
theorem inverseImage_obj (G : Sheaf K.toGrothendieck (Type w)) :
    (inverseImage F J K u0).obj G =
      (ofSheafSystem F J).obj ((inverseImageSystem F J K u0).obj G) :=
  rfl

/-- Inverse image `a⁻¹` preserves finite limits. -/
instance inverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (inverseImage F J K u0) := by
  refine ⟨fun I _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  apply isLimitOfReflects (sheafToPresheaf (topology F J) (Type w))
  apply evaluationJointlyReflectsLimits
  intro X
  exact isLimitOfPreserves
    (((stageTopos F J K u0 X.unop.base.unop)⁻¹ ⋙
      sheafToPresheaf (J X.unop.base).toGrothendieck (Type w)) ⋙
      (evaluation (F.obj X.unop.base)ᵒᵖ (Type w)).obj (op X.unop.fiber)) hc

/-- The two maps `a_{0,*} F_0 ⇉ a_{1,*} F_1` induced by the coface operators `δ i`. -/
def pushforwardParallel (G : Sheaf (topology F J) (Type w)) (i : Fin 2) :
    (stageTopos F J K u0 ⦋0⦌).pushforward.obj
      (((toSheafSystem F J).obj G).obj ⦋0⦌) ⟶
      (stageTopos F J K u0 ⦋1⦌).pushforward.obj
        (((toSheafSystem F J).obj G).obj ⦋1⦌) :=
  (stageTopos F J K u0 ⦋0⦌).pushforward.map
      ((Grothendieck.toposMap F J (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).adjunction.unit.app
        (((toSheafSystem F J).obj G).obj ⦋0⦌)) ≫
    (stageTopos F J K u0 ⦋0⦌).pushforward.map
      ((Grothendieck.toposMap F J (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).pushforward.map
        (SimplicialSites.SheafSystem.mapInverseImage ((toSheafSystem F J).obj G)
          (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌))) ≫
    (stageTopos_pushforward_comp F J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.app
      (((toSheafSystem F J).obj G).obj ⦋1⦌)

/-- The stage direct image of the restriction to a fixed degree. -/
private def pushforwardStage (n : SimplexCategory) :
    Sheaf (topology F J) (Type w) ⥤ Sheaf K.toGrothendieck (Type w) :=
  restrictToDegree F J n ⋙ (stageTopos F J K u0 n).pushforward

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction unit followed by the mate recovers the system transition. -/
private theorem pushforwardParallel_eq (G : Sheaf (topology F J) (Type w)) (i : Fin 2) :
    pushforwardParallel F J K u0 G i =
      (stageTopos F J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem F J).obj G).map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫
      (stageTopos_pushforward_comp F J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.app
          (((toSheafSystem F J).obj G).obj ⦋1⦌) := by
  unfold pushforwardParallel
  rw [← Category.assoc, ← Functor.map_comp, ← Adjunction.homEquiv_unit,
    SimplicialSites.SheafSystem.mapInverseImage_homEquiv]

/-- The coface maps form natural transformations between the stage direct images. -/
private def pushforwardCoface (i : Fin 2) :
    pushforwardStage F J K u0 ⦋0⦌ ⟶ pushforwardStage F J K u0 ⦋1⦌ where
  app G := pushforwardParallel F J K u0 G i
  naturality := by
    intro G H α
    change (stageTopos F J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem F J).map α).app ⦋0⦌) ≫ _ =
      _ ≫ (stageTopos F J K u0 ⦋1⦌).pushforward.map
        (((toSheafSystem F J).map α).app ⦋1⦌)
    rw [pushforwardParallel_eq, pushforwardParallel_eq, ← Category.assoc,
      ← Functor.map_comp, ← ((toSheafSystem F J).map α).naturality,
      Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((stageTopos F J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem F J).obj G).map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ ·)
      ((stageTopos_pushforward_comp F J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.naturality
          (((toSheafSystem F J).map α).app ⦋1⦌))

/-- Direct image `a_*`, sending a sheaf on `C_total` to the equalizer of
`a_{0,*} F_0 ⇉ a_{1,*} F_1`. -/
def pushforward :
    Sheaf (topology F J) (Type w) ⥤ Sheaf K.toGrothendieck (Type w) :=
  pointwiseEqualizer (pushforwardCoface F J K u0 0) (pushforwardCoface F J K u0 1)

/-- The object `a_* G` is the equalizer of the two coface maps. -/
theorem pushforward_obj (G : Sheaf (topology F J) (Type w)) :
    (pushforward F J K u0).obj G =
      equalizer (pushforwardParallel F J K u0 G 0)
        (pushforwardParallel F J K u0 G 1) :=
  rfl

/-- The comparison `a_* G ⟶ a_{0,*} G_0`. -/
def pushforwardι (G : Sheaf (topology F J) (Type w)) :
    (pushforward F J K u0).obj G ⟶
      (stageTopos F J K u0 ⦋0⦌).pushforward.obj
        (((toSheafSystem F J).obj G).obj ⦋0⦌) :=
  equalizer.ι (pushforwardParallel F J K u0 G 0)
    (pushforwardParallel F J K u0 G 1)

/-- The equalizer inclusion is natural in the total sheaf. -/
@[reassoc (attr := simp)]
theorem pushforward_map_ι {G H : Sheaf (topology F J) (Type w)} (α : G ⟶ H) :
    (pushforward F J K u0).map α ≫ pushforwardι F J K u0 H =
      pushforwardι F J K u0 G ≫ (stageTopos F J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem F J).map α).app ⦋0⦌) :=
  pointwiseEqualizer_map_ι (pushforwardCoface F J K u0 0)
    (pushforwardCoface F J K u0 1) α

/-- The fork presenting `a_* G` as equalizer of `a_{0,*} G_0 ⇉ a_{1,*} G_1`. -/
def pushforwardFork (G : Sheaf (topology F J) (Type w)) :
    Fork (pushforwardParallel F J K u0 G 0)
      (pushforwardParallel F J K u0 G 1) :=
  equalizer.fork (pushforwardParallel F J K u0 G 0)
    (pushforwardParallel F J K u0 G 1)

/-- The two coface maps coequalize `pushforwardι`. -/
theorem pushforwardFork_condition (G : Sheaf (topology F J) (Type w)) :
    pushforwardι F J K u0 G ≫
        pushforwardParallel F J K u0 G 0 =
      pushforwardι F J K u0 G ≫
        pushforwardParallel F J K u0 G 1 :=
  equalizer.condition _ _

/-- `a_* G` is the equalizer of the two maps `a_{0,*} G_0 ⇉ a_{1,*} G_1`. -/
def pushforwardFork_isLimit (G : Sheaf (topology F J) (Type w)) :
    IsLimit (pushforwardFork F J K u0 G) :=
  limit.isLimit
    (parallelPair (pushforwardParallel F J K u0 G 0)
      (pushforwardParallel F J K u0 G 1))

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero adjoint of a total sheaf map satisfies the coface equality. -/
private theorem homEquivToFun_condition (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (α : (inverseImage F J K u0).obj H ⟶ G) :
    (((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv H
        (((toSheafSystem F J).obj G).obj ⦋0⦌))
      (((counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
          (toSheafSystem F J).map α).app ⦋0⦌)) ≫ pushforwardParallel F J K u0 G 0 =
      (((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv H
        (((toSheafSystem F J).obj G).obj ⦋0⦌))
      (((counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
          (toSheafSystem F J).map α).app ⦋0⦌)) ≫ pushforwardParallel F J K u0 G 1 := by
  let t := (counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
    (toSheafSystem F J).map α
  have he (i : Fin 2) :
      (stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _ (t.app ⦋0⦌) ≫
        pushforwardParallel F J K u0 G i =
      (stageTopos F J K u0 ⦋1⦌).adjunction.homEquiv _ _ (t.app ⦋1⦌) := by
    rw [pushforwardParallel_eq, ← Category.assoc,
      ← Adjunction.homEquiv_naturality_right, ← t.naturality]
    change (stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _
        (inverseImageSystemMap F J K u0 H (SimplexCategory.δ i) ≫ _) ≫ _ = _
    unfold inverseImageSystemMap
    rw [← Adjunction.homEquiv_naturality_right, stageTopos_homEquiv_comp,
      Iso.inv_hom_id_app_assoc]
  exact (he 0).trans (he 1).symm

/-- Degree-zero adjoint of a map `a⁻¹ H ⟶ G`, as a map `H ⟶ a_{0,*} G_0`. -/
private def homEquivToFun (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (α : (inverseImage F J K u0).obj H ⟶ G) :
    H ⟶ (pushforward F J K u0).obj G :=
  equalizer.lift
    (((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv H
        (((toSheafSystem F J).obj G).obj ⦋0⦌))
      (((counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
          (toSheafSystem F J).map α).app ⦋0⦌))
    (homEquivToFun_condition F J K u0 H G α)

set_option backward.isDefEq.respectTransparency false in
/-- The forward transpose has the prescribed degree-zero equalizer component. -/
private theorem homEquivToFun_ι (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (α : (inverseImage F J K u0).obj H ⟶ G) :
    homEquivToFun F J K u0 H G α ≫ pushforwardι F J K u0 G =
      (stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _
        (((counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
          (toSheafSystem F J).map α).app ⦋0⦌) :=
  equalizer.lift_ι _ _


/-- Transport a stage morphism along a simplex operator by the canonical inverse-image comparison. -/
private def stageHomTransport (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) {m n : SimplexCategory} (φ : m ⟶ n)
    (ξ : (stageTopos F J K u0 m)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj m) :
    (stageTopos F J K u0 n)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj n :=
  (stageTopos_comp F J K u0 φ).inv.app H ≫
    (Grothendieck.toposMap F J φ)⁻¹.map ξ ≫
    SimplicialSites.SheafSystem.mapInverseImage ((toSheafSystem F J).obj G) φ

set_option backward.isDefEq.respectTransparency false in
/-- Transport is the unique morphism compatible with the specified simplex transition. -/
private theorem stageHomTransport_eq (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) {m n : SimplexCategory} (φ : m ⟶ n)
    (ξ : (stageTopos F J K u0 m)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj m)
    (ζ : (stageTopos F J K u0 n)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj n)
    (h : ((inverseImageSystem F J K u0).obj H).map φ ≫
      (Grothendieck.toposMap F J φ).pushforward.map ζ =
      ξ ≫ ((toSheafSystem F J).obj G).map φ) :
    stageHomTransport F J K u0 H G φ ξ = ζ := by
  unfold stageHomTransport
  apply (cancel_epi ((stageTopos_comp F J K u0 φ).hom.app H)).mp
  rw [Iso.hom_inv_id_app_assoc]
  apply ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, SimplicialSites.SheafSystem.mapInverseImage_homEquiv,
    Adjunction.homEquiv_naturality_right]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport satisfies the simplex compatibility equation. -/
private theorem stageHomTransport_condition (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) {m n : SimplexCategory} (φ : m ⟶ n)
    (ξ : (stageTopos F J K u0 m)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj m) :
    ((inverseImageSystem F J K u0).obj H).map φ ≫
        (Grothendieck.toposMap F J φ).pushforward.map (stageHomTransport F J K u0 H G φ ξ) =
      ξ ≫ ((toSheafSystem F J).obj G).map φ := by
  apply ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_naturality_left_symm]
  change ((Grothendieck.toposMap F J φ).adjunction.homEquiv _ _).symm
    (inverseImageSystemMap F J K u0 H φ) ≫ stageHomTransport F J K u0 H G φ ξ = _
  unfold inverseImageSystemMap
  rw [Equiv.symm_apply_apply]
  simp only [stageHomTransport, Iso.hom_inv_id_app_assoc]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Stage morphisms with transport form a cosimplicial set. -/
private def stageHomCosimplicial (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) : CosimplicialObject (Type _) where
  obj n := (stageTopos F J K u0 n)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj n
  map φ := TypeCat.ofHom (stageHomTransport F J K u0 H G φ)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro ξ
    apply stageHomTransport_eq
    rw [SimplicialSites.SheafSystem.Obj.map_id, SimplicialSites.SheafSystem.Obj.map_id]
    exact (SimplicialSites.HasPushforwardFunctoriality.pushforwardIdIso
      (J := fun n ↦ (J (op n)).toGrothendieck)
      (fHom := fun φ ↦ Grothendieck.toposMap F J φ) n).inv.naturality ξ |>.symm
  map_comp {l m n} ψ φ := by
    apply ConcreteCategory.hom_ext
    intro ξ
    change stageHomTransport F J K u0 H G (ψ ≫ φ) ξ =
      stageHomTransport F J K u0 H G φ (stageHomTransport F J K u0 H G ψ ξ)
    apply stageHomTransport_eq
    let A := (inverseImageSystem F J K u0).obj H
    let S := (toSheafSystem F J).obj G
    let c := SimplicialSites.HasPushforwardFunctoriality.pushforwardCompIso
      (J := fun n ↦ (J (op n)).toGrothendieck)
      (fHom := fun φ ↦ Grothendieck.toposMap F J φ) ψ φ
    change A.map (ψ ≫ φ) ≫ (Grothendieck.toposMap F J (ψ ≫ φ)).pushforward.map _ =
      ξ ≫ S.map (ψ ≫ φ)
    rw [A.map_comp ψ φ, S.map_comp ψ φ]
    simp only [Category.assoc]
    rw [← c.hom.naturality]
    simp only [Functor.comp_map]
    rw [← Functor.map_comp_assoc, stageHomTransport_condition, Functor.map_comp_assoc,
      ← Category.assoc (A.map ψ), stageHomTransport_condition]
    simp only [Category.assoc]
    rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- An equalizer morphism gives equal images under the two degree-zero cofaces. -/
private theorem stageHomCosimplicial_cofaces (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) (β : H ⟶ (pushforward F J K u0).obj G) :
    let ξ := ((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
      (β ≫ pushforwardι F J K u0 G)
    (stageHomCosimplicial F J K u0 H G).map (SimplexCategory.δ 0) ξ =
      (stageHomCosimplicial F J K u0 H G).map (SimplexCategory.δ 1) ξ := by
  dsimp only
  apply ((stageTopos F J K u0 ⦋1⦌).adjunction.homEquiv _ _).injective
  change (stageTopos F J K u0 ⦋1⦌).adjunction.homEquiv _ _
      (stageHomTransport F J K u0 H G (SimplexCategory.δ 0) _) =
    (stageTopos F J K u0 ⦋1⦌).adjunction.homEquiv _ _
      (stageHomTransport F J K u0 H G (SimplexCategory.δ 1) _)
  unfold stageHomTransport
  rw [← stageTopos_homEquiv_comp, ← stageTopos_homEquiv_comp]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
    SimplicialSites.SheafSystem.mapInverseImage_homEquiv,
    SimplicialSites.SheafSystem.mapInverseImage_homEquiv,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  simpa only [pushforwardParallel_eq, Category.assoc] using
    congrArg (fun f ↦ β ≫ f) (pushforwardFork_condition F J K u0 G)

set_option backward.isDefEq.respectTransparency false in
omit h_fiberwise h_aug in
/-- The two coface equations make transport from degree zero independent of the vertex. -/
private theorem cosimplicial_vertex_eq (T : CosimplicialObject (Type*)) (x : T.obj ⦋0⦌)
    (hx : T.map (SimplexCategory.δ 0) x = T.map (SimplexCategory.δ 1) x)
    (n : SimplexCategory) (i : Fin (n.len + 1)) :
    T.map (SimplexCategory.const ⦋0⦌ n 0) x = T.map (SimplexCategory.const ⦋0⦌ n i) x := by
  let e : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe 0 i (Fin.zero_le _)
  have h₀ : SimplexCategory.δ 1 ≫ e = SimplexCategory.const ⦋0⦌ n 0 := by
    rw [SimplexCategory.δ_one_eq_const, SimplexCategory.const_comp]
    rfl
  have hᵢ : SimplexCategory.δ 0 ≫ e = SimplexCategory.const ⦋0⦌ n i := by
    rw [SimplexCategory.δ_zero_eq_const, SimplexCategory.const_comp]
    rfl
  calc
    _ = T.map (SimplexCategory.δ 1 ≫ e) x := by rw [h₀]
    _ = T.map e (T.map (SimplexCategory.δ 1) x) := by rw [T.map_comp]; rfl
    _ = T.map e (T.map (SimplexCategory.δ 0) x) := congrArg (T.map e) hx.symm
    _ = T.map (SimplexCategory.δ 0 ≫ e) x := by rw [T.map_comp]; rfl
    _ = _ := by rw [hᵢ]

/-- Stage-`n` component of the system map associated to a map `H ⟶ a_* G`. -/
private def homEquivInvFunApp (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (β : H ⟶ (pushforward F J K u0).obj G) (n : SimplexCategory) :
    (stageTopos F J K u0 n)⁻¹.obj H ⟶
      ((toSheafSystem F J).obj G).obj n :=
  (stageTopos_comp F J K u0 (SimplexCategory.const ⦋0⦌ n 0)).inv.app H ≫
    (Grothendieck.toposMap F J (SimplexCategory.const ⦋0⦌ n 0)).inverseImage.map
      (((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv H
          (((toSheafSystem F J).obj G).obj ⦋0⦌)).symm
        (β ≫ pushforwardι F J K u0 G)) ≫
    SimplicialSites.SheafSystem.mapInverseImage ((toSheafSystem F J).obj G)
      (SimplexCategory.const ⦋0⦌ n 0)

set_option backward.isDefEq.respectTransparency false in
/-- A compatible stage component is recovered by the explicit inverse transpose. -/
private theorem homEquivInvFunApp_eq (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) (β : H ⟶ (pushforward F J K u0).obj G)
    (n : SimplexCategory)
    (ξ₀ : (stageTopos F J K u0 ⦋0⦌)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj ⦋0⦌)
    (ξₙ : (stageTopos F J K u0 n)⁻¹.obj H ⟶ ((toSheafSystem F J).obj G).obj n)
    (h₀ : ((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
      (β ≫ pushforwardι F J K u0 G) = ξ₀)
    (hₙ : ((inverseImageSystem F J K u0).obj H).map (SimplexCategory.const ⦋0⦌ n 0) ≫
      (Grothendieck.toposMap F J (SimplexCategory.const ⦋0⦌ n 0)).pushforward.map ξₙ =
      ξ₀ ≫ ((toSheafSystem F J).obj G).map (SimplexCategory.const ⦋0⦌ n 0)) :
    homEquivInvFunApp F J K u0 H G β n = ξₙ := by
  unfold homEquivInvFunApp
  rw [h₀]
  apply (cancel_epi ((stageTopos_comp F J K u0 (SimplexCategory.const ⦋0⦌ n 0)).hom.app H)).mp
  rw [Iso.hom_inv_id_app_assoc]
  apply ((Grothendieck.toposMap F J (SimplexCategory.const ⦋0⦌ n 0)).adjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, SimplicialSites.SheafSystem.mapInverseImage_homEquiv,
    Adjunction.homEquiv_naturality_right]
  exact hₙ.symm

set_option backward.isDefEq.respectTransparency false in
/-- The components reconstructed from an equalizer map commute with simplex transitions. -/
private theorem homEquivInvFun_naturality (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (β : H ⟶ (pushforward F J K u0).obj G)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    ((inverseImageSystem F J K u0).obj H).map φ ≫
        (Grothendieck.toposMap F J φ).pushforward.map
          (homEquivInvFunApp F J K u0 H G β n) =
      homEquivInvFunApp F J K u0 H G β m ≫
        ((toSheafSystem F J).obj G).map φ := by
  let T := stageHomCosimplicial F J K u0 H G
  let ξ := ((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
    (β ≫ pushforwardι F J K u0 G)
  have hx : T.map (SimplexCategory.δ 0) ξ = T.map (SimplexCategory.δ 1) ξ :=
    stageHomCosimplicial_cofaces F J K u0 H G β
  have hv := cosimplicial_vertex_eq T ξ hx n (φ.toOrderHom 0)
  have ht : stageHomTransport F J K u0 H G φ
      (homEquivInvFunApp F J K u0 H G β m) = homEquivInvFunApp F J K u0 H G β n := by
    change T.map φ (T.map (SimplexCategory.const ⦋0⦌ m 0) ξ) =
      T.map (SimplexCategory.const ⦋0⦌ n 0) ξ
    rw [← ConcreteCategory.comp_apply, ← T.map_comp, SimplexCategory.const_comp]
    exact hv.symm
  rw [← ht]
  exact stageHomTransport_condition F J K u0 H G φ _

/-- The inverse adjunction map, assembling a morphism `a⁻¹ H ⟶ G` from `H ⟶ a_* G`. -/
private def homEquivInvFun (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w))
    (β : H ⟶ (pushforward F J K u0).obj G) :
    (inverseImage F J K u0).obj H ⟶ G :=
  (ofSheafSystem F J).map
      (SimplicialSites.SheafSystem.homMk
        (homEquivInvFunApp F J K u0 H G β) (homEquivInvFun_naturality F J K u0 H G β)) ≫
    (unitIso F J).inv.app G

set_option backward.isDefEq.respectTransparency false in
/-- The explicit total adjunction maps are inverse to each other. -/
private theorem totalToposHomEquiv_laws (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) :
    Function.LeftInverse (homEquivInvFun F J K u0 H G) (homEquivToFun F J K u0 H G) ∧
      Function.RightInverse (homEquivInvFun F J K u0 H G) (homEquivToFun F J K u0 H G) := by
  constructor
  · intro α
    let t := (counitIso F J).inv.app ((inverseImageSystem F J K u0).obj H) ≫
      (toSheafSystem F J).map α
    have hn (n : SimplexCategory) :
        homEquivInvFunApp F J K u0 H G (homEquivToFun F J K u0 H G α) n = t.app n := by
      apply homEquivInvFunApp_eq F J K u0 H G _ n (t.app ⦋0⦌) (t.app n)
      · rw [homEquivToFun_ι, Equiv.symm_apply_apply]
      · exact t.naturality _
    unfold homEquivInvFun
    ext W x
    exact congrArg (fun f ↦ f.hom.app (op W.unop.fiber) x) (hn W.unop.base.unop)
  · intro β
    let ξ := ((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
      (β ≫ pushforwardι F J K u0 G)
    have hξ : homEquivInvFunApp F J K u0 H G β ⦋0⦌ = ξ := by
      apply homEquivInvFunApp_eq F J K u0 H G β ⦋0⦌ ξ ξ rfl
      rw [SimplexCategory.const_eq_id,
        SimplicialSites.SheafSystem.Obj.map_id, SimplicialSites.SheafSystem.Obj.map_id]
      exact (SimplicialSites.HasPushforwardFunctoriality.pushforwardIdIso
        (J := fun n ↦ (J (op n)).toGrothendieck)
        (fHom := fun φ ↦ Grothendieck.toposMap F J φ) ⦋0⦌).inv.naturality ξ |>.symm
    apply equalizer.hom_ext
    change homEquivToFun F J K u0 H G (homEquivInvFun F J K u0 H G β) ≫
      pushforwardι F J K u0 G = β ≫ pushforwardι F J K u0 G
    rw [homEquivToFun_ι]
    apply ((stageTopos F J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = ξ
    rw [← hξ]
    ext V x
    rfl


/-- Hom-set equivalence `Hom(a⁻¹ H, G) ≃ Hom(H, a_* G)` of the total adjunction. -/
private def totalToposHomEquiv (H : Sheaf K.toGrothendieck (Type w))
    (G : Sheaf (topology F J) (Type w)) :
    ((inverseImage F J K u0).obj H ⟶ G) ≃
      (H ⟶ (pushforward F J K u0).obj G) where
  toFun := homEquivToFun F J K u0 H G
  invFun := homEquivInvFun F J K u0 H G
  left_inv := (totalToposHomEquiv_laws F J K u0 H G).1
  right_inv := (totalToposHomEquiv_laws F J K u0 H G).2

set_option backward.isDefEq.respectTransparency false in
/-- The total Hom equivalence is natural in both sheaf arguments. -/
private theorem totalToposAdjunction_laws :
    (∀ {X' X : Sheaf K.toGrothendieck (Type w)}
      {Y : Sheaf (topology F J) (Type w)}
      (f : X' ⟶ X) (g : X ⟶ (pushforward F J K u0).obj Y),
      (totalToposHomEquiv F J K u0 X' Y).symm (f ≫ g) =
        (inverseImage F J K u0).map f ≫ (totalToposHomEquiv F J K u0 X Y).symm g) ∧
    (∀ {X : Sheaf K.toGrothendieck (Type w)}
      {Y Y' : Sheaf (topology F J) (Type w)}
      (f : (inverseImage F J K u0).obj X ⟶ Y) (g : Y ⟶ Y'),
      (totalToposHomEquiv F J K u0 X Y') (f ≫ g) =
        (totalToposHomEquiv F J K u0 X Y) f ≫ (pushforward F J K u0).map g) := by
  constructor
  · intro X' X Y f g
    change homEquivInvFun F J K u0 X' Y (f ≫ g) =
      (inverseImage F J K u0).map f ≫ homEquivInvFun F J K u0 X Y g
    unfold homEquivInvFun
    change (ofSheafSystem F J).map _ ≫ _ =
      (ofSheafSystem F J).map ((inverseImageSystem F J K u0).map f) ≫
        ((ofSheafSystem F J).map _ ≫ _)
    rw [← Category.assoc, ← Functor.map_comp]
    congr 1
    apply congrArg (fun t ↦ (ofSheafSystem F J).map t)
    apply SimplicialSites.SheafSystem.Hom.ext
    intro n
    change homEquivInvFunApp F J K u0 X' Y (f ≫ g) n =
      (stageTopos F J K u0 n)⁻¹.map f ≫ homEquivInvFunApp F J K u0 X Y g n
    simp only [homEquivInvFunApp, Category.assoc,
      Adjunction.homEquiv_naturality_left_symm, Functor.map_comp]
    rw [(stageTopos_comp F J K u0 (SimplexCategory.const ⦋0⦌ n 0)).inv.naturality_assoc]
    rfl
  · intro X Y Y' f g
    apply equalizer.hom_ext
    change homEquivToFun F J K u0 X Y' (f ≫ g) ≫ pushforwardι F J K u0 Y' =
      (homEquivToFun F J K u0 X Y f ≫ (pushforward F J K u0).map g) ≫
        pushforwardι F J K u0 Y'
    rw [Category.assoc, pushforward_map_ι, ← Category.assoc]
    rw [homEquivToFun_ι, homEquivToFun_ι,
      ← Adjunction.homEquiv_naturality_right]
    congr 1


/-- The morphism of topoi `a : Sh(C_total) ⟶ Sh(D)` induced by the augmentation. -/
def totalTopos :
    MorphismOfTopoiIn K.toGrothendieck (topology F J) where
  inverseImageFunctor := LeftExactFunctor.of (inverseImage F J K u0)
  pushforward := pushforward F J K u0
  adjunction :=
    Adjunction.mkOfHomEquiv
      { homEquiv := totalToposHomEquiv F J K u0
        homEquiv_naturality_left_symm := (totalToposAdjunction_laws F J K u0).1
        homEquiv_naturality_right := (totalToposAdjunction_laws F J K u0).2 }

/-- Inverse image of the total morphism is the assembled sheaf-system inverse image. -/
theorem totalTopos_inverseImage :
    (totalTopos F J K u0)⁻¹ = inverseImage F J K u0 :=
  rfl

/-- Direct image of the total morphism is the equalizer functor `a_*`. -/
theorem totalTopos_pushforward :
    (totalTopos F J K u0).pushforward =
      pushforward F J K u0 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation arrow formula on the total category respects identities and composition. -/
private theorem totalFunctor_laws :
    (∀ X : Grothendieck F,
      (stageFunctor_compIso F J K u0 (Grothendieck.Hom.base (𝟙 X)).unop).inv.app X.fiber ≫
          (stageFunctor F u0 X.base.unop).map (Grothendieck.Hom.fiber (𝟙 X)) =
        𝟙 ((stageFunctor F u0 X.base.unop).obj X.fiber)) ∧
    (∀ {X Y Z : Grothendieck F} (f : X ⟶ Y) (g : Y ⟶ Z),
      (stageFunctor_compIso F J K u0 (f ≫ g).base.unop).inv.app X.fiber ≫
          (stageFunctor F u0 Z.base.unop).map (f ≫ g).fiber =
        ((stageFunctor_compIso F J K u0 f.base.unop).inv.app X.fiber ≫
          (stageFunctor F u0 Y.base.unop).map f.fiber) ≫
        ((stageFunctor_compIso F J K u0 g.base.unop).inv.app Y.fiber ≫
          (stageFunctor F u0 Z.base.unop).map g.fiber)) := by
  constructor
  · intro X
    simp [stageFunctor_compIso, map_comp_toFunctor, stageFunctor,
      Cat.Hom.toNatIso, eqToHom_map]
  · intro X Y Z f g
    simp only [Grothendieck.comp_fiber, Functor.map_comp, Category.assoc]
    rw [(stageFunctor_compIso F J K u0 g.base.unop).inv.naturality_assoc]
    simp [stageFunctor_compIso, map_comp_toFunctor, stageFunctor,
      Cat.Hom.toNatIso, eqToHom_map, Category.assoc]

/-- The presenting functor `C_total ⥤ D` sending a degree-`n` object `U` to `u_n(U)`. -/
def totalFunctor : Grothendieck F ⥤ D where
  obj X := (stageFunctor F u0 X.base.unop).obj X.fiber
  map {X Y} f :=
    (stageFunctor_compIso F J K u0 f.base.unop).inv.app X.fiber ≫
      (stageFunctor F u0 Y.base.unop).map f.fiber
  map_id := (totalFunctor_laws F J K u0).1
  map_comp := (totalFunctor_laws F J K u0).2

/-- On a degree-`n` object `U`, the presenting functor is `u_n(U)`. -/
theorem totalFunctor_obj (n : SimplexCategory) (U : F.obj (op n)) :
    (totalFunctor F J K u0).obj ⟨op n, U⟩ =
      (stageFunctor F u0 n).obj U :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The presenting functor of the total morphism is cocontinuous. -/
instance totalFunctor_isCocontinuous :
    (totalFunctor F J K u0).IsCocontinuous
      (topology F J) K.toGrothendieck := by
  constructor
  intro X S hS
  have hmap {A B : F.obj X.base} (f : A ⟶ B) :
      (totalFunctor F J K u0).map ((ι F X.base).map f) =
        (stageFunctor F u0 X.base.unop).map f := by
    simp [totalFunctor, ι, stageFunctor_compIso, map_comp_toFunctor, stageFunctor,
      Cat.Hom.toNatIso, eqToHom_map]
  letI := stageFunctor_isCocontinuous F J K u0 X.base.unop
  have hstage := (stageFunctor F u0 X.base.unop).cover_lift
    (J X.base).toGrothendieck K.toGrothendieck hS
  letI : (ι F X.base).IsContinuous (J X.base).toGrothendieck (topology F J) :=
    HasSheafTransitions.component_continuous (F := F) (J := J) X.base.unop
  have htotal := (CoverPreserving.of_isContinuous (ι F X.base)
    (J X.base).toGrothendieck (topology F J)).cover_preserve hstage
  apply (topology F J).superset_covering _ htotal
  rintro Y f ⟨Z, g, h, hg, rfl⟩
  change S ((totalFunctor F J K u0).map (h ≫ (ι F X.base).map g))
  rw [Functor.map_comp, hmap]
  exact S.downward_closed hg ((totalFunctor F J K u0).map h)

variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    (ι F (op n)).op.HasPointwiseRightKanExtension P]

/-- Restricting the assembled inverse image gives the stage inverse image naturally on sections. -/
private theorem restrictInverseImageIso_naturality
    (H : Sheaf K.toGrothendieck (Type w)) (n : SimplexCategory)
    {U V : (F.obj (op n))ᵒᵖ} (η : U ⟶ V) :
    (((restrictToDegree F J n).obj
      ((ofSheafSystem F J).obj ((inverseImageSystem F J K u0).obj H))).obj.map η ≫ 𝟙 _ =
      𝟙 _ ≫ ((stageTopos F J K u0 n)⁻¹.obj H).obj.map η) ∧
    (((stageTopos F J K u0 n)⁻¹.obj H).obj.map η ≫ 𝟙 _ =
      𝟙 _ ≫ ((restrictToDegree F J n).obj
      ((ofSheafSystem F J).obj ((inverseImageSystem F J K u0).obj H))).obj.map η) := by
  constructor
  · exact (((counitIso F J).hom.app
      ((inverseImageSystem F J K u0).obj H)).app n).hom.naturality η
  · exact (((counitIso F J).inv.app
      ((inverseImageSystem F J K u0).obj H)).app n).hom.naturality η

/-- Identity-on-sections identification of the degree-`n` restriction of `a⁻¹ H`
with `a_n⁻¹ H`. -/
private def restrictInverseImageIso (H : Sheaf K.toGrothendieck (Type w))
    (n : SimplexCategory) :
    (restrictToDegree F J n).obj
        ((ofSheafSystem F J).obj ((inverseImageSystem F J K u0).obj H)) ≅
      (stageTopos F J K u0 n)⁻¹.obj H where
  hom := ObjectProperty.homMk { app := fun _ ↦ 𝟙 _, naturality := fun _ _ η ↦
    (restrictInverseImageIso_naturality F J K u0 H n η).1 }
  inv := ObjectProperty.homMk
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ η ↦
        (restrictInverseImageIso_naturality F J K u0 H n η).2 }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between total and stage inverse images is natural in the input sheaf. -/
private theorem totalTopos_comp_fiberMorphism_naturality (n : SimplexCategory)
    {G H : Sheaf K.toGrothendieck (Type w)} (α : G ⟶ H) :
    ((totalTopos F J K u0)⁻¹ ⋙ (fiberMorphism F J n)⁻¹).map α ≫
        ((sheafificationIso
          ((restrictToDegree F J n).obj
            ((ofSheafSystem F J).obj
              ((inverseImageSystem F J K u0).obj H)))).symm ≪≫
        restrictInverseImageIso F J K u0 H n).hom =
      ((sheafificationIso
          ((restrictToDegree F J n).obj
            ((ofSheafSystem F J).obj
              ((inverseImageSystem F J K u0).obj G)))).symm ≪≫
        restrictInverseImageIso F J K u0 G n).hom ≫ (stageTopos F J K u0 n)⁻¹.map α := by
  let β := (restrictToDegree F J n).map ((inverseImage F J K u0).map α)
  change (sheafToPresheaf (J (op n)).toGrothendieck (Type w) ⋙
      presheafToSheaf (J (op n)).toGrothendieck (Type w)).map β ≫
      (sheafificationIso _).inv ≫ (restrictInverseImageIso F J K u0 H n).hom =
    (sheafificationIso _).inv ≫ (restrictInverseImageIso F J K u0 G n).hom ≫ _
  have hβ : (sheafToPresheaf (J (op n)).toGrothendieck (Type w) ⋙
      presheafToSheaf (J (op n)).toGrothendieck (Type w)).map β ≫
      (sheafificationIso _).inv = (sheafificationIso _).inv ≫ β :=
    (sheafificationNatIso (J (op n)).toGrothendieck (Type w)).inv.naturality β
  rw [← Category.assoc, hβ, Category.assoc]
  congr 1

/-- Inverse-image form of `a ∘ g_n = a_n`. -/
def totalTopos_comp_fiberMorphism (n : SimplexCategory) :
    (totalTopos F J K u0)⁻¹ ⋙ (fiberMorphism F J n)⁻¹ ≅
      (stageTopos F J K u0 n)⁻¹ :=
  NatIso.ofComponents
    (fun H ↦
      (sheafificationIso
          ((restrictToDegree F J n).obj
            ((ofSheafSystem F J).obj
              ((inverseImageSystem F J K u0).obj H)))).symm ≪≫
        restrictInverseImageIso F J K u0 H n)
    (fun α ↦ totalTopos_comp_fiberMorphism_naturality F J K u0 n α)

end IsAugmentation

end CategoryTheory.Grothendieck
