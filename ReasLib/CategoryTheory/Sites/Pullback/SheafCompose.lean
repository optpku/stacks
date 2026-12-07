module

public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Pullback and direct image through coefficient functors

This leaf records the coefficient-functor comparisons for the canonical
direct and inverse image functors on sheaves.  The comparison is independent
of a concrete presentation of the coefficients, so it is formulated for an
arbitrary functor `F : A ⥤ B` rather than only for an underlying-set functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₁ u₂ v₁ v₂ w₁ w₂ a b

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type w₁} [Category.{a} A]
variable {B : Type w₂} [Category.{b} B]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace sheafPushforwardContinuous

/-- Continuous sheaf direct image commutes definitionally with postcomposition
by a coefficient functor preserving sheaves on both sites. -/
@[simp]
theorem compSheafCompose
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [J.HasSheafCompose F] [K.HasSheafCompose F] :
    u.sheafPushforwardContinuous A J K ⋙ sheafCompose J F =
      sheafCompose K F ⋙ u.sheafPushforwardContinuous B J K := rfl

end sheafPushforwardContinuous

namespace sheafPullbackConstruction

set_option backward.isDefEq.respectTransparency false in
/-- The Kan-extension and sheafification maps are the unit of the constructed pullback. -/
theorem unit_app_hom
    (u : C ⥤ D) (A : Type w₁) [Category.{a} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P] (P : Sheaf J A) :
    ((sheafAdjunctionContinuous u A J K).unit.app P).hom =
      u.op.leftKanExtensionUnit P.obj ≫
        whiskerLeft u.op (toSheafify K (u.op.leftKanExtension P.obj)) := by
  change (sheafToPresheaf J A).map ((sheafAdjunctionContinuous u A J K).unit.app P) = _
  simp only [sheafAdjunctionContinuous, Adjunction.map_restrictFullyFaithful_unit_app,
    Adjunction.comp_unit_app, Functor.lanAdjunction_unit]
  simp only [Iso.refl_hom, NatTrans.id_app]
  change (u.op.leftKanExtensionUnit P.obj ≫
    whiskerLeft u.op (toSheafify K (u.op.leftKanExtension P.obj))) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- The canonical chosen/construction comparison identifies their units. -/
theorem sheafPullbackIso_unit
    (u : C ⥤ D) (A : Type w₁) [Category.{a} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P] (P : Sheaf J A) :
    ((Functor.sheafAdjunctionContinuous u A J K).unit.app P).hom ≫
        whiskerLeft u.op ((sheafPullbackIso u A J K).hom.app P).hom =
      ((sheafAdjunctionContinuous u A J K).unit.app P).hom :=
  congrArg (fun f ↦ f.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (Functor.sheafAdjunctionContinuous u A J K) (sheafAdjunctionContinuous u A J K) P)

/-- The explicit left-Kan-extension-and-sheafification construction of inverse
image commutes with postcomposition by a coefficient functor. -/
noncomputable def compSheafComposeIso
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F] :
    sheafPullback u A J K ⋙ sheafCompose K F ≅
      sheafCompose J F ⋙ sheafPullback u B J K :=
  (Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (sheafToPresheaf J A)
        (Functor.associator _ _ _ ≪≫
          isoWhiskerLeft u.op.lan
            (sheafComposeNatIso K F (sheafificationAdjunction K A)
              (sheafificationAdjunction K B)).symm)) ≪≫
    isoWhiskerLeft (sheafToPresheaf J A)
      ((Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (F.lanCompIsoOfPreserves u.op)
          (presheafToSheaf K B) ≪≫
        Functor.associator _ _ _) ≪≫
    Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient comparison is the sheafification comparison followed by
the map induced by the canonical comparison of left Kan extensions. -/
theorem compSheafComposeIso_hom_app_hom
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F]
    (P : Sheaf J A) :
    ((compSheafComposeIso u F J K).hom.app P).hom =
      (sheafifyComposeIso K F (u.op.leftKanExtension P.obj)).inv ≫
        sheafifyMap K (F.leftKanExtensionCompIsoOfPreserves P.obj u.op).hom := by
  apply NatTrans.ext
  funext X
  simp [compSheafComposeIso, sheafifyComposeIso, Functor.lanCompIsoOfPreserves,
    sheafifyMap]
  let α := ((sheafComposeNatIso K F (sheafificationAdjunction K A)
    (sheafificationAdjunction K B)).inv.app (u.op.leftKanExtension P.obj)).hom.app X
  let β := (sheafifyMap K (F.leftKanExtensionCompIsoOfPreserves P.obj u.op).hom).app X
  change 𝟙 _ ≫ 𝟙 _ ≫ α ≫ 𝟙 _ ≫ β ≫ 𝟙 _ = α ≫ β
  simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The constructed coefficient comparison respects the actual pullback units. -/
theorem compSheafComposeIso_unit
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F]
    (P : Sheaf J A) :
    whiskerRight ((sheafAdjunctionContinuous u A J K).unit.app P).hom F ≫
        whiskerLeft u.op ((compSheafComposeIso u F J K).hom.app P).hom =
      ((sheafAdjunctionContinuous u B J K).unit.app ((sheafCompose J F).obj P)).hom := by
  rw [unit_app_hom, unit_app_hom, compSheafComposeIso_hom_app_hom]
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, F.map_comp,
    Category.assoc]
  let L := u.op.leftKanExtension P.obj
  let e := F.leftKanExtensionCompIsoOfPreserves P.obj u.op
  change F.map ((u.op.leftKanExtensionUnit P.obj).app X) ≫
      F.map ((toSheafify K L).app (u.op.obj X)) ≫
      ((sheafifyComposeIso K F L).inv.app (u.op.obj X) ≫
        (sheafifyMap K e.hom).app (u.op.obj X)) =
    (u.op.leftKanExtensionUnit (P.obj ⋙ F)).app X ≫
      (toSheafify K (u.op.leftKanExtension (P.obj ⋙ F))).app (u.op.obj X)
  rw [← Category.assoc (F.map ((toSheafify K L).app (u.op.obj X)))]
  rw [show F.map ((toSheafify K L).app (u.op.obj X)) ≫
      (sheafifyComposeIso K F L).inv.app (u.op.obj X) =
        (toSheafify K (L ⋙ F)).app (u.op.obj X) from
    NatTrans.congr_app (sheafComposeIso_inv_fac K F L) (u.op.obj X)]
  rw [← NatTrans.comp_app, ← toSheafify_naturality, NatTrans.comp_app]
  rw [← Category.assoc, Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app]

end sheafPullbackConstruction

namespace sheafPullback

/-- The canonical sheaf inverse image commutes with postcomposition by a
coefficient functor under the Kan-extension and sheafification comparison
hypotheses.

This is the comparison for a site presentation. For arbitrary morphisms of topoi,
the standard algebraic coefficients have presentation-independent image functors
and adjunctions in `Sites.Topos.Pointed`, `Abelian`, `Group`, `Monoid`,
`InternalRing`, `FixedModule`, and `LieAlgebra` (Stacks 00YV). -/
noncomputable def compSheafComposeIso
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F] :
    u.sheafPullback A J K ⋙ sheafCompose K F ≅
      sheafCompose J F ⋙ u.sheafPullback B J K :=
  isoWhiskerRight (sheafPullbackConstruction.sheafPullbackIso u A J K) (sheafCompose K F) ≪≫
    sheafPullbackConstruction.compSheafComposeIso u F J K ≪≫
    isoWhiskerLeft (sheafCompose J F)
      (sheafPullbackConstruction.sheafPullbackIso u B J K).symm

/-- The chosen coefficient comparison is compatible with both construction comparisons. -/
theorem compSheafComposeIso_hom_fac
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F]
    (P : Sheaf J A) :
    (compSheafComposeIso u F J K).hom.app P ≫
        (sheafPullbackConstruction.sheafPullbackIso u B J K).hom.app
          ((sheafCompose J F).obj P) =
      (sheafCompose K F).map ((sheafPullbackConstruction.sheafPullbackIso u A J K).hom.app P) ≫
        (sheafPullbackConstruction.compSheafComposeIso u F J K).hom.app P := by
  simp [compSheafComposeIso, Category.assoc]
  let i := sheafPullbackConstruction.sheafPullbackIso u B J K
  let a := (sheafCompose K F).map
    ((sheafPullbackConstruction.sheafPullbackIso u A J K).hom.app P)
  let b := (sheafPullbackConstruction.compSheafComposeIso u F J K).hom.app P
  let Q := (sheafCompose J F).obj P
  change a ≫ b ≫ (i.app Q).inv ≫ (i.app Q).hom = a ≫ b
  exact (congrArg (fun f ↦ a ≫ b ≫ f) (i.app Q).inv_hom_id).trans
    (congrArg (fun f ↦ a ≫ f) (Category.comp_id b))

set_option backward.isDefEq.respectTransparency false in
/-- Change of coefficients commutes with the unit of the canonical pullback adjunction. -/
theorem compSheafComposeIso_unit
    (u : C ⥤ D) (F : A ⥤ B) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ B, u.op.HasLeftKanExtension P]
    [F.PreservesLeftKanExtensions u.op]
    [HasWeakSheafify K A] [HasWeakSheafify K B]
    [J.HasSheafCompose F] [K.HasSheafCompose F] [K.PreservesSheafification F]
    (P : Sheaf J A) :
    whiskerRight ((Functor.sheafAdjunctionContinuous u A J K).unit.app P).hom F ≫
        whiskerLeft u.op ((compSheafComposeIso u F J K).hom.app P).hom =
      ((Functor.sheafAdjunctionContinuous u B J K).unit.app ((sheafCompose J F).obj P)).hom := by
  apply NatTrans.ext
  funext X
  let iA := sheafPullbackConstruction.sheafPullbackIso u A J K
  let iB := sheafPullbackConstruction.sheafPullbackIso u B J K
  let Q := (sheafCompose J F).obj P
  have hA := NatTrans.congr_app (sheafPullbackConstruction.sheafPullbackIso_unit u A J K P) X
  have hB := NatTrans.congr_app (sheafPullbackConstruction.sheafPullbackIso_unit u B J K Q) X
  have hc := congrArg (fun f ↦ f.hom.app (u.op.obj X)) (compSheafComposeIso_hom_fac u F J K P)
  have hu := NatTrans.congr_app
    (sheafPullbackConstruction.compSheafComposeIso_unit u F J K P) X
  change ((Functor.sheafAdjunctionContinuous u A J K).unit.app P).hom.app X ≫
      (iA.hom.app P).hom.app (u.op.obj X) =
    ((sheafPullbackConstruction.sheafAdjunctionContinuous u A J K).unit.app P).hom.app X at hA
  change ((Functor.sheafAdjunctionContinuous u B J K).unit.app Q).hom.app X ≫
      (iB.hom.app Q).hom.app (u.op.obj X) =
    ((sheafPullbackConstruction.sheafAdjunctionContinuous u B J K).unit.app Q).hom.app X at hB
  change ((compSheafComposeIso u F J K).hom.app P).hom.app (u.op.obj X) ≫
      (iB.hom.app Q).hom.app (u.op.obj X) =
    F.map ((iA.hom.app P).hom.app (u.op.obj X)) ≫
      ((sheafPullbackConstruction.compSheafComposeIso u F J K).hom.app P).hom.app (u.op.obj X) at hc
  change F.map (((sheafPullbackConstruction.sheafAdjunctionContinuous u A J K).unit.app P).hom.app X) ≫
      ((sheafPullbackConstruction.compSheafComposeIso u F J K).hom.app P).hom.app (u.op.obj X) =
    ((sheafPullbackConstruction.sheafAdjunctionContinuous u B J K).unit.app Q).hom.app X at hu
  change F.map (((Functor.sheafAdjunctionContinuous u A J K).unit.app P).hom.app X) ≫
      ((compSheafComposeIso u F J K).hom.app P).hom.app (u.op.obj X) =
    ((Functor.sheafAdjunctionContinuous u B J K).unit.app Q).hom.app X
  apply (cancel_mono ((iB.hom.app Q).hom.app (u.op.obj X))).1
  change
    (F.map (((Functor.sheafAdjunctionContinuous u A J K).unit.app P).hom.app X) ≫
      ((compSheafComposeIso u F J K).hom.app P).hom.app (u.op.obj X)) ≫
        (iB.hom.app Q).hom.app (u.op.obj X) = _
  rw [Category.assoc, hc, ← Category.assoc, ← F.map_comp, hA]
  exact hu.trans hB.symm

end sheafPullback

end CategoryTheory.Functor
