module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialMorphism
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek

/-!
# Total topos morphisms of fiberwise simplicial sites

A morphism of simplicial sites `α : F ⟶ F'` in the fiberwise presentation induces a
cocontinuous functor of total sites `Grothendieck.map α`, and hence a morphism of topoi
`h_total : Sh(C_total) ⟶ Sh(C'_total)`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

/-! The common comparison below is defined before either geometric presentation.
Its input is a cell of actual functors, not an assumed mixed isomorphism.
Invertibility is deliberately not asserted for an arbitrary square. -/
namespace CategoryTheory.Functor.TotalSiteRightKan

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  {A : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  [Category.{v₅} A]
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : i' ⋙ t ⟶ f ⋙ i)
variable [∀ P : C ⥤ A, i.HasRightKanExtension P]
  [∀ P : C' ⥤ A, i'.HasRightKanExtension P]

/-- Precomposition with the specified cell of site functors. -/
def restrictionCell :
    (whiskeringLeft D' D A).obj t ⋙ (whiskeringLeft C' D' A).obj i' ⟶
      (whiskeringLeft C D A).obj i ⋙ (whiskeringLeft C' C A).obj f where
  app P :=
    { app X := P.map (e.app X)
      naturality := fun X Y a => by
        change P.map (t.map (i'.map a)) ≫ P.map (e.app Y) =
          P.map (e.app X) ≫ P.map (i.map (f.map a))
        rw [← P.map_comp, ← P.map_comp]
        exact congrArg P.map (e.naturality a) }
  naturality {P Q} η := by
    ext X
    exact (η.naturality (e.app X)).symm

/-- The actual Beck–Chevalley map: the mate of restriction with the given cell.
No invertibility or choice of an isomorphism is used. -/
def comparison :
    i.ran ⋙ (whiskeringLeft D' D A).obj t ⟶
      (whiskeringLeft C' C A).obj f ⋙ i'.ran :=
  (mateEquiv (i.ranAdjunction A) (i'.ranAdjunction A) (restrictionCell i i' f t e)).natTrans

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison is characterized by the legs of the pointwise right-Kan cone. -/
theorem comparison_fac (P : C ⥤ A) (X : D') (c : StructuredArrow X i') :
    ((comparison i i' f t e).app P).app X ≫
        ((i'.ran.obj (f ⋙ P)).map c.hom ≫ (i'.ranCounit.app (f ⋙ P)).app c.right) =
      (i.ran.obj P).map (t.map c.hom ≫ e.app c.right) ≫
        (i.ranCounit.app P).app (f.obj c.right) := by
  have hn := ((comparison i i' f t e).app P).naturality c.hom
  have hc := congrArg (fun k => k.app c.right)
    (mateEquiv_counit (i.ranAdjunction A) (i'.ranAdjunction A)
      (restrictionCell i i' f t e) P)
  simp only [Functor.ranAdjunction_counit] at hc
  change ((comparison i i' f t e).app P).app (i'.obj c.right) ≫
      (i'.ranCounit.app (f ⋙ P)).app c.right =
    (i.ran.obj P).map (e.app c.right) ≫
      (i.ranCounit.app P).app (f.obj c.right) at hc
  change (i.ran.obj P).map (t.map c.hom) ≫
      ((comparison i i' f t e).app P).app (i'.obj c.right) =
    ((comparison i i' f t e).app P).app X ≫
      (i'.ran.obj (f ⋙ P)).map c.hom at hn
  rw [← Category.assoc, ← hn, Category.assoc, hc, ← Category.assoc, ← Functor.map_comp]

end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
section AbstractMates
variable {B₁ B₂ B₃ B₄ : Type*}
  [Category* B₁] [Category* B₂] [Category* B₃] [Category* B₄]
variable {L₁ L₁' : B₁ ⥤ B₂} {R₁ : B₂ ⥤ B₁}
  {L₂ L₂' : B₃ ⥤ B₄} {R₂ : B₄ ⥤ B₃}
  {G : B₁ ⥤ B₃} {H : B₂ ⥤ B₄}
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A mate is the transpose of its component followed by the source counit. -/
theorem mate_app_homEquiv (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (β : G ⋙ L₂ ⟶ L₁ ⋙ H) (P : B₂) :
    (mateEquiv a₁ a₂ β).app P =
      a₂.homEquiv _ _ (β.app (R₁.obj P) ≫ H.map (a₁.counit.app P)) := by
  simp [mateEquiv, Adjunction.homEquiv_unit, Functor.map_comp]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transporting both left adjoints by adjunction-compatible comparisons preserves mates. -/
theorem mate_transport (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (b₁ : L₁' ⊣ R₁) (b₂ : L₂' ⊣ R₂)
    (c₁ : L₁ ≅ L₁') (c₂ : L₂ ≅ L₂')
    (hc₁ : ∀ P, c₁.hom.app (R₁.obj P) ≫ b₁.counit.app P = a₁.counit.app P)
    (hc₂ : ∀ P Q (k : L₂'.obj P ⟶ Q),
      a₂.homEquiv P Q (c₂.hom.app P ≫ k) = b₂.homEquiv P Q k)
    (β : G ⋙ L₂' ⟶ L₁' ⋙ H) :
    (mateEquiv a₁ a₂
      (whiskerLeft G c₂.hom ≫ β ≫ whiskerRight c₁.inv H)).natTrans =
      (mateEquiv b₁ b₂ β).natTrans := by
  apply NatTrans.ext
  funext P
  rw [mate_app_homEquiv, mate_app_homEquiv]
  change a₂.homEquiv _ _
    ((c₂.hom.app _ ≫ β.app _ ≫ H.map (c₁.inv.app _)) ≫ H.map (a₁.counit.app P)) = _
  rw [← hc₁ P, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  exact hc₂ _ _ _
end AbstractMates
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe uD vD
variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [G.IsContinuous J K] [G.IsCocontinuous J K]
variable [∀ P : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cocontinuous-to-continuous comparison inverts the sheafification unit. -/
theorem cocontinuousComparison_toSheafify (P : Sheaf K (Type w)) :
    toSheafify J (G.op ⋙ P.obj) ≫
      ((CocontinuousPullback.comparison G J K).app P).hom = 𝟙 _ := by
  change toSheafify J (G.op ⋙ P.obj) ≫
    (((G.pushforwardContinuousSheafificationCompatibility (Type w) J K).hom.app P.obj).hom ≫
      whiskerLeft G.op (sheafificationIso P).inv.hom) = _
  rw [← Category.assoc, G.toSheafify_pullbackSheafificationCompatibility]
  change whiskerLeft G.op (sheafificationIso P).hom.hom ≫
    whiskerLeft G.op (sheafificationIso P).inv.hom = _
  rw [← whiskerLeft_comp]
  have h := congrArg (fun f => f.hom) (sheafificationIso P).hom_inv_id
  change (sheafificationIso P).hom.hom ≫ (sheafificationIso P).inv.hom = 𝟙 _ at h
  exact (congrArg (whiskerLeft G.op) h).trans (whiskerLeft_id _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical restriction comparison preserves the specified adjunction transposes. -/
theorem cocontinuousComparison_homEquiv (P : Sheaf K (Type w)) (Q : Sheaf J (Type w))
    (f : (G.sheafPushforwardContinuous (Type w) J K).obj P ⟶ Q) :
    (G.sheafPullbackCocontinuousAdjunction J K).homEquiv P Q
      ((CocontinuousPullback.comparison G J K).app P ≫ f) =
      (G.sheafAdjunctionCocontinuous (Type w) J K).homEquiv P Q f := by
  apply Sheaf.hom_ext
  rw [sheafPullbackCocontinuousAdjunction_homEquiv_hom J K G,
    G.sheafAdjunctionCocontinuous_homEquiv_apply_hom (Type w) J K]
  congr 1
  change toSheafify J (G.op ⋙ P.obj) ≫
    (((CocontinuousPullback.comparison G J K).app P).hom ≫ f.hom) = f.hom
  rw [← Category.assoc, cocontinuousComparison_toSheafify, Category.id_comp]
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  {A : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  [Category.{v₅} A]
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : i' ⋙ t ⟶ f ⋙ i)
variable [∀ P : C ⥤ A, i.HasRightKanExtension P]
  [∀ P : C' ⥤ A, i'.HasRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Beck–Chevalley map carries a Ran transpose to the transpose of the specified cell. -/
theorem comparison_transpose (P : C ⥤ A) (Q : D ⥤ A) (k : i ⋙ Q ⟶ P) :
    whiskerLeft t ((i.ranAdjunction A).homEquiv Q P k) ≫ (comparison i i' f t e).app P =
      (i'.ranAdjunction A).homEquiv (t ⋙ Q) (f ⋙ P)
        ((restrictionCell i i' f t e).app Q ≫ whiskerLeft f k) := by
  have hn := (comparison i i' f t e).naturality k
  change whiskerLeft t (i.ran.map k) ≫ (comparison i i' f t e).app P =
    (comparison i i' f t e).app (i ⋙ Q) ≫ i'.ran.map (whiskerLeft f k) at hn
  have hu := unit_mateEquiv (i.ranAdjunction A) (i'.ranAdjunction A)
    (restrictionCell i i' f t e) Q
  change whiskerLeft t ((i.ranAdjunction A).unit.app Q) ≫
      (comparison i i' f t e).app (i ⋙ Q) =
    (i'.ranAdjunction A).unit.app (t ⋙ Q) ≫ i'.ran.map ((restrictionCell i i' f t e).app Q) at hu
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change whiskerLeft t ((i.ranAdjunction A).unit.app Q ≫ i.ran.map k) ≫
    (comparison i i' f t e).app P = _
  rw [whiskerLeft_comp, Category.assoc, hn, ← Category.assoc, hu,
    Category.assoc, ← Functor.map_comp]

variable [∀ P : C' ⥤ A, f.HasRightKanExtension P]
  [∀ P : D' ⥤ A, t.HasRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition characterizes the mate of the common Beck–Chevalley comparison. -/
theorem comparison_doubleMate_transpose (P : C' ⥤ A) (Q : D ⥤ A)
    (k : (f ⋙ i) ⋙ Q ⟶ P) :
    (i.ranAdjunction A).homEquiv Q (f.ran.obj P)
        ((f.ranAdjunction A).homEquiv (i ⋙ Q) P k) ≫
      (mateEquiv (f.ranAdjunction A) (t.ranAdjunction A)
        (comparison i i' f t e)).app P =
    (t.ranAdjunction A).homEquiv Q (i'.ran.obj P)
      ((i'.ranAdjunction A).homEquiv (t ⋙ Q) P
        ((restrictionCell i i' f t e).app Q ≫ k)) := by
  have hm : (mateEquiv (f.ranAdjunction A) (t.ranAdjunction A)
      (comparison i i' f t e)).app P =
    (t.ranAdjunction A).homEquiv (i.ran.obj (f.ran.obj P)) (i'.ran.obj P)
      ((comparison i i' f t e).app (f.ran.obj P) ≫
        i'.ran.map ((f.ranAdjunction A).counit.app P)) := by
    exact mate_app_homEquiv _ _ _ _
  rw [hm, ← Adjunction.homEquiv_naturality_left]
  congr 1
  change whiskerLeft t ((i.ranAdjunction A).homEquiv Q (f.ran.obj P)
      ((f.ranAdjunction A).homEquiv (i ⋙ Q) P k)) ≫
      ((comparison i i' f t e).app (f.ran.obj P) ≫
        i'.ran.map ((f.ranAdjunction A).counit.app P)) = _
  rw [← Category.assoc, comparison_transpose,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [Category.assoc]
  congr 1
  exact ((f.ranAdjunction A).homEquiv (i ⋙ Q) P).symm_apply_apply k
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  {A : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  [Category.{v₅} A]
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : f ⋙ i ≅ i' ⋙ t)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable [i.IsCocontinuous J K] [i'.IsCocontinuous J' K']
  [f.IsContinuous J' J] [t.IsContinuous K' K]
variable [∀ P : Cᵒᵖ ⥤ A, i.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ A, i'.op.HasPointwiseRightKanExtension P]

/-- The common Beck–Chevalley map on sheaves, with the underlying presheaf map unchanged.
No invertibility is assumed for an arbitrary site square. -/
def sheafComparison :
    i.sheafPushforwardCocontinuous A J K ⋙ t.sheafPushforwardContinuous A K' K ⟶
      f.sheafPushforwardContinuous A J' J ⋙ i'.sheafPushforwardCocontinuous A J' K' where
  app P := ⟨(comparison i.op i'.op f.op t.op (NatIso.op e).hom).app P.obj⟩
  naturality {P Q} η := by
    apply Sheaf.hom_ext
    exact (comparison i.op i'.op f.op t.op (NatIso.op e).hom).naturality η.hom

/-- Forgetting sheaves recovers the specified presheaf Beck–Chevalley map. -/
@[simp]
theorem sheafComparison_app_hom (P : Sheaf J A) :
    ((sheafComparison i i' f t e J K J' K').app P).hom =
      (comparison i.op i'.op f.op t.op (NatIso.op e).hom).app P.obj := rfl

variable [f.IsCocontinuous J' J] [t.IsCocontinuous K' K]
variable [∀ P : C'ᵒᵖ ⥤ A, f.op.HasPointwiseRightKanExtension P]
  [∀ P : D'ᵒᵖ ⥤ A, t.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ A, (i' ⋙ t).op.HasPointwiseRightKanExtension P]

/-- The pushforward square of actual cocontinuous site functors and their specified cell. -/
def cocontinuousSquare :
    f.sheafPushforwardCocontinuous A J' J ⋙ i.sheafPushforwardCocontinuous A J K ≅
      i'.sheafPushforwardCocontinuous A J' K' ⋙ t.sheafPushforwardCocontinuous A K' K :=
  letI : (i' ⋙ t).IsCocontinuous J' K := isCocontinuous_comp i' t J' K'
  sheafPushforwardCocontinuousComp' J' J K f i e ≪≫
    (sheafPushforwardCocontinuousComp' J' K' K i' t (Iso.refl _)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cocontinuous pushforward square obeys the same transposition formula as the common mate. -/
theorem cocontinuousSquare_transpose (P : Sheaf J' A) (Q : Dᵒᵖ ⥤ A)
    (k : (f ⋙ i).op ⋙ Q ⟶ P.obj) :
    (i.op.ranAdjunction A).homEquiv Q (f.op.ran.obj P.obj)
        ((f.op.ranAdjunction A).homEquiv (i.op ⋙ Q) P.obj k) ≫
      ((cocontinuousSquare i i' f t e J K J' K').hom.app P).hom =
    (t.op.ranAdjunction A).homEquiv Q (i'.op.ran.obj P.obj)
      ((i'.op.ranAdjunction A).homEquiv (t.op ⋙ Q) P.obj
        ((restrictionCell i.op i'.op f.op t.op (NatIso.op e).hom).app Q ≫ k)) := by
  letI : (i' ⋙ t).IsCocontinuous J' K := isCocontinuous_comp i' t J' K'
  apply (cancel_mono
    ((sheafPushforwardCocontinuousComp' J' K' K i' t (Iso.refl _) (A := A)).hom.app P).hom).mp
  have h₁ := sheafPushforwardCocontinuousComp'_homEquiv J' J K f i e P Q k
  have h₂ := sheafPushforwardCocontinuousComp'_homEquiv J' K' K i' t (Iso.refl _) P Q
    ((restrictionCell i.op i'.op f.op t.op (NatIso.op e).hom).app Q ≫ k)
  change (_ ≫ (((sheafPushforwardCocontinuousComp' J' J K f i e).hom.app P).hom ≫
      ((sheafPushforwardCocontinuousComp' J' K' K i' t (Iso.refl _)).inv.app P).hom)) ≫ _ = _
  have hcancel := congrArg (fun k => k.hom)
    ((sheafPushforwardCocontinuousComp' J' K' K i' t (Iso.refl _) (A := A)).inv_hom_id_app P)
  change _ ≫ _ = 𝟙 _ at hcancel
  simp only [Category.assoc]
  rw [hcancel, Category.comp_id]
  have heq : ((whiskeringLeft _ _ A).mapIso (NatIso.op e.symm)).inv.app Q ≫ k =
      ((whiskeringLeft _ _ A).mapIso (NatIso.op (Iso.refl (i' ⋙ t)).symm)).inv.app Q ≫
        (restrictionCell i.op i'.op f.op t.op (NatIso.op e).hom).app Q ≫ k := by
    have he : ((whiskeringLeft _ _ A).mapIso
        (NatIso.op (Iso.refl (i' ⋙ t)).symm)).inv.app Q = 𝟙 _ := by simp
    rw [he, Category.id_comp]
    apply congrArg (fun l => l ≫ k)
    apply NatTrans.ext
    funext X
    rfl
  exact h₁.trans ((congrArg
    (fun l => ((i' ⋙ t).op.ranAdjunction A).homEquiv Q P.obj l) heq).trans h₂.symm)

omit [∀ P : C'ᵒᵖ ⥤ A, (i' ⋙ t).op.HasPointwiseRightKanExtension P] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting sheaves commutes with mating along restriction adjunctions. -/
theorem sheafComparison_mate_hom (P : Sheaf J' A) :
    ((mateEquiv (f.sheafAdjunctionCocontinuous A J' J)
      (t.sheafAdjunctionCocontinuous A K' K)
      (sheafComparison i i' f t e J K J' K')).app P).hom =
    (mateEquiv (f.op.ranAdjunction A) (t.op.ranAdjunction A)
      (comparison i.op i'.op f.op t.op (NatIso.op e).hom)).app P.obj := by
  rw [mate_app_homEquiv, mate_app_homEquiv,
    t.sheafAdjunctionCocontinuous_homEquiv_apply_hom A K' K]
  congr 1
  change (comparison i.op i'.op f.op t.op (NatIso.op e).hom).app (f.op.ran.obj P.obj) ≫
    i'.op.ran.map (((f.sheafAdjunctionCocontinuous A J' J).counit.app P).hom) = _
  rw [f.sheafAdjunctionCocontinuous_counit_app_hom A J' J]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The common sheaf comparison has the canonical cocontinuous pushforward square as its mate. -/
theorem sheafComparison_mate :
    (mateEquiv (f.sheafAdjunctionCocontinuous A J' J)
      (t.sheafAdjunctionCocontinuous A K' K)
      (sheafComparison i i' f t e J K J' K')).natTrans =
      (cocontinuousSquare i i' f t e J K J' K').hom := by
  apply NatTrans.ext
  funext P
  apply Sheaf.hom_ext
  rw [sheafComparison_mate_hom]
  apply Adjunction.homEquiv_hom_ext (i.op.ranAdjunction A)
  intro Q k
  change i.op ⋙ Q ⟶ f.op.ran.obj P.obj at k
  have h := comparison_doubleMate_transpose i.op i'.op f.op t.op (NatIso.op e).hom P.obj Q
    (((f.op.ranAdjunction A).homEquiv (i.op ⋙ Q) P.obj).symm k)
  have h' := cocontinuousSquare_transpose i i' f t e J K J' K' P Q
    (((f.op.ranAdjunction A).homEquiv (i.op ⋙ Q) P.obj).symm k)
  rw [Equiv.apply_symm_apply] at h h'
  exact h.trans h'.symm
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan


section ComparisonCounit
universe uD vD
variable {C : Type u} {D : Type uD} [Category.{v} C] [Category.{vD} D]
variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [G.IsContinuous J K] [G.IsCocontinuous J K]
variable [∀ P : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical restriction comparison intertwines the two specified counits. -/
theorem cocontinuousComparison_counit (P : Sheaf J (Type w)) :
    (CocontinuousPullback.comparison G J K).app
        ((G.sheafPushforwardCocontinuous (Type w) J K).obj P) ≫
      (G.sheafAdjunctionCocontinuous (Type w) J K).counit.app P =
      (G.sheafPullbackCocontinuousAdjunction J K).counit.app P := by
  apply ((G.sheafPullbackCocontinuousAdjunction J K).homEquiv _ _).injective
  rw [cocontinuousComparison_homEquiv]
  simp [Adjunction.homEquiv_unit]
end ComparisonCounit
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : f ⋙ i ≅ i' ⋙ t)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable [i.IsCocontinuous J K] [i'.IsCocontinuous J' K']
  [f.IsContinuous J' J] [t.IsContinuous K' K]
  [f.IsCocontinuous J' J] [t.IsCocontinuous K' K]
variable [∀ P : Cᵒᵖ ⥤ Type w, i.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, i'.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, f.op.HasPointwiseRightKanExtension P]
  [∀ P : D'ᵒᵖ ⥤ Type w, t.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, (i' ⋙ t).op.HasPointwiseRightKanExtension P]
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  [HasWeakSheafify J' (Type w)] [HasWeakSheafify K' (Type w)]

/-- The common Beck–Chevalley map transported to cocontinuous inverse images. -/
def cocontinuousMixedComparison :
    i.sheafPushforwardCocontinuous (Type w) J K ⋙
        t.sheafPullbackCocontinuous (Type w) K' K ⟶
      f.sheafPullbackCocontinuous (Type w) J' J ⋙
        i'.sheafPushforwardCocontinuous (Type w) J' K' :=
  whiskerLeft (i.sheafPushforwardCocontinuous (Type w) J K)
      (CocontinuousPullback.comparisonIso t K' K).hom ≫
    sheafComparison i i' f t e J K J' K' ≫
      whiskerRight (CocontinuousPullback.comparisonIso f J' J).inv
        (i'.sheafPushforwardCocontinuous (Type w) J' K')

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The transported common map is exactly the mate of the actual pushforward square. -/
theorem cocontinuousMixedComparison_eq_mate :
    cocontinuousMixedComparison i i' f t e J K J' K' =
      ((mateEquiv (f.sheafPullbackCocontinuousAdjunction J' J)
        (t.sheafPullbackCocontinuousAdjunction K' K)).symm
        (cocontinuousSquare i i' f t e J K J' K').hom).natTrans := by
  apply (mateEquiv (f.sheafPullbackCocontinuousAdjunction J' J)
    (t.sheafPullbackCocontinuousAdjunction K' K)).injective
  rw [Equiv.apply_symm_apply]
  change (mateEquiv (f.sheafPullbackCocontinuousAdjunction J' J)
    (t.sheafPullbackCocontinuousAdjunction K' K)
    (cocontinuousMixedComparison i i' f t e J K J' K')).natTrans = _
  rw [cocontinuousMixedComparison,
    mate_transport _ _
      (f.sheafAdjunctionCocontinuous (Type w) J' J)
      (t.sheafAdjunctionCocontinuous (Type w) K' K)
      (CocontinuousPullback.comparisonIso f J' J)
      (CocontinuousPullback.comparisonIso t K' K)
      (cocontinuousComparison_counit f J' J)
      (cocontinuousComparison_homEquiv t K' K)]
  exact sheafComparison_mate i i' f t e J K J' K'
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : f ⋙ i ≅ i' ⋙ t)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable [i.IsCocontinuous J K] [i'.IsCocontinuous J' K']
  [f.IsCocontinuous J' J] [t.IsCocontinuous K' K]
variable [∀ P : Cᵒᵖ ⥤ Type w, i.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, i'.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, f.op.HasPointwiseRightKanExtension P]
  [∀ P : D'ᵒᵖ ⥤ Type w, t.op.HasPointwiseRightKanExtension P]
  [∀ P : C'ᵒᵖ ⥤ Type w, (i' ⋙ t).op.HasPointwiseRightKanExtension P]
variable [HasWeakSheafify J (Type w)]
  [HasWeakSheafify J' (Type w)] [HasWeakSheafify K' (Type w)]

/-- The inverse-image square of the actual cocontinuous site functors, obtained from their pushforward square. -/
def cocontinuousInverseImageSquare :
    i.sheafPullbackCocontinuous (Type w) J K ⋙
        f.sheafPullbackCocontinuous (Type w) J' J ≅
      t.sheafPullbackCocontinuous (Type w) K' K ⋙
        i'.sheafPullbackCocontinuous (Type w) J' K' :=
  Adjunction.leftAdjointUniq
    (((i.sheafPullbackCocontinuousAdjunction J K).comp
        (f.sheafPullbackCocontinuousAdjunction J' J)).ofNatIsoRight
      (cocontinuousSquare i i' f t e J K J' K'))
    ((t.sheafPullbackCocontinuousAdjunction K' K).comp
      (i'.sheafPullbackCocontinuousAdjunction J' K'))
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
variable {B : Type*} [Category* B] {X X' Y Y' : B}
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse laws survive transport through the specified endpoint isomorphisms. -/
theorem inverse_laws_of_conjugate (a : X ≅ X') (b : Y ≅ Y')
    (f : X' ⟶ Y') (g : Y' ⟶ X')
    (h : (a.hom ≫ f ≫ b.inv) ≫ (b.hom ≫ g ≫ a.inv) = 𝟙 _ ∧
      (b.hom ≫ g ≫ a.inv) ≫ (a.hom ≫ f ≫ b.inv) = 𝟙 _) :
    f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  constructor
  · have h₁ := h.1
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h₁
    apply (cancel_epi a.hom).mp
    apply (cancel_mono a.inv).mp
    simpa only [Category.assoc, Category.comp_id, Iso.hom_inv_id] using h₁
  · have h₂ := h.2
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h₂
    apply (cancel_epi b.hom).mp
    apply (cancel_mono b.inv).mp
    simpa only [Category.assoc, Category.comp_id, Iso.hom_inv_id] using h₂
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Functor.TotalSiteRightKan
universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄} {A : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D'] [Category.{v₅} A]
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : f ⋙ i ≅ i' ⋙ t)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable [i.IsContinuous J K] [i'.IsContinuous J' K']
  [f.IsContinuous J' J] [t.IsContinuous K' K]
/-- The restriction square of actual continuous site functors and their specified cell. -/
def continuousSquare :
    t.sheafPushforwardContinuous A K' K ⋙ i'.sheafPushforwardContinuous A J' K' ≅
      i.sheafPushforwardContinuous A J K ⋙ f.sheafPushforwardContinuous A J' J :=
  letI : (f ⋙ i).IsContinuous J' K := isContinuous_comp f i J' J K
  sheafPushforwardContinuousComp' e.symm A J' K' K ≪≫
    (sheafPushforwardContinuousComp f i A J' J K).symm
end CategoryTheory.Functor.TotalSiteRightKan

namespace CategoryTheory.Grothendieck

section FiberRan

variable {F F' : SimplicialObject Cat.{v, u}} (α : F ⟶ F')
variable {A : Type (w + 1)} [Category.{w} A]
variable (n : SimplexCategory) (P : (Grothendieck F)ᵒᵖ ⥤ A)
variable [∀ Q : (Grothendieck F)ᵒᵖ ⥤ A,
  (Grothendieck.map α).op.HasPointwiseRightKanExtension Q]
variable [∀ Q : (F.obj (op n))ᵒᵖ ⥤ A,
  (α.app (op n)).toFunctor.op.HasPointwiseRightKanExtension Q]

/-- Presheaf Beck–Chevalley comparison of the actual total/fiber square.
The cell is induced by naturality of `α` via `ιCompMap`. -/
def fiberRightKanComparison :
    (Grothendieck.map α).op.ran ⋙
        (Functor.whiskeringLeft _ _ A).obj (ι F' (op n)).op ⟶
      (Functor.whiskeringLeft _ _ A).obj (ι F (op n)).op ⋙
        (α.app (op n)).toFunctor.op.ran :=
  Functor.TotalSiteRightKan.comparison (Grothendieck.map α).op
    (α.app (op n)).toFunctor.op (ι F (op n)).op (ι F' (op n)).op
    (NatIso.op (Grothendieck.ιCompMap α (op n))).hom

/-- Extend a fiber comma-cone to the total comma category. For an arrow
`v_total(X) ⟶ (n,U)`, first use its fiber part, transported by naturality of `α`,
then restrict along `X ⟶ (n,F(b)(X))`. No comma objects are selected. -/
def fiberRanExtensionLeg (U : (F'.obj (op n))ᵒᵖ)
    (c : StructuredArrow ((ι F' (op n)).op.obj U) (Grothendieck.map α).op) :
    ((α.app (op n)).toFunctor.op.ran.obj ((ι F (op n)).op ⋙ P)).obj U ⟶
      P.obj c.right :=
  let b := c.hom.unop.base
  let V := (F.map b).toFunctor.obj c.right.unop.fiber
  let f : (α.app (op n)).toFunctor.obj V ⟶ U.unop :=
    (eqToHom (α.naturality b)).toNatTrans.app c.right.unop.fiber ≫ c.hom.unop.fiber
  ((α.app (op n)).toFunctor.op.ran.obj ((ι F (op n)).op ⋙ P)).map f.op ≫
    ((α.app (op n)).toFunctor.op.ranCounit.app ((ι F (op n)).op ⋙ P)).app (op V) ≫
      P.map ((ιNatTrans b).app c.right.unop.fiber).op

/-- The transported legs respect morphisms in the total comma category. -/
theorem fiberRanExtensionLeg_naturality (U : (F'.obj (op n))ᵒᵖ)
    {c d : StructuredArrow ((ι F' (op n)).op.obj U) (Grothendieck.map α).op}
    (f : c ⟶ d) :
    fiberRanExtensionLeg α n P U c ≫ P.map f.right =
      fiberRanExtensionLeg α n P U d := by
  sorry

/-- The explicit cone extending the fiber right-Kan cone. -/
def fiberRanExtensionCone (U : (F'.obj (op n))ᵒᵖ) :
    Cone (StructuredArrow.proj ((ι F' (op n)).op.obj U) (Grothendieck.map α).op ⋙ P) where
  pt := ((α.app (op n)).toFunctor.op.ran.obj ((ι F (op n)).op ⋙ P)).obj U
  π :=
    { app := fiberRanExtensionLeg α n P U
      naturality := fun c d f => by
        change 𝟙 _ ≫ fiberRanExtensionLeg α n P U d =
          fiberRanExtensionLeg α n P U c ≫ P.map f.right
        rw [Category.id_comp]
        exact (fiberRanExtensionLeg_naturality α n P U f).symm }

/-- Lift the explicitly extended cone into the existing total right Kan extension. -/
def fiberRanInverseComponent (U : (F'.obj (op n))ᵒᵖ) :
    ((α.app (op n)).toFunctor.op.ran.obj ((ι F (op n)).op ⋙ P)).obj U ⟶
      ((Grothendieck.map α).op.ran.obj P).obj ((ι F' (op n)).op.obj U) :=
  ((Grothendieck.map α).op.isPointwiseRightKanExtensionRanCounit P
    ((ι F' (op n)).op.obj U)).lift (fiberRanExtensionCone α n P U)

/-- Naturality of the comma-cone lift in the fiber object and in the presheaf. -/
theorem fiberRanInverseComponent_naturality :
    (∀ {U V : (F'.obj (op n))ᵒᵖ} (f : U ⟶ V),
      ((α.app (op n)).toFunctor.op.ran.obj ((ι F (op n)).op ⋙ P)).map f ≫
          fiberRanInverseComponent α n P V =
        fiberRanInverseComponent α n P U ≫
          ((Grothendieck.map α).op.ran.obj P).map ((ι F' (op n)).op.map f)) ∧
    (∀ (Q : (Grothendieck F)ᵒᵖ ⥤ A) (η : P ⟶ Q) (U : (F'.obj (op n))ᵒᵖ),
      ((α.app (op n)).toFunctor.op.ran.map (Functor.whiskerLeft (ι F (op n)).op η)).app U ≫
          fiberRanInverseComponent α n Q U =
        fiberRanInverseComponent α n P U ≫
          ((Grothendieck.map α).op.ran.map η).app ((ι F' (op n)).op.obj U)) := by
  sorry

/-- Explicit presheaf inverse candidate for the fiber square, obtained by extending
its comma cones. Its definition uses neither invertibility nor a chosen comma object. -/
def fiberRightKanComparisonInverse :
    (Functor.whiskeringLeft _ _ A).obj (ι F (op n)).op ⋙
        (α.app (op n)).toFunctor.op.ran ⟶
      (Grothendieck.map α).op.ran ⋙
        (Functor.whiskeringLeft _ _ A).obj (ι F' (op n)).op where
  app P :=
    { app := fiberRanInverseComponent α n P
      naturality := fun _ _ a => (fiberRanInverseComponent_naturality α n P).1 a }
  naturality {P Q} η := by
    ext U
    exact (fiberRanInverseComponent_naturality α n P).2 Q η U

variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [IsFiberwiseSite F J] [IsFiberwiseSite F' J'] [IsFiberwiseMorphism J J' α]

/-- Restriction of the common presheaf Beck–Chevalley map to the actual fiber sheaves. -/
def fiberRestrictPushforward
    [(Grothendieck.map α).IsCocontinuous (topology F J) (topology F' J')] :
    (Grothendieck.map α).sheafPushforwardCocontinuous A (topology F J) (topology F' J') ⋙
        fiberRestrict F' J' A n ⟶
      fiberRestrict F J A n ⋙
        (α.app (op n)).toFunctor.sheafPushforwardCocontinuous A
          (J (op n)).toGrothendieck (J' (op n)).toGrothendieck :=
  Functor.TotalSiteRightKan.sheafComparison (Grothendieck.map α)
    (α.app (op n)).toFunctor (ι F (op n)) (ι F' (op n))
    (Grothendieck.ιCompMap α (op n)) (topology F J) (topology F' J')
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck

/-- The inverse mixed restriction map for any coefficients, obtained from the explicit
comma-cone lift on underlying presheaves. -/
def fiberRestrictPushforwardInverse
    [(Grothendieck.map α).IsCocontinuous (topology F J) (topology F' J')] :
    fiberRestrict F J A n ⋙
        (α.app (op n)).toFunctor.sheafPushforwardCocontinuous A
          (J (op n)).toGrothendieck (J' (op n)).toGrothendieck ⟶
      (Grothendieck.map α).sheafPushforwardCocontinuous A (topology F J) (topology F' J') ⋙
        fiberRestrict F' J' A n where
  app K := ⟨(fiberRightKanComparisonInverse α n).app K.obj⟩
  naturality {K L} η := by
    apply Sheaf.hom_ext
    exact (fiberRightKanComparisonInverse α n).naturality η.hom

end FiberRan

variable {F F' : SimplicialObject Cat.{v, u}}
variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [instF : IsFiberwiseSite F J] [instF' : IsFiberwiseSite F' J']
variable (α : F ⟶ F')
variable [hα : IsFiberwiseMorphism J J' α]
include instF instF' hα

namespace IsFiberwiseMorphism

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasSheafify (J' n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [HasSheafify (topology F' J') (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [HasWeakSheafify (topology F' J') (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F'.obj (op n))ᵒᵖ ⥤ Type w, (ι F' (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F'.obj (op n))ᵒᵖ ⥤ Type w, (ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n (P : (F.obj n)ᵒᵖ ⥤ Type w),
    ((α.app n).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Grothendieck F)ᵒᵖ ⥤ Type w, (Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    ((α.app (op n)).toFunctor ⋙ ι F' (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    (ι F (op n) ⋙ Grothendieck.map α).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J' n).toGrothendieck (Type w)]

/-- `v_total` is cocontinuous for the total topologies generated by coverings within each fiber. -/
instance instTotalFunctorIsCocontinuous :
    (Grothendieck.map α).IsCocontinuous (topology F J) (topology F' J') :=
  sorry

/-- The composite `ι F (op n) ⋙ v_total` is cocontinuous. -/
instance instTotalFunctorCompιIsCocontinuous (n : SimplexCategory) :
    (ι F (op n) ⋙ Grothendieck.map α).IsCocontinuous
      (J (op n)).toGrothendieck (topology F' J') :=
  isCocontinuous_comp (ι F (op n)) (Grothendieck.map α)
    (J (op n)).toGrothendieck (topology F J)

/-- The composite `v_n ⋙ ι F' (op n)` is cocontinuous. -/
instance instComponentCompιIsCocontinuous (n : SimplexCategory) :
    ((α.app (op n)).toFunctor ⋙ ι F' (op n)).IsCocontinuous
      (J (op n)).toGrothendieck (topology F' J') :=
  isCocontinuous_comp (α.app (op n)).toFunctor (ι F' (op n))
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck

/-- The morphism of topoi `h_total : Sh(C_total) ⟶ Sh(C'_total)` presented by
`Grothendieck.map α`. -/
def total : MorphismOfTopoiIn (topology F' J') (topology F J) :=
  (Grothendieck.map α).morphismOfTopoiInOfCocontinuous (topology F J) (topology F' J')

/-- Inverse image of `total` is cocontinuous sheaf pullback along `v_total`. -/
theorem total_inverseImage :
    (total J J' α).inverseImage =
      (Grothendieck.map α).sheafPullbackCocontinuous (Type w) (topology F J) (topology F' J') :=
  rfl

/-- Direct image of `total` is cocontinuous sheaf pushforward along `v_total`. -/
theorem total_pushforward :
    (total J J' α).pushforward =
      (Grothendieck.map α).sheafPushforwardCocontinuous (Type w) (topology F J) (topology F' J') :=
  rfl

/-- Cocontinuous pushforward comparison of the site square `ιCompMap`. -/
def totalFunctor_comp_ι_pushforward (n : SimplexCategory) :
    (ι F (op n)).sheafPushforwardCocontinuous (Type w)
        (J (op n)).toGrothendieck (topology F J) ⋙
      (Grothendieck.map α).sheafPushforwardCocontinuous (Type w)
        (topology F J) (topology F' J') ≅
      ((α.app (op n)).toFunctor).sheafPushforwardCocontinuous (Type w)
        (J (op n)).toGrothendieck (J' (op n)).toGrothendieck ⋙
      (ι F' (op n)).sheafPushforwardCocontinuous (Type w)
        (J' (op n)).toGrothendieck (topology F' J') :=
  Functor.TotalSiteRightKan.cocontinuousSquare (Grothendieck.map α)
    (α.app (op n)).toFunctor (ι F (op n)) (ι F' (op n))
    (Grothendieck.ιCompMap α (op n)) (topology F J) (topology F' J')
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck

/-- Inverse images commute with the degree-`n` morphisms of topoi:
`g_n⁻¹ ∘ h_total⁻¹ ≅ h_n⁻¹ ∘ (g'_n)⁻¹`. -/
def inverseImage_comp (n : SimplexCategory) :
    (total J J' α).inverseImage ⋙ (fiberMorphism F J n).inverseImage ≅
      (fiberMorphism F' J' n).inverseImage ⋙ (topos J J' α n).inverseImage :=
  Functor.TotalSiteRightKan.cocontinuousInverseImageSquare (Grothendieck.map α)
    (α.app (op n)).toFunctor (ι F (op n)) (ι F' (op n))
    (Grothendieck.ιCompMap α (op n)) (topology F J) (topology F' J')
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck

/-- Mate of the cocontinuous pushforward square `ιCompMap` along `g_n` and `g'_n`. -/
def restrict_pushforward_mate (n : SimplexCategory) :
    (total J J' α).pushforward ⋙ (fiberMorphism F' J' n).inverseImage ⟶
      (fiberMorphism F J n).inverseImage ⋙ (topos J J' α n).pushforward :=
  (mateEquiv (fiberMorphism F J n).adjunction (fiberMorphism F' J' n).adjunction).symm
    (totalFunctor_comp_ι_pushforward J J' α n).hom

/-- The inverse mixed map, with cocontinuous pullback identified with restriction. -/
def restrict_pushforward_inverse (n : SimplexCategory) :
    (fiberMorphism F J n).inverseImage ⋙ (topos J J' α n).pushforward ⟶
      (total J J' α).pushforward ⋙ (fiberMorphism F' J' n).inverseImage :=
  Functor.whiskerRight (fiberInverseImageIso F J n).hom (topos J J' α n).pushforward ≫
    fiberRestrictPushforwardInverse α n J J' ≫
      Functor.whiskerLeft (total J J' α).pushforward (fiberInverseImageIso F' J' n).inv

/-- The comma-cone lift is inverse to the canonical mixed mate. -/
theorem restrict_pushforward_inverse_laws (n : SimplexCategory) :
    restrict_pushforward_mate J J' α n ≫ restrict_pushforward_inverse J J' α n = 𝟙 _ ∧
      restrict_pushforward_inverse J J' α n ≫ restrict_pushforward_mate J J' α n = 𝟙 _ := by
  sorry

omit [HasSheafify (topology F' J') (Type w)]
  [∀ n (P : (F.obj (op n))ᵒᵖ ⥤ Type w), (ι F (op n)).op.HasLeftKanExtension P]
  [∀ n (P : (F'.obj (op n))ᵒᵖ ⥤ Type w), (ι F' (op n)).op.HasLeftKanExtension P]
  [∀ n (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    (ι F (op n) ⋙ Grothendieck.map α).op.HasPointwiseRightKanExtension P] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The original topos mate is the common sheaf Beck–Chevalley map under the canonical restriction comparisons. -/
theorem restrict_pushforward_mate_eq_comparison (n : SimplexCategory) :
    restrict_pushforward_mate J J' α n =
      Functor.whiskerLeft (total J J' α).pushforward (fiberInverseImageIso F' J' n).hom ≫
        fiberRestrictPushforward α n J J' ≫
          Functor.whiskerRight (fiberInverseImageIso F J n).inv (topos J J' α n).pushforward := by
  exact (Functor.TotalSiteRightKan.cocontinuousMixedComparison_eq_mate
    (Grothendieck.map α) (α.app (op n)).toFunctor (ι F (op n)) (ι F' (op n))
    (Grothendieck.ιCompMap α (op n)) (topology F J) (topology F' J')
    (J (op n)).toGrothendieck (J' (op n)).toGrothendieck).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The existing topos inverse laws give inverse laws for the common sheaf maps. -/
theorem fiberRestrictPushforward_inverse_laws (n : SimplexCategory) :
    fiberRestrictPushforward (A := Type w) α n J J' ≫ fiberRestrictPushforwardInverse (A := Type w) α n J J' = 𝟙 _ ∧
      fiberRestrictPushforwardInverse (A := Type w) α n J J' ≫ fiberRestrictPushforward (A := Type w) α n J J' = 𝟙 _ := by
  apply Functor.TotalSiteRightKan.inverse_laws_of_conjugate
    (Functor.isoWhiskerLeft (total J J' α).pushforward (fiberInverseImageIso F' J' n))
    (Functor.isoWhiskerRight (fiberInverseImageIso F J n) (topos J J' α n).pushforward)
  have h := restrict_pushforward_inverse_laws J J' α n
  rw [restrict_pushforward_mate_eq_comparison] at h
  exact h

/-- The canonical fiber Beck–Chevalley isomorphism, with the explicit comma-cone inverse. -/
def fiberRestrictPushforwardIso (n : SimplexCategory) :
    (total J J' α).pushforward ⋙ fiberRestrict F' J' (Type w) n ≅
      fiberRestrict F J (Type w) n ⋙ (topos J J' α n).pushforward where
  hom := fiberRestrictPushforward α n J J'
  inv := fiberRestrictPushforwardInverse α n J J'
  hom_inv_id := (fiberRestrictPushforward_inverse_laws J J' α n).1
  inv_hom_id := (fiberRestrictPushforward_inverse_laws J J' α n).2

/-- The mixed identity `(g'_n)⁻¹ ∘ h_total,* ≅ h_n,* ∘ g_n⁻¹`, with explicit inverse. -/
def restrict_pushforward (n : SimplexCategory) :
    (total J J' α).pushforward ⋙ (fiberMorphism F' J' n).inverseImage ≅
      (fiberMorphism F J n).inverseImage ⋙ (topos J J' α n).pushforward :=
  Functor.isoWhiskerLeft (total J J' α).pushforward (fiberInverseImageIso F' J' n) ≪≫
    fiberRestrictPushforwardIso J J' α n ≪≫
      (Functor.isoWhiskerRight (fiberInverseImageIso F J n) (topos J J' α n).pushforward).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The transported canonical isomorphism retains the original mate as its forward map. -/
theorem restrict_pushforward_hom (n : SimplexCategory) :
    (restrict_pushforward J J' α n).hom = restrict_pushforward_mate J J' α n := by
  simpa only [restrict_pushforward, fiberRestrictPushforwardIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_inv, Category.assoc]
    using (restrict_pushforward_mate_eq_comparison J J' α n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The transported canonical isomorphism retains the explicit original inverse. -/
theorem restrict_pushforward_inv (n : SimplexCategory) :
    (restrict_pushforward J J' α n).inv = restrict_pushforward_inverse J J' α n := by
  simp only [restrict_pushforward, restrict_pushforward_inverse, Iso.trans_inv, Iso.symm_inv,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Category.assoc]
  rfl

/-- The mixed mate of `ιCompMap` is invertible, with the displayed inverse. -/
instance restrict_pushforward_mate_isIso (n : SimplexCategory) :
    IsIso (restrict_pushforward_mate J J' α n) := by
  rw [← restrict_pushforward_hom J J' α n]
  infer_instance

/-- Taking left adjoints of the mixed restriction identity yields
`h_total⁻¹ ∘ (g'_n)^{Sh}_! ≅ g^{Sh}_{n!} ∘ h_n⁻¹`. -/
def lowerShriek_comp (n : SimplexCategory) :
    fiberSheafLowerShriek F' J' n ⋙ (total J J' α).inverseImage ≅
      (topos J J' α n).inverseImage ⋙ fiberSheafLowerShriek F J n :=
  Adjunction.leftAdjointUniq
    ((Adjunction.comp (fiberSheafLowerShriek_adjunction F' J' n)
        ((Grothendieck.map α).sheafPullbackCocontinuousAdjunction
          (topology F J) (topology F' J'))).ofNatIsoRight
      (Functor.isoWhiskerLeft ((total J J' α).pushforward)
          (fiberInverseImageIso F' J' n).symm ≪≫
        restrict_pushforward J J' α n ≪≫
        Functor.isoWhiskerRight (fiberInverseImageIso F J n)
          (topos J J' α n).pushforward))
    (Adjunction.comp
      ((α.app (op n)).toFunctor.sheafPullbackCocontinuousAdjunction
        (J (op n)).toGrothendieck (J' (op n)).toGrothendieck)
      (fiberSheafLowerShriek_adjunction F J n))

end IsFiberwiseMorphism

end CategoryTheory.Grothendieck

