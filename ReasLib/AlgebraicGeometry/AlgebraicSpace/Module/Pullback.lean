module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Functoriality

/-!
# Identity and composition of module pullbacks on algebraic spaces

Module pullback along an identity (resp. a composite) of morphisms of algebraic spaces is
identified with the identity functor (resp. the composite of the pullbacks), as the left-adjoint
mate of an explicit comparison of module pushforwards on underlying type-valued sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Functor
open Opposite AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace CategoryTheory.Adjunction

section
variable {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

set_option backward.isDefEq.respectTransparency false in
/-- Hom transposition of the mate of a given natural transformation. -/
theorem geometricMate_homEquiv (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (t : R₁ ⟶ R₂) (X : C) (Y : D) (f : L₁.obj X ⟶ Y) :
    a₂.homEquiv X Y (((conjugateEquiv a₁ a₂).symm t).app X ≫ f) =
      a₁.homEquiv X Y f ≫ t.app Y := by
  rw [a₂.homEquiv_naturality_right, a₂.homEquiv_unit,
    ← unit_conjugateEquiv_symm a₁ a₂ t X, Category.assoc,
    ← t.naturality f, ← Category.assoc, ← a₁.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
/-- Hom transposition reverses a specified isomorphism and its mate. -/
theorem geometricMate_inv_homEquiv (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (e : L₂ ≅ L₁) (d : R₁ ≅ R₂)
    (he : ∀ (X : C) (Y : D) (f : L₁.obj X ⟶ Y),
      a₂.homEquiv X Y (e.hom.app X ≫ f) = a₁.homEquiv X Y f ≫ d.hom.app Y)
    (X : C) (Y : D) (f : L₂.obj X ⟶ Y) :
    a₁.homEquiv X Y (e.inv.app X ≫ f) = a₂.homEquiv X Y f ≫ d.inv.app Y := by
  have h := congrArg (fun q ↦ q ≫ d.inv.app Y) (he X Y (e.inv.app X ≫ f))
  simpa only [Iso.hom_inv_id_app_assoc, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport uses the same equality on the right adjoints, reversed. -/
theorem geometricMate_transport_homEquiv {I : Sort*}
    (L : I → C ⥤ D) (R : I → D ⥤ C) (a : ∀ i, L i ⊣ R i)
    {i j : I} (e : i = j) (X : C) (Y : D) (f : (L j).obj X ⟶ Y) :
    (a i).homEquiv X Y ((eqToIso (congrArg L e)).hom.app X ≫ f) =
      (a j).homEquiv X Y f ≫ (eqToIso (congrArg R e)).inv.app Y := by
  cases e
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Identity presentation transport does not change a transpose. -/
theorem geometricMate_reflLeft_homEquiv (a : L₁ ⊣ R₁)
    (X : C) (Y : D) (h : L₁.obj X ⟶ Y) :
    (a.ofNatIsoLeft (Iso.refl L₁).symm).homEquiv X Y h = a.homEquiv X Y h := by
  rw [homEquiv_ofNatIsoLeft_apply]
  simp only [Iso.symm_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
end

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ : C ⥤ D} {F₂ : D ⥤ E} {F : C ⥤ E}
    {G₁ : D ⥤ C} {G₂ : E ⥤ D} {G : E ⥤ C}
    (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a : F ⊣ G)

set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison is transposed using its specified right comparison. -/
theorem geometricMate_comp_homEquiv (e : G₂ ⋙ G₁ ≅ G)
    (X : C) (Y : E) (f : F.obj X ⟶ Y) :
    a₁.homEquiv X _ (a₂.homEquiv _ Y
      ((leftAdjointCompIso a₁ a₂ a e).hom.app X ≫ f)) =
      a.homEquiv X Y f ≫ e.inv.app Y := by
  have h := geometricMate_homEquiv a (a₁.comp a₂) e.inv X Y f
  rw [comp_homEquiv] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Inverse composition is the inverse-law consequence of composition transposition. -/
theorem geometricMate_comp_inv_homEquiv (e : G₂ ⋙ G₁ ≅ G)
    (X : C) (Y : E) (f : (F₁ ⋙ F₂).obj X ⟶ Y) :
    a.homEquiv X Y ((leftAdjointCompIso a₁ a₂ a e).inv.app X ≫ f) =
      a₁.homEquiv X _ (a₂.homEquiv _ Y f) ≫ e.hom.app Y := by
  have h := congrArg (fun q ↦ q ≫ e.hom.app Y)
    (geometricMate_comp_homEquiv a₁ a₂ a e X Y
      ((leftAdjointCompIso a₁ a₂ a e).inv.app X ≫ f))
  simpa only [Iso.hom_inv_id_app_assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id] using h.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition mate sends the composite unit to the
successive units followed by its specified right-adjoint comparison. -/
theorem geometricMate_comp_inv_unit (e : G₂ ⋙ G₁ ≅ G) (X : C) :
    a.unit.app X ≫ G.map ((leftAdjointCompIso a₁ a₂ a e).inv.app X) =
      a₁.unit.app X ≫ G₁.map (a₂.unit.app (F₁.obj X)) ≫
        e.hom.app (F₂.obj (F₁.obj X)) := by
  have h := unit_conjugateEquiv (a₁.comp a₂) a
    (leftAdjointCompIso a₁ a₂ a e).inv X
  rw [conjugateEquiv_leftAdjointCompIso_inv, comp_unit_app] at h
  exact h.symm.trans (Category.assoc (a₁.unit.app X)
    (G₁.map (a₂.unit.app (F₁.obj X))) (e.hom.app (F₂.obj (F₁.obj X))))

/-- Undoing the right comparison of a composite adjunction leaves its two
successive transposes. -/
theorem geometricMate_composite_homEquiv (e : G₂ ⋙ G₁ ≅ G)
    (X : C) (Y : E) (h : F₂.obj (F₁.obj X) ⟶ Y) :
    (((a₁.comp a₂).ofNatIsoRight e).ofNatIsoLeft (Iso.refl _).symm).homEquiv X Y h ≫
        e.inv.app Y = a₁.homEquiv X _ (a₂.homEquiv _ Y h) := by
  rw [geometricMate_reflLeft_homEquiv, homEquiv_ofNatIsoRight_apply,
    comp_homEquiv, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the transported composite transpose is obtained by
successively applying the two inverse Hom equivalences, after the specified
right-adjoint comparison. -/
theorem geometricMate_composite_inverse (e : G₂ ⋙ G₁ ≅ G)
    (X : C) (Y : E) (t : X ⟶ G.obj Y) :
    (((((a₁.comp a₂).ofNatIsoRight e).ofNatIsoLeft
      (Iso.refl _).symm).homEquiv X Y).symm t) =
      (a₂.homEquiv _ Y).symm
        ((a₁.homEquiv X _).symm (t ≫ e.inv.app Y)) := by
  apply ((((a₁.comp a₂).ofNatIsoRight e).ofNatIsoLeft
    (Iso.refl _).symm).homEquiv X Y).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_mono (e.inv.app Y)).1
  rw [geometricMate_composite_homEquiv]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The scalar unit of the second adjunction is computed by the inverse
mate for the first one, using the specified composite right comparison. -/
theorem geometricMate_composite_scalarUnit (e : G₂ ⋙ G₁ ≅ G)
    (X : C) (Y : E) (h : F₂.obj (F₁.obj X) ⟶ Y) :
    a₂.unit.app (F₁.obj X) ≫ G₂.map h =
      (a₁.homEquiv X _).symm
        (((((a₁.comp a₂).ofNatIsoRight e).ofNatIsoLeft
          (Iso.refl _).symm).homEquiv X Y h) ≫ e.inv.app Y) := by
  apply (a₁.homEquiv X _).injective
  rw [Equiv.apply_symm_apply]
  exact (geometricMate_composite_homEquiv a₁ a₂ e X Y h).symm
end

section
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {F₁ : C ⥤ D} {F₂ : D ⥤ E} {F₃ : C ⥤ F} {F₄ : F ⥤ E}
    {G₁ : D ⥤ C} {G₂ : E ⥤ D} {G₃ : F ⥤ C} {G₄ : E ⥤ F}
    (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a₃ : F₃ ⊣ G₃) (a₄ : F₄ ⊣ G₄)
    {I : Sort*} (L : I → C ⥤ E) (R : I → E ⥤ C) (a : ∀ i, L i ⊣ R i)
    {i j : I} (h : i = j) (e₁ : G₂ ⋙ G₁ ≅ R i) (e₂ : G₄ ⋙ G₃ ≅ R j)

set_option backward.isDefEq.respectTransparency false in
/-- Three canonical factors around a square transpose without unfolding the adjunctions. -/
theorem geometricMate_square_homEquiv (X : C) (Y : E)
    (f : (F₃ ⋙ F₄).obj X ⟶ Y) :
    a₁.homEquiv X _ (a₂.homEquiv _ Y
      (((leftAdjointCompIso a₁ a₂ (a i) e₁).app X ≪≫
        (eqToIso (congrArg L h)).app X ≪≫
        ((leftAdjointCompIso a₃ a₄ (a j) e₂).app X).symm).hom ≫ f)) =
      a₃.homEquiv X _ (a₄.homEquiv _ Y f) ≫ e₂.hom.app Y ≫
        (eqToIso (congrArg R h)).inv.app Y ≫ e₁.inv.app Y := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [geometricMate_comp_homEquiv a₁ a₂ (a i) e₁,
    geometricMate_transport_homEquiv L R a h,
    geometricMate_comp_inv_homEquiv a₃ a₄ (a j) e₂]
  simp only [Category.assoc]

/-- The comparison determined by composition, equality transport, and inverse composition. -/
noncomputable def geometricMate_squareIso (X : C) :
    F₂.obj (F₁.obj X) ≅ F₄.obj (F₃.obj X) :=
  (leftAdjointCompIso a₁ a₂ (a i) e₁).app X ≪≫
    (eqToIso (congrArg L h)).app X ≪≫
      ((leftAdjointCompIso a₃ a₄ (a j) e₂).app X).symm

set_option backward.isDefEq.respectTransparency false in
/-- Three canonical factors around a square transpose without unfolding the adjunctions. -/
theorem geometricMate_squareIso_homEquiv (X : C) (Y : E)
    (f : F₄.obj (F₃.obj X) ⟶ Y) :
    a₁.homEquiv X (G₂.obj Y) (a₂.homEquiv (F₁.obj X) Y
      ((geometricMate_squareIso a₁ a₂ a₃ a₄ L R a h e₁ e₂ X).hom ≫ f)) =
      a₃.homEquiv X (G₄.obj Y) (a₄.homEquiv (F₃.obj X) Y f) ≫ e₂.hom.app Y ≫
        (eqToIso (congrArg R h)).inv.app Y ≫ e₁.inv.app Y := by
  dsimp only [geometricMate_squareIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [geometricMate_comp_homEquiv a₁ a₂ (a i) e₁,
    geometricMate_transport_homEquiv L R a h,
    geometricMate_comp_inv_homEquiv a₃ a₄ (a j) e₂]
  simp only [Category.assoc]

end

section ForgetComposition
variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category* C₀] [Category* C₁] [Category* C₂]
    [Category* D₀] [Category* D₁] [Category* D₂]
    {F₁ : C₀ ⥤ C₁} {F₂ : C₁ ⥤ C₂} {F : C₀ ⥤ C₂}
    {G₁ : C₁ ⥤ C₀} {G₂ : C₂ ⥤ C₁} {G : C₂ ⥤ C₀}
    {L₁ : D₀ ⥤ D₁} {L₂ : D₁ ⥤ D₂} {L : D₀ ⥤ D₂}
    {R₁ : D₁ ⥤ D₀} {R₂ : D₂ ⥤ D₁} {R : D₂ ⥤ D₀}
    (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a : F ⊣ G)
    (b₁ : L₁ ⊣ R₁) (b₂ : L₂ ⊣ R₂) (b : L ⊣ R)
    (U₀ : C₀ ⥤ D₀) (U₁ : C₁ ⥤ D₁) (U₂ : C₂ ⥤ D₂)
    (c₁ : G₁ ⋙ U₀ ≅ U₁ ⋙ R₁) (c₂ : G₂ ⋙ U₁ ≅ U₂ ⋙ R₂)
    (c : G ⋙ U₀ ≅ U₂ ⋙ R) (e : G₂ ⋙ G₁ ≅ G) (d : R₂ ⋙ R₁ ≅ R)
    (v₁ : ∀ X, L₁.obj (U₀.obj X) ⟶ U₁.obj (F₁.obj X))
    (v₂ : ∀ X, L₂.obj (U₁.obj X) ⟶ U₂.obj (F₂.obj X))
    (v : ∀ X, L.obj (U₀.obj X) ⟶ U₂.obj (F.obj X))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the units and the specified right comparisons implies
compatibility of inverse composition. This categorical calculation keeps
large geometric carriers out of the mate argument. -/
theorem geometricMate_comp_inv_forget
    (h₁ : ∀ X, U₀.map (a₁.unit.app X) ≫ c₁.hom.app (F₁.obj X) =
      b₁.homEquiv _ _ (v₁ X))
    (h₂ : ∀ X, U₁.map (a₂.unit.app X) ≫ c₂.hom.app (F₂.obj X) =
      b₂.homEquiv _ _ (v₂ X))
    (h : ∀ X, U₀.map (a.unit.app X) ≫ c.hom.app (F.obj X) =
      b.homEquiv _ _ (v X))
    (hc : ∀ Y, U₀.map (e.hom.app Y) ≫ c.hom.app Y =
      c₁.hom.app (G₂.obj Y) ≫ R₁.map (c₂.hom.app Y) ≫ d.hom.app (U₂.obj Y))
    (X : C₀) :
    v X ≫ U₂.map ((leftAdjointCompIso a₁ a₂ a e).inv.app X) =
      (leftAdjointCompIso b₁ b₂ b d).inv.app (U₀.obj X) ≫
        L₂.map (v₁ X) ≫ v₂ (F₁.obj X) := by
  apply (b.homEquiv _ _).injective
  erw [b.homEquiv_naturality_right, ← h]
  erw [Category.assoc, ← c.hom.naturality, ← Category.assoc, ← U₀.map_comp]
  erw [geometricMate_comp_inv_unit]
  erw [geometricMate_comp_inv_homEquiv b₁ b₂ b d,
    b₂.homEquiv_naturality_left, b₁.homEquiv_naturality_right, ← h₂, ← h₁]
  simp only [Functor.map_comp, Category.assoc]
  erw [hc]
  have hn := c₁.hom.naturality (a₂.unit.app (F₁.obj X))
  have hk := congrArg (fun k ↦ U₀.map (a₁.unit.app X) ≫ k ≫
      R₁.map (c₂.hom.app (F₂.obj (F₁.obj X))) ≫
        d.hom.app (U₂.obj (F₂.obj (F₁.obj X)))) hn
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hk ⊢
  simp only [Category.assoc] at hk
  exact hk
end ForgetComposition

end CategoryTheory.Adjunction

namespace RingedSite.ToposHom

section TransposeForget
universe uX vX uY vY w
open Sheaf.InternalModule
variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (f : ToposHom X Y)

set_option backward.isDefEq.respectTransparency false in
private theorem moduleTranspose_right_forget (N : SheafOfModules.{w} X.structureSheaf) :
    (ToInternal.underlying Y.structureSheaf).map (f.moduleRightComparison.hom.app N) ≫
      (ModulePushforward.forgetIso f).hom.app N =
        f.moduleRightCompositeForgetIso.hom.app N := by
  change (f.moduleRightCompositeForgetIso.hom.app N ≫
    (ModulePushforward.forgetIso f).inv.app N) ≫
      (ModulePushforward.forgetIso f).hom.app N = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem moduleTranspose_geometric_forget (M : SheafOfModules.{w} Y.structureSheaf)
    (I : SheafOfModules.{w} (f.toTopos.ringInverseImage.obj Y.structureSheaf))
    (h : (f.toTopos.moduleInverseImage Y.structureSheaf).obj M ⟶ I) :
    (ToInternal.underlying Y.structureSheaf).map
        ((f.toTopos.moduleAdjunction Y.structureSheaf).homEquiv M I h) ≫
      (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).hom.app I =
    f.toTopos.adjunction.homEquiv _ _
      ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app M ≫
        (ToInternal.underlying (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map h) := by
  rw [MorphismOfTopoiIn.moduleAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((f.toTopos.adjunction.homEquiv _ _) _ ≫
    (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).inv.app I) ≫
      (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).hom.app I = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ (f.toTopos.adjunction.homEquiv _ _) _ ≫ k)
      ((f.toTopos.moduleRightOverForgetIso Y.structureSheaf).inv_hom_id_app I)).trans
        (Category.comp_id _))

variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]

set_option backward.isDefEq.respectTransparency false in
/-- The actual ringed-topos module transpose forgets to the geometric
transpose of the actual change-of-rings unit. -/
theorem moduleTranspose_forget (M : SheafOfModules.{w} Y.structureSheaf)
    (N : SheafOfModules.{w} X.structureSheaf) (h : f.modulePullback.obj M ⟶ N) :
    (ToInternal.underlying Y.structureSheaf).map (f.moduleAdjunction.homEquiv M N h) ≫
      (ModulePushforward.forgetIso f).hom.app N =
    f.toTopos.adjunction.homEquiv _ _
      ((f.toTopos.moduleInverseImageForgetIso Y.structureSheaf).inv.app M ≫
        (ToInternal.underlying (f.toTopos.ringInverseImage.obj Y.structureSheaf)).map
          ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction f.structureMap).unit.app
            ((f.toTopos.moduleInverseImage Y.structureSheaf).obj M)) ≫
        (ToInternal.underlying X.structureSheaf).map h) := by
  rw [moduleAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    Functor.map_comp, Category.assoc, moduleTranspose_right_forget]
  rw [moduleCompositeAdjunction, Adjunction.comp_homEquiv]
  exact moduleTranspose_geometric_forget f M _ _
end TransposeForget

end RingedSite.ToposHom

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Spaces-étale pullback along a composite is continuous because each factor is. -/
instance spacesEtalePullback_comp_isContinuous {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEtalePullback g ⋙ spacesEtalePullback f).IsContinuous
      (spacesEtaleTopology Z) (spacesEtaleTopology X) :=
  Functor.isContinuous_comp (spacesEtalePullback g) (spacesEtalePullback f)
    (spacesEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X)

namespace EtaleTopos

set_option backward.isDefEq.respectTransparency false in

private theorem restrictionExtensionIso_inv_app (X : AlgebraicSpace S) (N : Sheaf (spacesEtaleTopology X) (Type u)) :
    (EtaleTopos.restrictionExtensionIso X).inv.app N =
      (EtaleTopos.spaceEquivalence X).unitIso.inv.app N := by
  change (EtaleTopos.spaceEquivalence X).inverse.map
      (𝟙 ((EtaleTopos.spaceEquivalence X).functor.obj N)) ≫
      (EtaleTopos.spaceEquivalence X).unitIso.inv.app N = _
  exact (congrArg (fun t ↦ t ≫ (EtaleTopos.spaceEquivalence X).unitIso.inv.app N)
    ((EtaleTopos.spaceEquivalence X).inverse.map_id _)).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the specified extension unit inverse is the specified chart counit. -/
theorem restrictionExtensionIso_inv_restriction (X : AlgebraicSpace S) (N : Sheaf (spacesEtaleTopology X) (Type u)) :
    (EtaleTopos.restriction X).map ((EtaleTopos.restrictionExtensionIso X).inv.app N) =
      (EtaleTopos.extensionRestrictionIso X).hom.app ((EtaleTopos.restriction X).obj N) := by
  apply (EtaleTopos.smallEquivalence X).functor.map_injective
  ext U s
  change (((EtaleTopos.restrictionExtensionIso X).inv.app N).hom.app
      (op ((SpacesEtale.AtlasCharts.inclusion X).obj U.unop))) s =
    (((EtaleTopos.extensionRestrictionIso X).hom.app
      ((EtaleTopos.restriction X).obj N)).hom.app
        (op ((SmallEtale.AtlasCharts.inclusion X).obj U.unop))) s
  have h := congrArg (fun t ↦ t.hom.app (op U.unop) s)
    ((EtaleTopos.spaceEquivalence X).counit_app_functor N).symm
  have hc := congrArg (fun t ↦ t s)
    (extensionRestrictionIso_hom_app_atlas X ((EtaleTopos.restriction X).obj N) U.unop)
  have hη := congrArg (fun t ↦ t.hom.app
    (op ((SpacesEtale.AtlasCharts.inclusion X).obj U.unop)) s) (restrictionExtensionIso_inv_app X N)
  exact hη.trans (h.trans hc.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Extending a chart morphism and applying the specified comparison preserves evaluation. -/
theorem extensionMap_evaluation (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    (N : Sheaf (spacesEtaleTopology X) (Type u))
    (α : Q ⟶ (EtaleTopos.restriction X).obj N)
    {W : spacesEtaleSite X} {P : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj P ⟶ W) :
    (((EtaleTopos.extension X).map α ≫
        (EtaleTopos.restrictionExtensionIso X).inv.app N).hom.app (op W)) ≫
        N.obj.map a.op =
      EtaleTopos.extensionEvaluation X Q a ≫ α.hom.app (op P) := by
  let θ := (EtaleTopos.extension X).map α
  let η := (EtaleTopos.restrictionExtensionIso X).inv.app N
  let E := ((EtaleTopos.extension X).obj Q).obj
  let D := ((EtaleTopos.extension X).obj ((EtaleTopos.restriction X).obj N)).obj
  let c := ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom
  have ht : η.hom.app (op ((smallEtaleToSpaces X).obj P)) =
      ((EtaleTopos.extensionRestrictionIso X).hom.app
        ((EtaleTopos.restriction X).obj N)).hom.app (op P) :=
    congrArg (fun t ↦ t.hom.app (op P)) (restrictionExtensionIso_inv_restriction X N)
  have hn : θ.hom.app (op ((smallEtaleToSpaces X).obj P)) ≫
      ((EtaleTopos.extensionRestrictionIso X).hom.app
        ((EtaleTopos.restriction X).obj N)).hom.app (op P) =
      c.app (op P) ≫ α.hom.app (op P) :=
    congrArg (fun t ↦ t.hom.app (op P))
      ((EtaleTopos.extensionRestrictionIso X).hom.naturality α)
  have hc : θ.hom.app (op ((smallEtaleToSpaces X).obj P)) ≫
      η.hom.app (op ((smallEtaleToSpaces X).obj P)) =
      c.app (op P) ≫ α.hom.app (op P) :=
    (congrArg (fun t ↦ θ.hom.app (op ((smallEtaleToSpaces X).obj P)) ≫ t) ht).trans hn
  change (θ.hom.app (op W) ≫ η.hom.app (op W)) ≫ N.obj.map a.op =
    (E.map a.op ≫ c.app (op P)) ≫ α.hom.app (op P)
  calc
    _ = θ.hom.app (op W) ≫ (η.hom.app (op W) ≫ N.obj.map a.op) := Category.assoc _ _ _
    _ = θ.hom.app (op W) ≫ (D.map a.op ≫ η.hom.app (op ((smallEtaleToSpaces X).obj P))) :=
      congrArg (fun t ↦ θ.hom.app (op W) ≫ t) (η.hom.naturality a.op).symm
    _ = (θ.hom.app (op W) ≫ D.map a.op) ≫ η.hom.app (op ((smallEtaleToSpaces X).obj P)) :=
      (Category.assoc _ _ _).symm
    _ = (E.map a.op ≫ θ.hom.app (op ((smallEtaleToSpaces X).obj P))) ≫
        η.hom.app (op ((smallEtaleToSpaces X).obj P)) :=
      congrArg (fun t ↦ t ≫ η.hom.app (op ((smallEtaleToSpaces X).obj P)))
        (θ.hom.naturality a.op).symm
    _ = E.map a.op ≫ (θ.hom.app (op ((smallEtaleToSpaces X).obj P)) ≫
        η.hom.app (op ((smallEtaleToSpaces X).obj P))) := Category.assoc _ _ _
    _ = E.map a.op ≫ (c.app (op P) ≫ α.hom.app (op P)) :=
      congrArg (fun t ↦ E.map a.op ≫ t) hc
    _ = _ := (Category.assoc _ _ _).symm

end EtaleTopos

namespace Modules

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical module pushforward comparison is the identity on carriers. -/
theorem pullbackComparison_forget_hom {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : X.Modules) :
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app M =
      𝟙 ((typePushforward f).obj
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)) := by
  simp [RingedSite.ToposHom.ModulePushforward.forgetIso,
    RingedSite.ToposHom.ModulePushforward.scalarForgetIso,
    MorphismOfTopoiIn.moduleDirectImageForgetIso,
    Sheaf.InternalModule.fromInternalUnderlyingIso,
    Sheaf.InternalModule.toInternalForgetIso, Sheaf.InternalModule.fromToIso,
    Sheaf.InternalModule.Comparison.fromToAppIso,
    Sheaf.InternalModule.Comparison.fromToHom]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reverse canonical comparison is also the identity on carriers. -/
private theorem pullbackComparison_forget_inv {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : X.Modules) :
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app M =
      𝟙 ((typePushforward f).obj
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)) := by
  simp [RingedSite.ToposHom.ModulePushforward.forgetIso,
    RingedSite.ToposHom.ModulePushforward.scalarForgetIso,
    MorphismOfTopoiIn.moduleDirectImageForgetIso,
    Sheaf.InternalModule.fromInternalUnderlyingIso,
    Sheaf.InternalModule.toInternalForgetIso, Sheaf.InternalModule.fromToIso,
    Sheaf.InternalModule.Comparison.fromToAppIso,
    Sheaf.InternalModule.Comparison.fromToInv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified type direct image computes the underlying map of module pushforward. -/
theorem pushforward_map_underlying {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {M N : X.Modules} (k : M ⟶ N) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map ((pushforward f).map k) =
      (typePushforward f).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map k) := by
  have h := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.naturality k
  change (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
      ((pushforward f).map k) ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N =
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app M ≫
      (typePushforward f).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map k) at h
  rw [pullbackComparison_forget_hom, pullbackComparison_forget_hom] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
/-- Scheme-chart evaluation determines a map into the fixed module direct image. -/
theorem pushforward_hom_ext_of_evaluation {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} (a b : M ⟶ (pushforward f).obj N)
    (h : ∀ (V : smallEtaleSite Y) (U : smallEtaleSite X)
      (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V),
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map a).hom.app
          (op V) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c =
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map b).hom.app
          (op V) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c) : a = b := by
  apply pushforward_hom_ext_of_chart f a b
  intro V U c
  simp only [pullbackComparison_forget_hom]
  change ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map a).hom.app
      (op V) ≫ (𝟙 _ ≫ EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c) =
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map b).hom.app
      (op V) ≫ (𝟙 _ ≫ EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) c)
  simpa only [Category.id_comp] using h V U c


/-- The explicit inverse of an additive underlying-sheaf isomorphism is additive. -/
theorem pullbackComparison_inverse_add
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget RingCat.{u})] (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{u} R}
    (α : (Sheaf.InternalModule.ToInternal.underlying R).obj M ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj N)
    (β : (Sheaf.InternalModule.ToInternal.underlying R).obj N ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj M)
    (hαβ : α ≫ β = 𝟙 _) (hβα : β ≫ α = 𝟙 _)
    (ha : ∀ U (x y : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (x + y) =
        Sheaf.InternalModule.underlyingApp R α U x +
          Sheaf.InternalModule.underlyingApp R α U y)
    (U : Cᵒᵖ) (x y : N.val.obj U) :
    Sheaf.InternalModule.underlyingApp R β U (x + y) =
      Sheaf.InternalModule.underlyingApp R β U x +
        Sheaf.InternalModule.underlyingApp R β U y := by
  have hleft (z : M.val.obj U) :
      Sheaf.InternalModule.underlyingApp R β U
        (Sheaf.InternalModule.underlyingApp R α U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) hαβ
  have hright (z : N.val.obj U) :
      Sheaf.InternalModule.underlyingApp R α U
        (Sheaf.InternalModule.underlyingApp R β U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) hβα
  apply Function.LeftInverse.injective hleft
  rw [hright, ha, hright, hright]

/-- The explicit inverse of a scalar-compatible underlying-sheaf isomorphism
is scalar-compatible. -/
theorem pullbackComparison_inverse_smul
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget RingCat.{u})] (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{u} R}
    (α : (Sheaf.InternalModule.ToInternal.underlying R).obj M ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj N)
    (β : (Sheaf.InternalModule.ToInternal.underlying R).obj N ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj M)
    (hαβ : α ≫ β = 𝟙 _) (hβα : β ≫ α = 𝟙 _)
    (hs : ∀ U (r : R.obj.obj U) (x : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (r • x) =
        r • Sheaf.InternalModule.underlyingApp R α U x)
    (U : Cᵒᵖ) (r : R.obj.obj U) (x : N.val.obj U) :
    Sheaf.InternalModule.underlyingApp R β U (r • x) =
      r • Sheaf.InternalModule.underlyingApp R β U x := by
  have hleft (z : M.val.obj U) :
      Sheaf.InternalModule.underlyingApp R β U
        (Sheaf.InternalModule.underlyingApp R α U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) hαβ
  have hright (z : N.val.obj U) :
      Sheaf.InternalModule.underlyingApp R α U
        (Sheaf.InternalModule.underlyingApp R β U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) hβα
  apply Function.LeftInverse.injective hleft
  rw [hright, hs, hright]

/-- Type-valued direct image along `f`, rewritten through spaces-étale pullback. -/
def typePushforwardFactor {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    typePushforward f ≅
      AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension X ⋙
        (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology Y) (spacesEtaleTopology X) ⋙
        (smallEtaleToSpaces Y).sheafPushforwardContinuous (Type u)
          (smallEtaleTopology Y) (spacesEtaleTopology Y) :=
  isoWhiskerLeft
    (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension X)
    ((sheafPushforwardContinuousIso (smallEtaleInclusion_comp_spacesEtalePullback f)
        (Type u) (smallEtaleTopology Y) (spacesEtaleTopology X)).symm ≪≫
      sheafPushforwardContinuousComp (smallEtaleToSpaces Y) (spacesEtalePullback f)
        (Type u) (smallEtaleTopology Y) (spacesEtaleTopology Y) (spacesEtaleTopology X))

/-- The small étale inclusion is cover-dense in the spaces étale topology. -/
instance smallEtaleInclusion_isCoverDense (Y : AlgebraicSpace S) :
    (smallEtaleToSpaces Y).IsCoverDense (spacesEtaleTopology Y) :=
  Functor.IsSpecialCocontinuous.toIsCoverDense (J := smallEtaleTopology Y)

/-- The small étale inclusion is locally full in the spaces étale topology. -/
instance smallEtaleInclusion_isLocallyFull (Y : AlgebraicSpace S) :
    (smallEtaleToSpaces Y).IsLocallyFull (spacesEtaleTopology Y) :=
  Functor.IsLocallyFull.of_full _

/-- The small étale inclusion is locally faithful in the spaces étale topology. -/
instance smallEtaleInclusion_isLocallyFaithful (Y : AlgebraicSpace S) :
    (smallEtaleToSpaces Y).IsLocallyFaithful (spacesEtaleTopology Y) :=
  Functor.IsLocallyFaithful.of_faithful _

/-- The small étale site is a dense subsite of the spaces étale site. -/
instance smallEtaleInclusion_isDenseSubsite (Y : AlgebraicSpace S) :
    (smallEtaleToSpaces Y).IsDenseSubsite (smallEtaleTopology Y) (spacesEtaleTopology Y) where
  functorPushforward_mem_iff := by
    intro U R
    constructor
    · intro hR
      simpa only [Sieve.functorPullback_functorPushforward_eq] using
        (Functor.cover_lift (smallEtaleToSpaces Y) (smallEtaleTopology Y)
          (spacesEtaleTopology Y) hR)
    · exact (smallEtaleToSpaces_coverPreserving Y).cover_preserve

/-- Restricting a spaces étale sheaf to the small étale site and extending it back is
isomorphic to the identity. -/
def smallEtaleInclusionContinuousCocontinuousIso (Y : AlgebraicSpace S) :
    (smallEtaleToSpaces Y).sheafPushforwardContinuous (Type u)
        (smallEtaleTopology Y) (spacesEtaleTopology Y) ⋙
      AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension Y ≅
    𝟭 (Sheaf (spacesEtaleTopology Y) (Type u)) :=
  (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.restrictionExtensionIso Y).symm

/-- Type-valued continuous pushforward along spaces-étale pullback respects composition. -/
def spacesEtaleTypePushforwardComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Y) (spacesEtaleTopology X) ⋙
      (spacesEtalePullback g).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology Y) ≅
      (spacesEtalePullback (f ≫ g)).sheafPushforwardContinuous (Type u)
        (spacesEtaleTopology Z) (spacesEtaleTopology X) :=
  (spacesEtalePullback g).sheafPushforwardContinuousComp (spacesEtalePullback f) (Type u)
      (spacesEtaleTopology Z) (spacesEtaleTopology Y) (spacesEtaleTopology X) ≪≫
    sheafPushforwardContinuousIso (spacesEtalePullbackComp f g).symm (Type u)
      (spacesEtaleTopology Z) (spacesEtaleTopology X)

/-- Type-valued direct image along a composite is the composite of the type-valued direct
images. -/
def typePushforwardComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    typePushforward f ⋙ typePushforward g ≅ typePushforward (f ≫ g) :=
  let iX :=
    AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension X
  let pF :=
    (spacesEtalePullback f).sheafPushforwardContinuous (Type u)
      (spacesEtaleTopology Y) (spacesEtaleTopology X)
  let iY :=
    (smallEtaleToSpaces Y).sheafPushforwardContinuous (Type u)
      (smallEtaleTopology Y) (spacesEtaleTopology Y)
  let pG :=
    (spacesEtalePullback g).sheafPushforwardContinuous (Type u)
      (spacesEtaleTopology Z) (spacesEtaleTopology Y)
  let iZ :=
    (smallEtaleToSpaces Z).sheafPushforwardContinuous (Type u)
      (smallEtaleTopology Z) (spacesEtaleTopology Z)
  isoWhiskerRight (typePushforwardFactor f) (typePushforward g) ≪≫
    Functor.associator iX (pF ⋙ iY) (typePushforward g) ≪≫
    isoWhiskerLeft iX (Functor.associator pF iY (typePushforward g)) ≪≫
    isoWhiskerLeft (iX ⋙ pF) (isoWhiskerLeft iY (typePushforwardFactor g)) ≪≫
    isoWhiskerLeft (iX ⋙ pF)
      (Functor.associator iY
          (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension Y)
          (pG ⋙ iZ) ≪≫
        isoWhiskerRight (smallEtaleInclusionContinuousCocontinuousIso Y) (pG ⋙ iZ) ≪≫
        Functor.leftUnitor (pG ⋙ iZ)) ≪≫
    isoWhiskerLeft iX
      (Functor.associator pF pG iZ ≪≫
        isoWhiskerRight (spacesEtaleTypePushforwardComp f g) iZ) ≪≫
    (typePushforwardFactor (f ≫ g)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image composition comparison uses the specified intermediate extension map
and the actual fibre-product projections. -/
theorem typePushforwardComp_hom_app {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : smallEtaleSite Z)
    (s : (((typePushforward f ⋙ typePushforward g).obj Q).obj.obj (op W))) :
    let E := (EtaleTopos.extension X).obj Q
    let N := ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
      (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj E
    let β := (EtaleTopos.extension Y).map ((Modules.typePushforwardFactor f).hom.app Q) ≫
      (EtaleTopos.restrictionExtensionIso Y).inv.app N
    ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) s =
      E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
        (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
          (N.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W).op
            (β.hom.app (op ((etaleBaseChange g).obj W)) s))) := by
  let E := (EtaleTopos.extension X).obj Q
  let N := ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj E
  let K := (EtaleTopos.extension Y).map ((Modules.typePushforwardFactor f).hom.app Q)
  let η := (EtaleTopos.restrictionExtensionIso Y).inv.app N
  let j := (smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W
  change E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
      (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
        (η.hom.app (op ((spacesEtalePullback g).obj ((smallEtaleToSpaces Z).obj W)))
          ((((EtaleTopos.extension Y).obj ((EtaleTopos.restriction Y).obj N)).obj.map j.op)
            (K.hom.app (op ((etaleBaseChange g).obj W)) s)))) =
    E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
      (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
        (N.obj.map j.op (η.hom.app (op ((etaleBaseChange g).obj W))
          (K.hom.app (op ((etaleBaseChange g).obj W)) s))))
  exact congrArg (fun t ↦
    E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
      (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
        (t (K.hom.app (op ((etaleBaseChange g).obj W)) s)))) (η.hom.naturality j.op)

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of type-valued direct images evaluates by the specified fibre-product diagram. -/
theorem typePushforwardComp_evaluation {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (c : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W)
    (H : c ≫ (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a) :
    ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation X Q c =
      EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b := by
  let E := (EtaleTopos.extension X).obj Q
  let N := ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj E
  let α := (Modules.typePushforwardFactor f).hom.app Q
  let β := (EtaleTopos.extension Y).map α ≫ (EtaleTopos.restrictionExtensionIso Y).inv.app N
  let j := (smallEtaleInclusion_comp_spacesEtalePullback f).app P
  let B := b ≫ j.inv
  let D := B ≫ (spacesEtalePullback f).map a
  let Φ := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
    (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
    (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)
  let L := EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a
  let cR := ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom.app (op R)
  let T := E.obj.map B.op ≫ cR
  have hp : α.hom.app (op P) ≫ E.obj.map B.op = E.obj.map b.op := by
    change E.obj.map j.hom.op ≫ E.obj.map B.op = _
    calc
      _ = E.obj.map (B ≫ j.hom).op := (E.obj.map_comp j.hom.op B.op).symm
      _ = _ := congrArg (fun t ↦ E.obj.map t.op)
        ((Category.assoc b j.inv j.hom).trans
          ((congrArg (fun t ↦ b ≫ t) j.inv_hom_id).trans (Category.comp_id b)))
  have ht : EtaleTopos.extensionEvaluation X Q b = α.hom.app (op P) ≫ T := by
    change E.obj.map b.op ≫ cR = α.hom.app (op P) ≫ (E.obj.map B.op ≫ cR)
    exact (congrArg (fun t ↦ t ≫ cR) hp.symm).trans (Category.assoc _ _ _)
  have he : β.hom.app (op ((etaleBaseChange g).obj W)) ≫ N.obj.map a.op =
      L ≫ α.hom.app (op P) := EtaleTopos.extensionMap_evaluation Y ((typePushforward f).obj Q) N α a
  have hz : N.obj.map a.op ≫ T = E.obj.map (B ≫ (spacesEtalePullback f).map a).op ≫ cR := by
    change N.obj.map a.op ≫ (E.obj.map B.op ≫ cR) = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun t ↦ t ≫ cR)
        (E.obj.map_comp ((spacesEtalePullback f).map a).op B.op).symm)
  have hpair : L ≫ EtaleTopos.extensionEvaluation X Q b =
      β.hom.app (op ((etaleBaseChange g).obj W)) ≫ (E.obj.map D.op ≫ cR) := by
    calc
      _ = L ≫ (α.hom.app (op P) ≫ T) := congrArg (fun t ↦ L ≫ t) ht
      _ = (L ≫ α.hom.app (op P)) ≫ T := (Category.assoc _ _ _).symm
      _ = (β.hom.app (op ((etaleBaseChange g).obj W)) ≫ N.obj.map a.op) ≫ T :=
        congrArg (fun t ↦ t ≫ T) he.symm
      _ = β.hom.app (op ((etaleBaseChange g).obj W)) ≫ (N.obj.map a.op ≫ T) :=
        Category.assoc _ _ _
      _ = β.hom.app (op ((etaleBaseChange g).obj W)) ≫
          (E.obj.map (B ≫ (spacesEtalePullback f).map a).op ≫ cR) :=
        congrArg (fun t ↦ β.hom.app (op ((etaleBaseChange g).obj W)) ≫ t) hz
  have hleft : ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X Q c =
      β.hom.app (op ((etaleBaseChange g).obj W)) ≫ (E.obj.map (c ≫ Φ).op ≫ cR) := by
    ext s
    calc
      _ = EtaleTopos.extensionEvaluation X Q c
          (E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
            (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
              (N.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W).op
                (β.hom.app (op ((etaleBaseChange g).obj W)) s)))) :=
        congrArg (fun t ↦ EtaleTopos.extensionEvaluation X Q c t) (typePushforwardComp_hom_app f g Q W s)
      _ = _ := by
        change cR (E.obj.map c.op
          (E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
            (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
              (E.obj.map ((spacesEtalePullback f).map
                  ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)).op
                (β.hom.app (op ((etaleBaseChange g).obj W)) s))))) =
          cR (E.obj.map (c ≫ Φ).op (β.hom.app (op ((etaleBaseChange g).obj W)) s))
        simp only [Φ, op_comp, Functor.map_comp]
        rfl
  have hg : c ≫ Φ = D :=
    H.trans (Category.assoc b j.inv ((spacesEtalePullback f).map a)).symm
  exact hleft.trans ((congrArg
    (fun (t : (smallEtaleToSpaces X).obj R ⟶
        (spacesEtalePullback f).obj ((etaleBaseChange g).obj W)) ↦
      β.hom.app (op ((etaleBaseChange g).obj W)) ≫ (E.obj.map t.op ≫ cR)) hg).trans hpair.symm)

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition comparison evaluates by the same fibre-product diagram.

This is the reverse form of `typePushforwardComp_evaluation`: the inverse component is
followed by the two chart evaluations, and the result is the single evaluation along `c`.
The projection compatibility hypothesis is deliberately retained verbatim so that the rule
can be used with the same chart data as its forward counterpart.
-/
theorem typePushforwardComp_inv_evaluation {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (c : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W)
    (H : c ≫ (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a) :
    ((Modules.typePushforwardComp f g).inv.app Q).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b =
      EtaleTopos.extensionEvaluation X Q c := by
  have h := typePushforwardComp_evaluation f g Q W a b c H
  have hi : ((Modules.typePushforwardComp f g).inv.app Q).hom.app (op W) ≫
      ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) = 𝟙 _ := by
    exact congrArg (fun k ↦ k.hom.app (op W))
      ((Modules.typePushforwardComp f g).inv_hom_id_app Q)
  calc
    _ = ((Modules.typePushforwardComp f g).inv.app Q).hom.app (op W) ≫
        (((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) ≫
          EtaleTopos.extensionEvaluation X Q c) := by rw [h]
    _ = (((Modules.typePushforwardComp f g).inv.app Q).hom.app (op W) ≫
        ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W)) ≫
          EtaleTopos.extensionEvaluation X Q c := by
      simp only [Functor.map_comp, Category.assoc]
    _ = EtaleTopos.extensionEvaluation X Q c := by
      rw [hi, Category.id_comp]


/-- The underlying type-valued sheaf of an iterated module pushforward. -/
def pushforwardCompForgetIso {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pushforward f ⋙ pushforward g) ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z) ≅
      Sheaf.InternalModule.ToInternal.underlying (structureSheaf X) ⋙
        typePushforward f ⋙ typePushforward g :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pushforward f)
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom g)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f))
      (typePushforward g) ≪≫
    Functor.associator _ _ _

/-- The underlying type-valued comparison of iterated module pushforward with pushforward
along the composite. -/
def pushforwardCompHomUnderlying {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj
      ((pushforward f ⋙ pushforward g).obj M) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj
        ((pushforward (f ≫ g)).obj M) :=
  (pushforwardCompForgetIso f g).hom.app M ≫
    (typePushforwardComp f g).hom.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) ≫
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (f ≫ g))).inv.app M

/-- The reverse underlying type-valued comparison of composite pushforward. -/
def pushforwardCompInvUnderlying {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj
      ((pushforward (f ≫ g)).obj M) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj
        ((pushforward f ⋙ pushforward g).obj M) :=
  (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (f ≫ g))).hom.app M ≫
    (typePushforwardComp f g).inv.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) ≫
    (pushforwardCompForgetIso f g).inv.app M

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse module comparison has the same chart evaluation rule as its type-valued
comparison.  The two module `forgetIso` transports are kept explicit in this statement. -/
theorem pushforwardCompInvUnderlying_evaluation {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (c : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W)
    (H : c ≫ (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a) :
    (pushforwardCompInvUnderlying f g M).hom.app (op W) ≫
        ((pushforwardCompForgetIso f g).hom.app M).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation Y
          ((typePushforward f).obj
            ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)) a ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) b =
      ((RingedSite.ToposHom.ModulePushforward.forgetIso
          (ringedToposHom (f ≫ g))).hom.app M).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) c := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso
    (ringedToposHom (f ≫ g))).hom.app M
  have h := typePushforwardComp_inv_evaluation f g Q W a b c H
  have hcomp : pushforwardCompInvUnderlying f g M ≫
      (pushforwardCompForgetIso f g).hom.app M =
      e ≫ (typePushforwardComp f g).inv.app Q := by
    unfold pushforwardCompInvUnderlying
    simp only [Category.assoc, Iso.inv_hom_id_app]
    change ((RingedSite.ToposHom.ModulePushforward.forgetIso
        (ringedToposHom (f ≫ g))).hom.app M ≫
      (typePushforwardComp f g).inv.app Q) ≫ 𝟙 _ =
        e ≫ (typePushforwardComp f g).inv.app Q
    rw [Category.comp_id]
  have hp := congrArg (fun k ↦ k.hom.app (op W)) hcomp
  change (pushforwardCompInvUnderlying f g M).hom.app (op W) ≫
      ((pushforwardCompForgetIso f g).hom.app M).hom.app (op W) =
    e.hom.app (op W) ≫ ((typePushforwardComp f g).inv.app Q).hom.app (op W) at hp
  have hp' := congrArg (fun t ↦ t ≫
      EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b) hp
  change (pushforwardCompInvUnderlying f g M).hom.app (op W) ≫
      ((pushforwardCompForgetIso f g).hom.app M).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b =
      e.hom.app (op W) ≫ ((typePushforwardComp f g).inv.app Q).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b at hp'
  exact hp'.trans (congrArg (fun t ↦ e.hom.app (op W) ≫ t) h)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Forward comp pushforward comparison preserves addition. -/
theorem pushforwardCompHomUnderlying_add {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (x y : ((pushforward f ⋙ pushforward g).obj M).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf Z)
      (pushforwardCompHomUnderlying f g M) U (x + y) =
      Sheaf.InternalModule.underlyingApp (structureSheaf Z)
      (pushforwardCompHomUnderlying f g M) U x +
        Sheaf.InternalModule.underlyingApp (structureSheaf Z)
      (pushforwardCompHomUnderlying f g M) U y := by
  letI := Functor.Monoidal.ofChosenFiniteProducts (typePushforward f)
  letI := Functor.Monoidal.ofChosenFiniteProducts (typePushforward g)
  letI := Functor.Monoidal.ofChosenFiniteProducts (typePushforward (f ≫ g))
  let A : AddMon (Sheaf (smallEtaleTopology X) (Type u)) :=
    @AddMon.mk _ _ _
      (Sheaf.InternalModule.ToInternal.carrier.{u + 1, u, u} (structureSheaf X) M)
      (Sheaf.InternalModule.ToInternal.addMonObj.{u + 1, u, u} (structureSheaf X) M)
  let e :=
    (Functor.mapAddMonCompIso (F := typePushforward f) (G := typePushforward g)).symm ≪≫
      Functor.mapAddMonNatIso (typePushforwardComp f g)
  have h := (e.hom.app A).isAddMonHom_hom.add_hom
  have h' := congrArg (fun k ↦ k.hom.app U (x, y)) h
  have hcomp : pushforwardCompHomUnderlying f g M =
      (typePushforwardComp f g).hom.app A.X := by
    unfold pushforwardCompHomUnderlying pushforwardCompForgetIso
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      whiskerLeft_app, whiskerRight_app,
      pullbackComparison_forget_hom, pullbackComparison_forget_inv]
    change (𝟙 ((typePushforward g).obj ((typePushforward f).obj A.X)) ≫
      (typePushforward g).map (𝟙 ((typePushforward f).obj A.X))) ≫
        (typePushforwardComp f g).hom.app A.X =
      (typePushforwardComp f g).hom.app A.X
    rw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp]
  unfold Sheaf.InternalModule.underlyingApp
  rw [hcomp]
  exact h'

/-- Forward comp pushforward comparison preserves scalar multiplication. -/
theorem pushforwardCompHomUnderlying_smul {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (r : (structureSheaf Z).obj.obj U) (x : ((pushforward f ⋙ pushforward g).obj M).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf Z)
      (pushforwardCompHomUnderlying f g M) U (r • x) =
      r • Sheaf.InternalModule.underlyingApp (structureSheaf Z)
      (pushforwardCompHomUnderlying f g M) U x := sorry

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The specified underlying comp comparison functions are inverse. -/
theorem pushforwardCompUnderlying_hom_inv_id {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) :
    pushforwardCompHomUnderlying f g M ≫
      pushforwardCompInvUnderlying f g M = 𝟙 _ := by
  simp only [pushforwardCompHomUnderlying, pushforwardCompInvUnderlying,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The specified underlying comp comparison functions are inverse. -/
theorem pushforwardCompUnderlying_inv_hom_id {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) :
    pushforwardCompInvUnderlying f g M ≫
      pushforwardCompHomUnderlying f g M = 𝟙 _ := by
  simp only [pushforwardCompHomUnderlying, pushforwardCompInvUnderlying,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The composition of module pushforwards along `f` then `g` identifies with pushforward
along `f ≫ g`. -/
def pushforwardComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforward f ⋙ pushforward g ≅ pushforward (f ≫ g) :=
  NatIso.ofComponents
    (fun M ↦
      { hom :=
          Sheaf.InternalModule.homOfUnderlying (structureSheaf Z)
            (pushforwardCompHomUnderlying f g M)
            (pushforwardCompHomUnderlying_add f g M)
            (pushforwardCompHomUnderlying_smul f g M)
        inv :=
          Sheaf.InternalModule.homOfUnderlying (structureSheaf Z)
            (pushforwardCompInvUnderlying f g M)
            (pullbackComparison_inverse_add (structureSheaf Z)
              (pushforwardCompHomUnderlying f g M) (pushforwardCompInvUnderlying f g M)
              (pushforwardCompUnderlying_hom_inv_id f g M)
              (pushforwardCompUnderlying_inv_hom_id f g M)
              (pushforwardCompHomUnderlying_add f g M))
            (pullbackComparison_inverse_smul (structureSheaf Z)
              (pushforwardCompHomUnderlying f g M) (pushforwardCompInvUnderlying f g M)
              (pushforwardCompUnderlying_hom_inv_id f g M)
              (pushforwardCompUnderlying_inv_hom_id f g M)
              (pushforwardCompHomUnderlying_smul f g M))
        hom_inv_id := by
          ext U x
          have h : pushforwardCompHomUnderlying f g M ≫
              pushforwardCompInvUnderlying f g M = 𝟙 _ := by
            simp only [pushforwardCompHomUnderlying, pushforwardCompInvUnderlying,
              Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
              Iso.hom_inv_id_app]
            rfl
          exact congrArg (fun k ↦ k.hom.app U x) h
        inv_hom_id := by
          ext U x
          have h : pushforwardCompInvUnderlying f g M ≫
              pushforwardCompHomUnderlying f g M = 𝟙 _ := by
            simp only [pushforwardCompHomUnderlying, pushforwardCompInvUnderlying,
              Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
            rfl
          exact congrArg (fun k ↦ k.hom.app U x) h })
    (by
      intro M N h
      ext U x
      exact congrArg (fun k ↦ k.hom.app U x)
        ((pushforwardCompForgetIso f g ≪≫
          isoWhiskerLeft (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X))
            (typePushforwardComp f g) ≪≫
          (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (f ≫ g))).symm
          ).hom.naturality h))

set_option backward.isDefEq.respectTransparency false in
/-- On sections, the module composition comparison is the specified comparison
of the underlying type-valued direct images. -/
theorem pushforwardComp_hom_app {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) (A : (smallEtaleSite Z)ᵒᵖ)
    (s : ((pushforward f ⋙ pushforward g).obj M).val.obj A) :
    (((pushforwardComp f g).hom.app M).val.app A) s =
      ((typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app A s := by
  change (pushforwardCompHomUnderlying f g M).hom.app A s = _
  have hcomp : pushforwardCompHomUnderlying f g M =
      (typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) := by
    unfold pushforwardCompHomUnderlying pushforwardCompForgetIso
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      whiskerLeft_app, whiskerRight_app,
      pullbackComparison_forget_hom, pullbackComparison_forget_inv]
    change (𝟙 ((typePushforward g).obj ((typePushforward f).obj
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M))) ≫
      (typePushforward g).map (𝟙 ((typePushforward f).obj
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)))) ≫
        (typePushforwardComp f g).hom.app
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) = _
    rw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp]
  exact congrArg (fun a ↦ a.hom.app A s) hcomp

set_option backward.isDefEq.respectTransparency false in
/-- The inverse module composition map has the specified type-valued inverse.
This follows from the forward formula and the two inverse laws. -/
theorem pushforwardComp_inv_app {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : X.Modules) (A : (smallEtaleSite Z)ᵒᵖ)
    (s : ((pushforward (f ≫ g)).obj M).val.obj A) :
    (((pushforwardComp f g).inv.app M).val.app A) s =
      ((typePushforwardComp f g).inv.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app A s := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M
  have hi (t : ((pushforward f ⋙ pushforward g).obj M).val.obj A) :
      ((typePushforwardComp f g).inv.app Q).hom.app A
        (((pushforwardComp f g).hom.app M).val.app A t) = t := by
    rw [pushforwardComp_hom_app]
    exact congrArg (fun k ↦ k.hom.app A t) ((typePushforwardComp f g).hom_inv_id_app Q)
  have hj := congrArg (fun k ↦ k.val.app A s) ((pushforwardComp f g).inv_hom_id_app M)
  exact (hi ((((pushforwardComp f g).inv.app M).val.app A) s)).symm.trans
    (congrArg (fun t ↦ ((typePushforwardComp f g).inv.app Q).hom.app A t) hj)

set_option backward.isDefEq.respectTransparency false in
/-- The all-scheme-chart Ran projection is the actual extension evaluation.
The forgetful comparisons act as identities on these section types. -/
theorem pushforwardSectionProjection_eq_evaluation {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (M : X.Modules) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardSectionProjection f M V a s =
      EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)
        a.hom.unop s := by
  change EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)
      a.hom.unop
      (((RingedSite.ToposHom.ModulePushforward.forgetIso
        (ringedToposHom f)).hom.app M).hom.app (op V) s) = _
  rw [pullbackComparison_forget_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual right Kan projection commutes with a map of source modules. -/
theorem pushforwardSectionProjection_map_actual {X Y : AlgebraicSpace S} (f : X ⟶ Y) {M N : X.Modules}
    (g : M ⟶ N) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardSectionProjection f N V a (((pushforward f).map g).val.app (op V) s) =
      g.val.app a.right (pushforwardSectionProjection f M V a s) := by
  have hn := congrArg (fun h ↦ h.hom.app (op V) s)
    ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.naturality g)
  have he := ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_naturality X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map g) a.hom.unop)
    (pushforwardSectionExtensionEquiv f M V s)
  change pushforwardSectionExtensionEquiv f N V
      (((pushforward f).map g).val.app (op V) s) =
    (((EtaleTopos.extension X).map
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map g)).hom.app
        (op ((etaleBaseChange f).obj V)))
      (pushforwardSectionExtensionEquiv f M V s) at hn
  unfold pushforwardSectionProjection
  rw [hn]
  exact he

/-- Projection of the actual adjunction transpose reduces to the projection of its unit.
This exposes the remaining geometric unit calculation separately. -/
theorem pushforwardSectionProjection_homEquiv_actual {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (F : Y.Modules) (M : X.Modules) (g : (pullback f).obj F ⟶ M)
    (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : F.val.obj (op V)) :
    pushforwardSectionProjection f M V a
      (((pullbackPushforwardAdjunction f).homEquiv F M g).val.app (op V) s) =
      g.val.app a.right (pushforwardSectionProjection f ((pullback f).obj F) V a
        (((pullbackPushforwardAdjunction f).unit.app F).val.app (op V) s)) := by
  exact pushforwardSectionProjection_map_actual f g V a _

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport of direct images preserves every actual Ran coordinate.
The coordinate arrow is transported along the same geometric equality. -/
theorem pushforward_transport_projection {X Y : AlgebraicSpace S}
    (f g : X ⟶ Y) (e : f = g) (M : X.Modules) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward f).obj M).val.obj (op V)) :
    pushforwardSectionProjection g M V
      (StructuredArrow.mk (Y := a.right)
        (a.hom.unop ≫ eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj V) e)).op)
      (((eqToIso (congrArg (fun t : X ⟶ Y ↦ pushforward t) e)).hom.app M).val.app (op V) s) =
      pushforwardSectionProjection f M V a s := by
  cases e
  simp only [pushforwardSectionProjection_eq_evaluation]
  change EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)
      (a.hom.unop ≫ 𝟙 _) s =
    EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) a.hom.unop s
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse equality-transport coordinate formula follows from the
forward formula and the inverse law of the equality isomorphism. -/
theorem pushforward_transport_inv_projection {X Y : AlgebraicSpace S}
    (f g : X ⟶ Y) (e : f = g) (M : X.Modules) (V : smallEtaleSite Y)
    (a : StructuredArrow (op ((etaleBaseChange f).obj V)) (smallEtaleToSpaces X).op)
    (s : ((pushforward g).obj M).val.obj (op V)) :
    pushforwardSectionProjection f M V a
      (((eqToIso (congrArg (fun t : X ⟶ Y ↦ pushforward t) e)).inv.app M).val.app (op V) s) =
      pushforwardSectionProjection g M V
        (StructuredArrow.mk (Y := a.right)
          (a.hom.unop ≫ eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj V) e)).op) s := by
  cases e
  exact (pushforward_transport_projection f f rfl M V a s).symm

/-- The canonical comparison from the composite geometric inverse image to
successive geometric inverse images, with the small-site chart retained. -/
def pushforwardCompositeBaseIso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : smallEtaleSite Z) :
    (etaleBaseChange (f ≫ g)).obj W ≅
      (spacesEtalePullback f).obj ((etaleBaseChange g).obj W) :=
  ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).app W).symm ≪≫
    (spacesEtalePullbackComp f g).app ((smallEtaleToSpaces Z).obj W) ≪≫
      (spacesEtalePullback f).mapIso
        ((smallEtaleInclusion_comp_spacesEtalePullback g).app W)

/-- Compose two actual Ran coordinates using the specified geometric
inverse-image comparisons. No compatibility equation is supplied by a caller. -/
def pushforwardCompositeChart {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) {W : smallEtaleSite Z}
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W :=
  (b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
    (spacesEtalePullback f).map a) ≫ (pushforwardCompositeBaseIso f g W).inv

/-- The composed coordinate satisfies precisely the geometric compatibility
used by the type-valued composition calculation. -/
theorem pushforwardCompositeChart_condition {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) {W : smallEtaleSite Z}
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    pushforwardCompositeChart f g a b ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map
          ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a := by
  change pushforwardCompositeChart f g a b ≫
    (pushforwardCompositeBaseIso f g W).hom = _
  simp only [pushforwardCompositeChart, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The forward module composition comparison at every pair of actual
scheme-chart Ran coordinates is a single projection at their composite. -/
theorem pushforwardComp_hom_projection {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (s : ((pushforward f ⋙ pushforward g).obj M).val.obj (op W)) :
    pushforwardSectionProjection (f ≫ g) M W
      (StructuredArrow.mk (Y := op R) (pushforwardCompositeChart f g a b).op)
      (((pushforwardComp f g).hom.app M).val.app (op W) s) =
      pushforwardSectionProjection f M P (StructuredArrow.mk (Y := op R) b.op)
        (pushforwardSectionProjection g ((pushforward f).obj M) W
          (StructuredArrow.mk (Y := op P) a.op) s) := by
  let d : StructuredArrow (op ((etaleBaseChange (f ≫ g)).obj W)) (smallEtaleToSpaces X).op :=
    StructuredArrow.mk (Y := op R) (pushforwardCompositeChart f g a b).op
  have hd := pushforwardComp_hom_app f g M (op W) s
  rw [hd]
  rw [pushforwardSectionProjection_eq_evaluation (f ≫ g) M W d]
  rw [pushforwardSectionProjection_eq_evaluation g ((pushforward f).obj M) W
    (StructuredArrow.mk (Y := op P) a.op)]
  rw [pushforwardSectionProjection_eq_evaluation f M P
    (StructuredArrow.mk (Y := op R) b.op)]
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M
  have he := typePushforwardComp_evaluation f g Q W (P := P) (R := R) a b
    (pushforwardCompositeChart f g (W := W) (P := P) (R := R) a b)
    (pushforwardCompositeChart_condition f g (W := W) (P := P) (R := R) a b)
  change EtaleTopos.extensionEvaluation X Q (pushforwardCompositeChart f g a b)
      (((typePushforwardComp f g).hom.app Q).hom.app (op W) s) =
    EtaleTopos.extensionEvaluation X Q b
      (EtaleTopos.extensionEvaluation Y
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj
          ((pushforward f).obj M)) a s)
  have hn := EtaleTopos.extensionEvaluation_naturality Y
    ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app M) a
  rw [pullbackComparison_forget_hom] at hn
  have hn' : EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a =
      EtaleTopos.extensionEvaluation Y
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj
          ((pushforward f).obj M)) a := by
    have hm := congrArg (fun t ↦ t.hom.app (op ((etaleBaseChange g).obj W)))
      ((EtaleTopos.extension Y).map_id ((typePushforward f).obj Q))
    have hh := congrArg (fun t ↦ t ≫
      EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a) hm
    change _ = EtaleTopos.extensionEvaluation Y
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj
        ((pushforward f).obj M)) a ≫ 𝟙 _ at hn
    have hn := hh.symm.trans hn
    change (𝟙 _ ≫ EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a) =
      EtaleTopos.extensionEvaluation Y
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj
          ((pushforward f).obj M)) a ≫ 𝟙 _ at hn
    simpa only [Category.id_comp, Category.comp_id] using hn
  rw [← hn']
  exact congrArg (fun t ↦ t s) he

/-- The inverse coordinate rule follows from the forward rule and the
inverse law; it uses exactly the same composed geometric coordinate. -/
theorem pushforwardComp_inv_projection {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (s : ((pushforward (f ≫ g)).obj M).val.obj (op W)) :
    pushforwardSectionProjection f M P (StructuredArrow.mk (Y := op R) b.op)
      (pushforwardSectionProjection g ((pushforward f).obj M) W
        (StructuredArrow.mk (Y := op P) a.op)
        (((pushforwardComp f g).inv.app M).val.app (op W) s)) =
      pushforwardSectionProjection (f ≫ g) M W
        (StructuredArrow.mk (Y := op R) (pushforwardCompositeChart f g a b).op) s := by
  rw [← pushforwardComp_hom_projection]
  have hi := congrArg (fun t ↦ t.val.app (op W) s)
    ((pushforwardComp f g).inv_hom_id_app M)
  exact congrArg (pushforwardSectionProjection (f ≫ g) M W
    (StructuredArrow.mk (Y := op R) (pushforwardCompositeChart f g a b).op)) hi

set_option backward.isDefEq.respectTransparency false in
/-- Inverse composition followed by equality transport on actual chart coordinates.
The input morphism is arbitrary, so consumers can apply this rule to a transpose
without reducing the adjunction used to construct it. -/
theorem pushforwardComp_transport_inv_projection {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h)
    (F : Z.Modules) (M : X.Modules) {Q : Z.Modules}
    (q : F ⟶ Q) (r : Q ⟶ (pushforward h).obj M)
    (W : smallEtaleSite Z) {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (s : F.val.obj (op W)) :
    pushforwardSectionProjection f M P (StructuredArrow.mk (Y := op R) b.op)
      (pushforwardSectionProjection g ((pushforward f).obj M) W
        (StructuredArrow.mk (Y := op P) a.op)
        ((q ≫ r ≫ (eqToIso (congrArg (fun t : X ⟶ Z ↦ pushforward t) e)).inv.app M ≫
          (pushforwardComp f g).inv.app M).val.app (op W) s)) =
      pushforwardSectionProjection h M W
        (StructuredArrow.mk (Y := op R)
          (pushforwardCompositeChart f g a b ≫
            eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj W) e)).op)
        (r.val.app (op W) (q.val.app (op W) s)) := by
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, _root_.ModuleCat.comp_apply]
  exact (pushforwardComp_inv_projection f g M W a b
    (((eqToIso (congrArg (fun t : X ⟶ Z ↦ pushforward t) e)).inv.app M).val.app (op W)
      (r.val.app (op W) (q.val.app (op W) s)))).trans
    (pushforward_transport_inv_projection (f ≫ g) h e M W
      (StructuredArrow.mk (Y := op R) (pushforwardCompositeChart f g a b).op)
      (r.val.app (op W) (q.val.app (op W) s)))

/-- The underlying forward module comparison is the specified type-valued comparison. -/
theorem pushforwardComp_underlying_hom {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((pushforwardComp f g).hom.app M) =
      (typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) := by
  ext A x
  exact pushforwardComp_hom_app f g M A x

set_option backward.isDefEq.respectTransparency false in
/-- Underlying chart components of a composite through two specified direct images. -/
theorem pushforwardComp_underlying_comp_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {N : Y.Modules} {P Q : X.Modules}
    (a : M ⟶ (pushforward g).obj N) (b : N ⟶ (pushforward f).obj P)
    (k : P ⟶ Q) (W : smallEtaleSite Z) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
      ((a ≫ (pushforward g).map b) ≫ (pushforward f ⋙ pushforward g).map k ≫
        (pushforwardComp f g).hom.app Q)).hom.app (op W) =
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map a).hom.app (op W) ≫
      ((typePushforward g).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map b)).hom.app
          (op W) ≫
      ((typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj P)).hom.app
          (op W) ≫
      ((typePushforward (f ≫ g)).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map k)).hom.app
          (op W) := by
  rw [(pushforwardComp f g).hom.naturality k]
  simp only [Functor.map_comp, pushforward_map_underlying,
    pushforwardComp_underlying_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Category.assoc]


/-- Successive module pullbacks identify with pullback along the composite morphism, as the
left-adjoint mate of `pushforwardComp`. -/
def pullbackCompIso {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  Adjunction.leftAdjointCompIso
    (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
    (pullbackPushforwardAdjunction (f ≫ g)) (pushforwardComp f g)

set_option backward.isDefEq.respectTransparency false in
/-- The transpose of the fixed pullback composition map is the composite unit followed
by the inverse of the fixed pushforward comparison. -/
theorem pullbackCompIso_homEquiv_hom {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).homEquiv
        M ((pullback (f ≫ g)).obj M) ((pullbackCompIso f g).hom.app M) =
      (pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (pushforwardComp f g).inv.app ((pullback (f ≫ g)).obj M) := by
  rw [Adjunction.homEquiv_unit]
  exact (CategoryTheory.unit_conjugateEquiv_symm
    (pullbackPushforwardAdjunction (f ≫ g))
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pushforwardComp f g).inv M).symm

/-- A map into the composite pullback is the specified composition map precisely when
its transpose is the specified unit mate. -/
theorem eq_pullbackCompIso_hom_iff {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (a : (pullback f).obj ((pullback g).obj M) ⟶ (pullback (f ≫ g)).obj M) :
    a = (pullbackCompIso f g).hom.app M ↔
      ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).homEquiv
          M ((pullback (f ≫ g)).obj M) a =
        (pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
          (pushforwardComp f g).inv.app ((pullback (f ≫ g)).obj M) := by
  rw [← pullbackCompIso_homEquiv_hom f g M]
  constructor
  · intro h
    exact congrArg _ h
  · intro h
    exact (((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).homEquiv M _).injective h


set_option backward.isDefEq.respectTransparency false in
/-- Transposing the inverse of the fixed composition comparison uses the
forward comparison of the actual module pushforwards. -/
theorem pullbackCompIso_inv_mate_homEquiv {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (N : X.Modules)
    (h : (pullback f).obj ((pullback g).obj M) ⟶ N) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N
        ((pullbackCompIso f g).inv.app M ≫ h) =
      (pullbackPushforwardAdjunction g).homEquiv M _
        ((pullbackPushforwardAdjunction f).homEquiv _ N h) ≫
          (pushforwardComp f g).hom.app N :=
  Adjunction.geometricMate_comp_inv_homEquiv
    (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
    (pullbackPushforwardAdjunction (f ≫ g)) (pushforwardComp f g) M N h

set_option backward.isDefEq.respectTransparency false in
/-- The module transpose, before combining scalar restrictions, is obtained
by first transposing scalar extension and then geometric inverse image. -/
theorem pullback_homEquiv_scalar {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules) (h : (pullback f).obj M ⟶ N) :
    (pullbackPushforwardAdjunction f).homEquiv M N h ≫
        (ringedToposHom f).moduleRightComparison.inv.app N =
      ((ringedToposHom f).toTopos.moduleAdjunction (structureSheaf Y)).homEquiv M _
        ((RingedSite.ToposHom.ModulePullback.scalarAdjunction
          (ringedToposHom f)).homEquiv _ N h) :=
  Adjunction.geometricMate_composite_homEquiv
    ((ringedToposHom f).toTopos.moduleAdjunction (structureSheaf Y))
    (RingedSite.ToposHom.ModulePullback.scalarAdjunction (ringedToposHom f))
    (ringedToposHom f).moduleRightComparison M N h

set_option backward.isDefEq.respectTransparency false in
/-- Inverse composition carries the actual pullback unit to the two successive
units, followed by the specified pushforward composition comparison. -/
theorem pullbackCompIso_inv_unit {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (pushforward (f ≫ g)).map ((pullbackCompIso f g).inv.app M) =
      (pullbackPushforwardAdjunction g).unit.app M ≫
        (pushforward g).map
          ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
        (pushforwardComp f g).hom.app ((pullback f).obj ((pullback g).obj M)) :=
  Adjunction.geometricMate_comp_inv_unit
    (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
    (pullbackPushforwardAdjunction (f ≫ g)) (pushforwardComp f g) M

set_option backward.isDefEq.respectTransparency false in
/-- Computation of the inverse composition comparison on `1 ⊗ m`.

The right side is the geometric module inverse mate of the two actual
pullback units and `pushforwardComp`; hence this formula also applies to a
composite subsequently identified with another morphism. No compatibility
of a separately chosen comparison is an input. -/
theorem pullbackCompIso_inv_scalarUnit {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    let I := ((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M
    let N := (pullback f).obj ((pullback g).obj M)
    (SheafOfModules.ChangeOfRings.extendRestrictAdjunction
        (ringedToposHom (f ≫ g)).structureMap).unit.app I ≫
        (SheafOfModules.restrictScalars (ringedToposHom (f ≫ g)).structureMap).map
          ((pullbackCompIso f g).inv.app M) =
      (((ringedToposHom (f ≫ g)).toTopos.moduleAdjunction
        (structureSheaf Z)).homEquiv M _).symm
        (((pullbackPushforwardAdjunction g).unit.app M ≫
          (pushforward g).map
            ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
          (pushforwardComp f g).hom.app N) ≫
          (ringedToposHom (f ≫ g)).moduleRightComparison.inv.app N) := by
  dsimp only
  calc
    _ = (((ringedToposHom (f ≫ g)).toTopos.moduleAdjunction
        (structureSheaf Z)).homEquiv M _).symm
        ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv M _
            ((pullbackCompIso f g).inv.app M) ≫
          (ringedToposHom (f ≫ g)).moduleRightComparison.inv.app
            ((pullback f).obj ((pullback g).obj M))) :=
      Adjunction.geometricMate_composite_scalarUnit
        ((ringedToposHom (f ≫ g)).toTopos.moduleAdjunction (structureSheaf Z))
        (RingedSite.ToposHom.ModulePullback.scalarAdjunction (ringedToposHom (f ≫ g)))
        (ringedToposHom (f ≫ g)).moduleRightComparison M _
          ((pullbackCompIso f g).inv.app M)
    _ = _ := congrArg (fun k ↦
      (((ringedToposHom (f ≫ g)).toTopos.moduleAdjunction
        (structureSheaf Z)).homEquiv M _).symm
        (k ≫ (ringedToposHom (f ≫ g)).moduleRightComparison.inv.app
          ((pullback f).obj ((pullback g).obj M))))
      (((pullbackPushforwardAdjunction (f ≫ g)).homEquiv_unit M _
        ((pullbackCompIso f g).inv.app M)).trans (pullbackCompIso_inv_unit f g M))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Forgetting a module transpose gives the geometric transpose of its
scalar-extension unit followed by the given module map. -/
theorem pullback_homEquiv_underlying {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules) (h : (pullback f).obj M ⟶ N) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((pullbackPushforwardAdjunction f).homEquiv M N h) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N =
    (morphismOfTopoi f).adjunction.homEquiv _ _
      (((ringedToposHom f).toTopos.moduleInverseImageForgetIso
          (structureSheaf Y)).inv.app M ≫
        (Sheaf.InternalModule.ToInternal.underlying
          ((ringedToposHom f).toTopos.ringInverseImage.obj (structureSheaf Y))).map
          ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom f).structureMap).unit.app
              (((ringedToposHom f).toTopos.moduleInverseImage
                (structureSheaf Y)).obj M)) ≫
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map h) := by
  calc
    _ = (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((ringedToposHom f).moduleAdjunction.homEquiv M N h) ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N :=
      congrArg (fun k ↦
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map k ≫
          (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app N)
        (Adjunction.geometricMate_reflLeft_homEquiv
          (ringedToposHom f).moduleAdjunction M N h)
    _ = _ := RingedSite.ToposHom.moduleTranspose_forget (ringedToposHom f) M N h

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The actual module pullback unit forgets to the geometric mate of the
actual scalar-extension unit. -/
theorem pullback_unit_underlying {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (M : Y.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((pullbackPushforwardAdjunction f).unit.app M) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app
        ((pullback f).obj M) =
    (morphismOfTopoi f).adjunction.homEquiv _ _
      (((ringedToposHom f).toTopos.moduleInverseImageForgetIso
          (structureSheaf Y)).inv.app M ≫
        (Sheaf.InternalModule.ToInternal.underlying
          ((ringedToposHom f).toTopos.ringInverseImage.obj (structureSheaf Y))).map
          ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom f).structureMap).unit.app
              (((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj M))) := by
  let v := ((ringedToposHom f).toTopos.moduleInverseImageForgetIso
      (structureSheaf Y)).inv.app M ≫
    (Sheaf.InternalModule.ToInternal.underlying
      ((ringedToposHom f).toTopos.ringInverseImage.obj (structureSheaf Y))).map
        ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          (ringedToposHom f).structureMap).unit.app
            (((ringedToposHom f).toTopos.moduleInverseImage (structureSheaf Y)).obj M))
  have hm :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
          ((pullbackPushforwardAdjunction f).homEquiv M _ (𝟙 _)) ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app
          ((pullback f).obj M) =
      (morphismOfTopoi f).adjunction.homEquiv _ _
        (v ≫ (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map
          (𝟙 ((pullback f).obj M))) := by
    simpa only [v, Category.assoc] using
      pullback_homEquiv_underlying f M ((pullback f).obj M) (𝟙 _)
  have hi : v ≫ (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map
      (𝟙 ((pullback f).obj M)) = v :=
    (congrArg (fun k ↦ v ≫ k)
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map_id
        ((pullback f).obj M))).trans (Category.comp_id v)
  calc
    _ = (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((pullbackPushforwardAdjunction f).homEquiv M _ (𝟙 _)) ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app
          ((pullback f).obj M) :=
      congrArg (fun k ↦
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map k ≫
          (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app
            ((pullback f).obj M)) ((pullbackPushforwardAdjunction f).homEquiv_id M).symm
    _ = _ := hm.trans (congrArg ((morphismOfTopoi f).adjunction.homEquiv _ _) hi)

set_option backward.isDefEq.respectTransparency false in
/-- The fixed module composition comparison forgets to the fixed type-valued
comparison, with both direct-image forgetful factors visible. -/
theorem pushforwardComp_forget_hom {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (N : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((pushforwardComp f g).hom.app N) ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso
        (ringedToposHom (f ≫ g))).hom.app N =
    (RingedSite.ToposHom.ModulePushforward.forgetIso
        (ringedToposHom g)).hom.app ((pushforward f).obj N) ≫
      (typePushforward g).map
        ((RingedSite.ToposHom.ModulePushforward.forgetIso
          (ringedToposHom f)).hom.app N) ≫
      (typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj N) := by
  change pushforwardCompHomUnderlying f g N ≫ _ = _
  simp only [pushforwardCompHomUnderlying, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  simp only [pushforwardCompForgetIso, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Category.id_comp, Category.comp_id,
    Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The inverse of `pullbackCompIso` takes a scalar-extension generator to
the two successive scalar-extension units, using the inverse-image mate of
the *same* `typePushforwardComp` that defines `pushforwardComp`.

The forgetful maps are retained so that this is an equality of actual
type-valued sheaf morphisms, usable on every inverse-image section. -/
theorem pullbackCompIso_inv_scalarUnit_underlying {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    let A := fun {T V : AlgebraicSpace S} (a : T ⟶ V) (F : V.Modules) ↦
      ((ringedToposHom a).toTopos.moduleInverseImageForgetIso
          (structureSheaf V)).inv.app F ≫
        (Sheaf.InternalModule.ToInternal.underlying
          ((ringedToposHom a).toTopos.ringInverseImage.obj (structureSheaf V))).map
          ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom a).structureMap).unit.app
              (((ringedToposHom a).toTopos.moduleInverseImage (structureSheaf V)).obj F))
    A (f ≫ g) M ≫
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map
          ((pullbackCompIso f g).inv.app M) =
      (Adjunction.leftAdjointCompIso
        (morphismOfTopoi g).adjunction (morphismOfTopoi f).adjunction
        (morphismOfTopoi (f ≫ g)).adjunction (typePushforwardComp f g)).inv.app
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj M) ≫
        (morphismOfTopoi f).inverseImage.map (A g M) ≫
        A f ((pullback g).obj M) := by
  let A := fun {T V : AlgebraicSpace S} (a : T ⟶ V) (F : V.Modules) ↦
    ((ringedToposHom a).toTopos.moduleInverseImageForgetIso
        (structureSheaf V)).inv.app F ≫
      (Sheaf.InternalModule.ToInternal.underlying
        ((ringedToposHom a).toTopos.ringInverseImage.obj (structureSheaf V))).map
        ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          (ringedToposHom a).structureMap).unit.app
            (((ringedToposHom a).toTopos.moduleInverseImage (structureSheaf V)).obj F))
  exact Adjunction.geometricMate_comp_inv_forget
    (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
    (pullbackPushforwardAdjunction (f ≫ g))
    (morphismOfTopoi g).adjunction (morphismOfTopoi f).adjunction
    (morphismOfTopoi (f ≫ g)).adjunction
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z))
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y))
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X))
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom g))
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f))
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (f ≫ g)))
    (pushforwardComp f g) (typePushforwardComp f g)
    (fun F ↦ A g F) (fun F ↦ A f F) (fun F ↦ A (f ≫ g) F)
    (pullback_unit_underlying g) (pullback_unit_underlying f)
    (pullback_unit_underlying (f ≫ g)) (pushforwardComp_forget_hom f g) M

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise form of the computation on the scalar-extension unit. -/
theorem pullbackCompIso_inv_scalarUnit_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (U : (smallEtaleSite X)ᵒᵖ)
    (m : (((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M).val.obj U) :
    let I := ((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M
    let N := (pullback f).obj ((pullback g).obj M)
    ((pullbackCompIso f g).inv.app M).val.app U
        (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          (ringedToposHom (f ≫ g)).structureMap).unit.app I).val.app U m) =
      ((((ringedToposHom (f ≫ g)).toTopos.moduleAdjunction
        (structureSheaf Z)).homEquiv M _).symm
        (((pullbackPushforwardAdjunction g).unit.app M ≫
          (pushforward g).map
            ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
          (pushforwardComp f g).hom.app N) ≫
          (ringedToposHom (f ≫ g)).moduleRightComparison.inv.app N)).val.app U m := by
  exact congrArg (fun k ↦ k.val.app U m) (pullbackCompIso_inv_scalarUnit f g M)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the computed inverse-composition generator is computed
from the restriction of the original inverse-image section. -/
theorem pullbackCompIso_inv_scalarUnit_restrict {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (a : U ⟶ V)
    (m : (((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M).val.obj U) :
    let I := ((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M
    let η := (SheafOfModules.ChangeOfRings.extendRestrictAdjunction
      (ringedToposHom (f ≫ g)).structureMap).unit.app I
    ((pullback f).obj ((pullback g).obj M)).val.map a
        (((pullbackCompIso f g).inv.app M).val.app U (η.val.app U m)) =
      ((pullbackCompIso f g).inv.app M).val.app V
        (η.val.app V (I.val.map a m)) := by
  exact (PresheafOfModules.naturality_apply
    (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
      (ringedToposHom (f ≫ g)).structureMap).unit.app
        (((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage (structureSheaf Z)).obj M)) ≫
      (SheafOfModules.restrictScalars (ringedToposHom (f ≫ g)).structureMap).map
        ((pullbackCompIso f g).inv.app M)).val a m).symm

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport of the original inverse-image section is compatible
with the scalar unit before applying inverse composition. This is the form
needed for a square `f ≫ g = s`, including `i ≫ f' = f ≫ t`. -/
theorem pullbackCompIso_inv_scalarUnit_transport_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : X ⟶ Z) (e : f ≫ g = s)
    (M : Z.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (m : (((ringedToposHom s).toTopos.moduleInverseImage
      (structureSheaf Z)).obj M).val.obj U) :
    ((pullbackCompIso f g).inv.app M).val.app U
        (((eqToIso (congrArg (fun a : X ⟶ Z ↦ pullback a) e)).inv.app M).val.app U
          (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom s).structureMap).unit.app
              (((ringedToposHom s).toTopos.moduleInverseImage
                (structureSheaf Z)).obj M)).val.app U m)) =
      ((pullbackCompIso f g).inv.app M).val.app U
        (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          (ringedToposHom (f ≫ g)).structureMap).unit.app
            (((ringedToposHom (f ≫ g)).toTopos.moduleInverseImage
              (structureSheaf Z)).obj M)).val.app U
          (cast (congrArg (fun a : X ⟶ Z ↦
            (↑((((ringedToposHom a).toTopos.moduleInverseImage
              (structureSheaf Z)).obj M).val.obj U) : Type u)) e.symm) m)) := by
  cases e
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- Spaces-étale pullback along an identity morphism is isomorphic to the identity functor. -/
def spacesEtalePullbackId (X : AlgebraicSpace S) :
    spacesEtalePullback (𝟙 X) ≅ 𝟭 (spacesEtaleSite X) :=
  NatIso.ofComponents
    (fun V ↦
      MorphismProperty.Over.isoMk
        { hom := pullback.fst V.hom (𝟙 X)
          inv := pullback.lift (𝟙 V.left) V.hom (Category.comp_id V.hom).symm
          hom_inv_id := by
            apply pullback.hom_ext <;>
              simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
                Category.id_comp]
            · exact Category.comp_id _
            · exact (pullback.condition (f := V.hom) (g := 𝟙 X)).trans
                (Category.comp_id _)
          inv_hom_id := by exact pullback.lift_fst _ _ _ }
        (by
          exact (pullback.condition (f := V.hom) (g := 𝟙 X)).trans
            (Category.comp_id _)))
    (by
      intro V W h
      apply MorphismProperty.Over.Hom.ext
      change pullback.lift _ _ _ ≫ pullback.fst W.hom (𝟙 X) =
        pullback.fst V.hom (𝟙 X) ≫ h.left
      exact pullback.lift_fst _ _ _)

/-- Type-valued direct image along an identity morphism is isomorphic to the identity. -/
def typePushforwardId (X : AlgebraicSpace S) :
    typePushforward (𝟙 X) ≅ 𝟭 (Sheaf (smallEtaleTopology X) (Type u)) :=
  typePushforwardFactor (𝟙 X) ≪≫
    isoWhiskerLeft
      (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension X)
      (isoWhiskerRight
        (sheafPushforwardContinuousId' (spacesEtalePullbackId X) (Type u)
          (spacesEtaleTopology X))
        ((smallEtaleToSpaces X).sheafPushforwardContinuous (Type u)
          (smallEtaleTopology X) (spacesEtaleTopology X))) ≪≫
    isoWhiskerLeft
      (AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extension X)
      (Functor.leftUnitor
        ((smallEtaleToSpaces X).sheafPushforwardContinuous (Type u)
          (smallEtaleTopology X) (spacesEtaleTopology X))) ≪≫
    AlgebraicGeometry.AlgebraicSpace.EtaleTopos.extensionRestrictionIso X

set_option backward.isDefEq.respectTransparency false in
/-- The identity direct-image comparison evaluates along the actual diagonal
into the spaces-étale fibre product. -/
theorem typePushforwardId_hom_app (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (A : (smallEtaleSite X)ᵒᵖ)
    (s : ((typePushforward (𝟙 X)).obj Q).obj.obj A) :
    ((typePushforwardId X).hom.app Q).hom.app A s =
      EtaleTopos.extensionEvaluation X Q
        ((spacesEtalePullbackId X).inv.app ((smallEtaleToSpaces X).obj A.unop) ≫
          (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app A.unop) s := by
  simp [typePushforwardId, typePushforwardFactor, EtaleTopos.extensionEvaluation,
    Functor.sheafPushforwardContinuousId', Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousId, Functor.map_comp]
  rfl

/-- The underlying type-valued sheaf of module pushforward along an identity. -/
def pushforwardIdForgetIso (X : AlgebraicSpace S) :
    pushforward (𝟙 X) ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf X) ≅
      Sheaf.InternalModule.ToInternal.underlying (structureSheaf X) ⋙
        typePushforward (𝟙 X) :=
  RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (𝟙 X))

/-- The underlying type-valued comparison of identity module pushforward with the identity. -/
def pushforwardIdHomUnderlying (X : AlgebraicSpace S) (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
      ((pushforward (𝟙 X)).obj M) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M :=
  (pushforwardIdForgetIso X).hom.app M ≫
    (typePushforwardId X).hom.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)

/-- The reverse underlying type-valued comparison of identity module pushforward. -/
def pushforwardIdInvUnderlying (X : AlgebraicSpace S) (M : X.Modules) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
        ((pushforward (𝟙 X)).obj M) :=
  (typePushforwardId X).inv.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) ≫
    (pushforwardIdForgetIso X).inv.app M

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Forward id pushforward comparison preserves addition. -/
theorem pushforwardIdHomUnderlying_add (X : AlgebraicSpace S) (M : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (x y : ((pushforward (𝟙 X)).obj M).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (pushforwardIdHomUnderlying X M) U (x + y) =
      Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (pushforwardIdHomUnderlying X M) U x +
        Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (pushforwardIdHomUnderlying X M) U y := by
  letI := Functor.Monoidal.ofChosenFiniteProducts (typePushforward (𝟙 X))
  let A : AddMon (Sheaf (smallEtaleTopology X) (Type u)) :=
    @AddMon.mk _ _ _
      (Sheaf.InternalModule.ToInternal.carrier.{u + 1, u, u} (structureSheaf X) M)
      (Sheaf.InternalModule.ToInternal.addMonObj.{u + 1, u, u} (structureSheaf X) M)
  have h := ((Functor.mapAddMonNatTrans (typePushforwardId X).hom).app A).isAddMonHom_hom.add_hom
  have h' := congrArg (fun k ↦ k.hom.app U (x, y)) h
  unfold Sheaf.InternalModule.underlyingApp pushforwardIdHomUnderlying pushforwardIdForgetIso
  rw [pullbackComparison_forget_hom]
  exact h'

/-- Forward id pushforward comparison preserves scalar multiplication. -/
theorem pushforwardIdHomUnderlying_smul (X : AlgebraicSpace S) (M : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (r : (structureSheaf X).obj.obj U) (x : ((pushforward (𝟙 X)).obj M).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (pushforwardIdHomUnderlying X M) U (r • x) =
      r • Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (pushforwardIdHomUnderlying X M) U x := sorry

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The specified underlying id comparison functions are inverse. -/
theorem pushforwardIdUnderlying_hom_inv_id (X : AlgebraicSpace S) (M : X.Modules) :
    pushforwardIdHomUnderlying X M ≫
      pushforwardIdInvUnderlying X M = 𝟙 _ := by
  simp only [pushforwardIdHomUnderlying, pushforwardIdInvUnderlying,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The specified underlying id comparison functions are inverse. -/
theorem pushforwardIdUnderlying_inv_hom_id (X : AlgebraicSpace S) (M : X.Modules) :
    pushforwardIdInvUnderlying X M ≫
      pushforwardIdHomUnderlying X M = 𝟙 _ := by
  simp only [pushforwardIdHomUnderlying, pushforwardIdInvUnderlying,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- Module pushforward along an identity morphism is isomorphic to the identity functor. -/
def pushforwardId (X : AlgebraicSpace S) :
    pushforward (𝟙 X) ≅ 𝟭 X.Modules :=
  NatIso.ofComponents
    (fun M ↦
      { hom :=
          Sheaf.InternalModule.homOfUnderlying (structureSheaf X)
            (pushforwardIdHomUnderlying X M)
            (pushforwardIdHomUnderlying_add X M)
            (pushforwardIdHomUnderlying_smul X M)
        inv :=
          Sheaf.InternalModule.homOfUnderlying (structureSheaf X)
            (pushforwardIdInvUnderlying X M)
            (pullbackComparison_inverse_add (structureSheaf X)
              (pushforwardIdHomUnderlying X M) (pushforwardIdInvUnderlying X M)
              (pushforwardIdUnderlying_hom_inv_id X M)
              (pushforwardIdUnderlying_inv_hom_id X M)
              (pushforwardIdHomUnderlying_add X M))
            (pullbackComparison_inverse_smul (structureSheaf X)
              (pushforwardIdHomUnderlying X M) (pushforwardIdInvUnderlying X M)
              (pushforwardIdUnderlying_hom_inv_id X M)
              (pushforwardIdUnderlying_inv_hom_id X M)
              (pushforwardIdHomUnderlying_smul X M))
        hom_inv_id := by
          ext U x
          have h : pushforwardIdHomUnderlying X M ≫
              pushforwardIdInvUnderlying X M = 𝟙 _ := by
            simp only [pushforwardIdHomUnderlying, pushforwardIdInvUnderlying,
              Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
            rfl
          exact congrArg (fun k ↦ k.hom.app U x) h
        inv_hom_id := by
          ext U x
          have h : pushforwardIdInvUnderlying X M ≫
              pushforwardIdHomUnderlying X M = 𝟙 _ := by
            simp only [pushforwardIdHomUnderlying, pushforwardIdInvUnderlying,
              Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
            rfl
          exact congrArg (fun k ↦ k.hom.app U x) h })
    (by
      intro M N h
      ext U x
      exact congrArg (fun k ↦ k.hom.app U x)
        ((pushforwardIdForgetIso X ≪≫
          isoWhiskerLeft (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X))
            (typePushforwardId X)).hom.naturality h))

set_option backward.isDefEq.respectTransparency false in
/-- On sections, the module identity comparison is the specified comparison
of the underlying type-valued direct images. -/
theorem pushforwardId_hom_app (X : AlgebraicSpace S) (M : X.Modules)
    (A : (smallEtaleSite X)ᵒᵖ) (s : ((pushforward (𝟙 X)).obj M).val.obj A) :
    (((pushforwardId X).hom.app M).val.app A) s =
      ((typePushforwardId X).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app A s := by
  change (pushforwardIdHomUnderlying X M).hom.app A s = _
  have hid : pushforwardIdHomUnderlying X M =
      (typePushforwardId X).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) := by
    unfold pushforwardIdHomUnderlying pushforwardIdForgetIso
    rw [pullbackComparison_forget_hom]
    exact Category.id_comp _
  exact congrArg (fun a ↦ a.hom.app A s) hid

/-- Module pullback along an identity morphism is isomorphic to the identity functor, as the
left-adjoint mate of `pushforwardId`. -/
def pullbackIdIso (X : AlgebraicSpace S) :
    pullback (𝟙 X) ≅ 𝟭 X.Modules :=
  Adjunction.leftAdjointIdIso (pullbackPushforwardAdjunction (𝟙 X)) (pushforwardId X)

end Modules

end AlgebraicGeometry.AlgebraicSpace
