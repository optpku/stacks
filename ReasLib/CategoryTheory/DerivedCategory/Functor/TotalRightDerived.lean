module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Injective Total Right Derived Functors

This file specializes the construction-neutral homotopy API to a Grothendieck-abelian source,
where K-injective resolutions supply the required total right-derived instance.  Import
`TotalRightDerived.Homotopy` when a derived-functor instance is already available.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w wA wB uA uB vA vB

namespace CategoryTheory

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wB} B]

/-- The proposition that the homotopy-to-derived functor of `F` admits a total right derived
functor. This is a transparent specialization of Mathlib's `Functor.HasRightDerivedFunctor`. -/
@[stacks 05TH]
abbrev Functor.RightDerived.KInjective.HasDerived (F : A ⥤ B) [F.Additive] : Prop :=
  (Functor.Homotopy.toDerived F).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso A (up ℤ))

/-- K-injective resolutions give a right derived functor for the homotopy-to-derived functor
associated to an additive functor with Grothendieck-abelian source. -/
@[stacks 05TH]
instance Functor.RightDerived.KInjective.hasDerived
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A] :
    Functor.RightDerived.KInjective.HasDerived F := by
  letI := HasDerivedCategory.standard A
  exact Functor.KInjectiveModel.Homotopy.hasRightDerived F

/-- The K-injective specialization of the total right derived functor. -/
@[stacks 05TH]
abbrev Functor.RightDerived.KInjective.functor
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [Functor.RightDerived.KInjective.HasDerived F] :
    DerivedCategory A ⥤ DerivedCategory B :=
  Functor.RightDerived.Homotopy.functor F

/-- The cochain-level comparison unit for the K-injective total right derived functor. -/
@[stacks 05TH]
noncomputable abbrev Functor.RightDerived.KInjective.unit
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [Functor.RightDerived.KInjective.HasDerived F] :
    F.mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex B ℤ ⥤ DerivedCategory B) ⟶
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ⋙
        Functor.RightDerived.KInjective.functor F :=
  Functor.RightDerived.Homotopy.cochainUnit F

namespace Functor.RightDerived.Homotopy

/-- A cochain comparison descends through the homotopy quotient after the native
factorization isomorphisms change its source and target presentations. -/
def cochainExtensionHomotopy (F : A ⥤ B) [F.Additive]
    (G : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ G) :
    Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ G :=
  CategoryTheory.Quotient.natTransLift _
    ((Functor.Homotopy.cochainIso F).hom ≫ β ≫
      (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A) G).inv ≫
      (Functor.associator _ _ _).hom)

/-- The cochain extension map is the caller's chosen homotopy-derived universal map,
with its comparison descended through the quotient. -/
def cochainExtensionDesc (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (G : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ G) :
    functor F ⟶ G := by
  letI hNative : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  exact (functor F).rightDerivedDesc (unit F)
    (HomotopyCategory.quasiIso A (up ℤ)) G (cochainExtensionHomotopy F G β)

set_option backward.isDefEq.respectTransparency false in
/-- The cochain extension map has the required comparison with the given cochain unit. -/
theorem cochainExtensionDesc_fac (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (G : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ G) :
    cochainUnit F ≫ Functor.whiskerLeft DerivedCategory.Q (cochainExtensionDesc F G β) = β := by
  letI : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  ext K
  have h := (functor F).rightDerived_fac_app (unit F)
    (HomotopyCategory.quasiIso A (up ℤ)) G (cochainExtensionHomotopy F G β)
    ((HomotopyCategory.quotient A (up ℤ)).obj K)
  change (unit F).app _ ≫ (cochainExtensionDesc F G β).app _ =
    (Functor.Homotopy.cochainIso F).hom.app K ≫ β.app K ≫
      G.map ((DerivedCategory.quotientCompQhIso A).inv.app K) ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  dsimp only [cochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  simp only [Category.assoc]
  erw [Category.id_comp, (cochainExtensionDesc F G β).naturality,
    ← Category.assoc ((unit F).app _), h]
  simp only [Category.assoc]
  erw [← G.map_comp, Iso.inv_hom_id_app, G.map_id, Category.comp_id,
    Iso.inv_hom_id_app_assoc]

/-- The actual cochain left-extension arrow uses that chosen universal map. -/
def cochainInitialExtensionDesc (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (E : Functor.LeftExtension (DerivedCategory.Q (C := A))
      (F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q (C := B))) :
    Functor.LeftExtension.mk (functor F) (cochainUnit F) ⟶ E :=
  StructuredArrow.homMk (cochainExtensionDesc F E.right E.hom)
    (cochainExtensionDesc_fac F E.right E.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Quotient descent and the caller's homotopy-derived uniqueness determine this arrow. -/
theorem cochainInitialExtensionDesc_unique (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))]
    (E : Functor.LeftExtension (DerivedCategory.Q (C := A))
      (F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q (C := B)))
    (m : Functor.LeftExtension.mk (functor F) (cochainUnit F) ⟶ E) :
    m = cochainInitialExtensionDesc F E := by
  letI : (functor F).IsRightDerivedFunctor (unit F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) (DerivedCategory.Qh (C := A))
      (HomotopyCategory.quasiIso A (up ℤ))
  apply StructuredArrow.hom_ext
  apply (functor F).rightDerived_ext (unit F)
    (HomotopyCategory.quasiIso A (up ℤ)) E.right
  apply ((Functor.whiskeringLeft (CochainComplex A ℤ)
    (HomotopyCategory A (up ℤ)) (DerivedCategory B)).obj
    (HomotopyCategory.quotient A (up ℤ))).map_injective
  ext K
  change (unit F).app ((HomotopyCategory.quotient A (up ℤ)).obj K) ≫
      m.right.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (up ℤ)).obj K)) =
    (unit F).app ((HomotopyCategory.quotient A (up ℤ)).obj K) ≫
      (cochainExtensionDesc F E.right E.hom).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (up ℤ)).obj K))
  have hm := NatTrans.congr_app (StructuredArrow.w m) K
  have hd := NatTrans.congr_app (cochainExtensionDesc_fac F E.right E.hom) K
  have h := hm.trans hd.symm
  change (cochainUnit F).app K ≫ m.right.app (DerivedCategory.Q.obj K) =
    (cochainUnit F).app K ≫
      (cochainExtensionDesc F E.right E.hom).app (DerivedCategory.Q.obj K) at h
  dsimp only [cochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app] at h
  simp only [Category.assoc] at h
  have hn := m.right.naturality ((DerivedCategory.quotientCompQhIso A).hom.app K)
  change (functor F).map _ ≫ m.right.app _ = m.right.app _ ≫ E.right.map _ at hn
  repeat erw [Category.id_comp] at h
  erw [hn, (cochainExtensionDesc F E.right E.hom).naturality] at h
  change (Functor.Homotopy.cochainIso F).inv.app K ≫
      (unit F).app ((HomotopyCategory.quotient A (up ℤ)).obj K) ≫
        m.right.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (up ℤ)).obj K)) ≫
          E.right.map ((DerivedCategory.quotientCompQhIso A).hom.app K) =
    (Functor.Homotopy.cochainIso F).inv.app K ≫
      (unit F).app ((HomotopyCategory.quotient A (up ℤ)).obj K) ≫ 𝟙 _ ≫
        (cochainExtensionDesc F E.right E.hom).app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (up ℤ)).obj K)) ≫
            E.right.map ((DerivedCategory.quotientCompQhIso A).hom.app K) at h
  erw [Category.id_comp] at h
  apply (cancel_mono (E.right.map ((DerivedCategory.quotientCompQhIso A).hom.app K))).mp
  apply (cancel_epi ((Functor.Homotopy.cochainIso F).inv.app K)).mp
  simpa only [Category.assoc] using h

/-- The cochain universal witness retains the caller's chosen homotopy-derived model. -/
def cochainInitialWitness (F : A ⥤ B) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (up ℤ))] :
    (Functor.LeftExtension.mk (functor F) (cochainUnit F)).IsUniversal :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom
    (cochainInitialExtensionDesc F) (cochainInitialExtensionDesc_unique F)

end Functor.RightDerived.Homotopy

namespace Functor.RightDerived.KInjective

/-- The K-injective cochain comparison exhibits the specialization as a right derived functor. -/
@[stacks 05TH]
theorem isRightDerived
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [Functor.RightDerived.KInjective.HasDerived F] :
    (Functor.RightDerived.KInjective.functor F).IsRightDerivedFunctor
      (Functor.RightDerived.KInjective.unit F)
      (HomologicalComplex.quasiIso A (up ℤ)) where
  isLeftKanExtension :=
    { nonempty_isUniversal := ⟨Functor.RightDerived.Homotopy.cochainInitialWitness F⟩ }

end Functor.RightDerived.KInjective

/-- The cochain-level functor induced by an additive functor admits the canonical total right
derived functor obtained through K-injective resolutions. -/
@[stacks 05TH]
instance Functor.RightDerived.Cochain.hasDerived
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A] :
    (Functor.RightDerived.Cochain.toDerived F).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ)) := by
  letI := HasDerivedCategory.standard A
  exact Functor.KInjectiveModel.hasRightDerived F

namespace Functor.RightDerived.Composition

open CategoryTheory.Limits

universe u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃

/-! The following two transport lemmas are stated here because this module is the
canonical entry point for the total right-derived composition API. -/

theorem isRightDerivedFunctor_of_iso_localization_total
    {A : Type u₀} {D : Type u₂} {H : Type u₃}
    [Category.{v₀} A] [Category.{v₂} D] [Category.{v₃} H]
    {L L' : A ⥤ D} (W : MorphismProperty A)
    [L.IsLocalization W] [L'.IsLocalization W]
    (e : L ≅ L') (F : A ⥤ H) (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] :
    RF.IsRightDerivedFunctor (α ≫ whiskerRight e.hom RF) W := by
  letI := Functor.IsRightDerivedFunctor.isLeftKanExtension RF α W
  let Ψ := leftExtensionEquivalenceOfIso₁ e F
  have h := (IsInitial.isInitialIffObj Ψ.functor (LeftExtension.mk RF α)).toFun
    (isUniversalOfIsLeftKanExtension RF α)
  exact ⟨⟨⟨h⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem isRightDerivedFunctor_precomp_total
    {A : Type u₀} {B : Type u₁} {D : Type u₂} {H : Type u₃}
    [Category.{v₀} A] [Category.{v₁} B] [Category.{v₂} D] [Category.{v₃} H]
    (q : A ⥤ B) (V : MorphismProperty A) [q.IsLocalization V]
    (L : B ⥤ D) (W : MorphismProperty B) [L.IsLocalization W]
    (U : MorphismProperty A) [(q ⋙ L).IsLocalization U]
    (F : B ⥤ H) (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] :
    RF.IsRightDerivedFunctor
      (whiskerLeft q α ≫ (associator q L RF).inv) U := by
  let β (E : LeftExtension (q ⋙ L) (q ⋙ F)) : F ⟶ L ⋙ E.right :=
    Localization.liftNatTrans q V (q ⋙ F) (q ⋙ (L ⋙ E.right)) F (L ⋙ E.right)
      (E.hom ≫ (associator q L E.right).hom)
  let desc (E : LeftExtension (q ⋙ L) (q ⋙ F)) : RF ⟶ E.right :=
    RF.rightDerivedDesc α W E.right (β E)
  have fac (E : LeftExtension (q ⋙ L) (q ⋙ F)) :
      (whiskerLeft q α ≫ (associator q L RF).inv) ≫
        whiskerLeft (q ⋙ L) (desc E) = E.hom := by
    ext X
    have h := RF.rightDerived_fac_app α W E.right (β E) (q.obj X)
    simp only [β, Localization.liftNatTrans_app, NatTrans.comp_app, associator_hom_app] at h
    change α.app (q.obj X) ≫ (desc E).app (L.obj (q.obj X)) =
      𝟙 _ ≫ (E.hom.app X ≫ 𝟙 _) ≫ 𝟙 _ at h
    change (α.app (q.obj X) ≫ 𝟙 _) ≫ (desc E).app (L.obj (q.obj X)) = E.hom.app X
    simpa only [Category.comp_id, Category.id_comp] using h
  refine ⟨⟨⟨IsInitial.ofUniqueHom
    (fun E ↦ StructuredArrow.homMk (desc E) (fac E)) ?_⟩⟩⟩
  intro E m
  apply StructuredArrow.hom_ext
  apply RF.rightDerived_ext α W E.right
  apply Localization.natTrans_ext q V
  intro X
  have hm := NatTrans.congr_app (StructuredArrow.w m) X
  have hd := NatTrans.congr_app (fac E) X
  change (α.app (q.obj X) ≫ 𝟙 _) ≫ m.right.app (L.obj (q.obj X)) = E.hom.app X at hm
  change (α.app (q.obj X) ≫ 𝟙 _) ≫ (desc E).app (L.obj (q.obj X)) = E.hom.app X at hd
  change α.app (q.obj X) ≫ m.right.app (L.obj (q.obj X)) =
    α.app (q.obj X) ≫ (desc E).app (L.obj (q.obj X))
  simpa only [Category.comp_id] using hm.trans hd.symm

end Functor.RightDerived.Composition



end CategoryTheory
