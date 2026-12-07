module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u z

namespace CategoryTheory.Functor.AbelianPushforward

/-- A site whose object universe is bounded by the coefficient universe is locally small there. -/
private instance siteLocallySmall {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] : LocallySmall.{z} C :=
  ⟨fun U V ↦ @Small.trans_univLE.{u + 1, z, u} (U ⟶ V) inferInstance inferInstance⟩

/-- Comma categories over a small model of a site admit limits of additive groups. -/
private instance smallModelCommaLimits {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] (V : Cᵒᵖ) :
    HasLimitsOfShape (StructuredArrow V (equivSmallModel.{z} C).inverse.op)
      AddCommGrpCat.{z} :=
  HasLimitsOfShape.of_small _ _

/-- Abelian sheaves on a site contained in the coefficient universe are Grothendieck abelian. -/
private instance sheafGrothendieck {C : Type (u + 1)} [Category.{u} C]
    [UnivLE.{u + 1, z}] (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{z}] :
    IsGrothendieckAbelian.{z} (Sheaf J AddCommGrpCat.{z}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat.{z}

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful precomposition functor makes any invertible comparison universal. -/
private theorem isLeftKanExtension_of_fullyFaithful_precomp
    {A B H : Type*} [Category* A] [Category* B] [Category* H]
    (Q : A ⥤ B) [((Functor.whiskeringLeft A B H).obj Q).Full]
    [((Functor.whiskeringLeft A B H).obj Q).Faithful]
    (F : B ⥤ H) {F₀ : A ⥤ H} (e : F₀ ≅ Q ⋙ F) :
    F.IsLeftKanExtension e.hom := by
  let P := (Functor.whiskeringLeft A B H).obj Q
  refine ⟨⟨IsInitial.ofUniqueHom
    (fun E ↦ StructuredArrow.homMk (P.preimage (e.inv ≫ E.hom)) ?_)
    (fun E m ↦ ?_)⟩⟩
  · change e.hom ≫ P.map (P.preimage (e.inv ≫ E.hom)) = E.hom
    rw [P.map_preimage]
    simp
  · apply StructuredArrow.hom_ext
    apply P.map_injective
    change P.map m.right = P.map (P.preimage (e.inv ≫ E.hom))
    rw [P.map_preimage]
    apply (cancel_epi e.hom).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, P, Functor.whiskeringLeft,
      Functor.LeftExtension.mk, StructuredArrow.mk] using StructuredArrow.w m

variable [UnivLE.{u + 1, z}]

variable {C' D' : Type (u + 1)} [Category.{u} C'] [Category.{u} D']
variable (J' : GrothendieckTopology C') (K' : GrothendieckTopology D')
variable (f : C' ⥤ D') [f.IsContinuous J' K'] [f.IsCocontinuous J' K']
variable [HasSheafify J' AddCommGrpCat.{z}] [HasSheafify K' AddCommGrpCat.{z}]
variable [∀ P : C'ᵒᵖ ⥤ AddCommGrpCat.{z}, f.op.HasPointwiseRightKanExtension P]
variable [(f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').Additive]
variable [(f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').Additive]

/-- Homotopy-to-derived presentation of cocontinuous abelian pushforward. -/
abbrev toDerived :
    HomotopyCategory (Sheaf J' AddCommGrpCat.{z}) (up ℤ) ⥤
      DerivedCategory (Sheaf K' AddCommGrpCat.{z}) :=
  (f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
      (up ℤ) ⋙
    DerivedCategory.Qh

/-- Homotopy-to-derived presentation of continuous abelian inverse image. -/
abbrev inverseImageToDerived :
    HomotopyCategory (Sheaf K' AddCommGrpCat.{z}) (up ℤ) ⥤
      DerivedCategory (Sheaf J' AddCommGrpCat.{z}) :=
  (f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
      (up ℤ) ⋙
    DerivedCategory.Qh

/-- Existence of the total right-derived functor of cocontinuous abelian
pushforward. -/
instance toDerived.hasRightDerived :
    Functor.HasRightDerivedFunctor (toDerived J' K' f)
      (HomotopyCategory.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ)) :=
  Functor.RightDerived.KInjective.hasDerived
    (f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K')

/-- Exact derived abelian inverse image is a left-derived functor of its
homotopy presentation. -/
instance inverseImageIsLeftDerived :
    (siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f).IsLeftDerivedFunctor
      (siteAbelianInverseImageExact.{u + 1, u, u + 1, u, z}
          J' K' f).obj.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)) :=
  Functor.isLeftDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ))
    (siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f)
    (siteAbelianInverseImageExact.{u + 1, u, u + 1, u, z}
      J' K' f).obj.mapDerivedCategoryFactorsh

/-- Existence of the total left-derived functor of continuous abelian inverse
image. -/
instance inverseImageToDerived.hasLeftDerived :
    Functor.HasLeftDerivedFunctor (inverseImageToDerived J' K' f)
      (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)) :=
  Functor.HasLeftDerivedFunctor.mk'
    (siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f)
    (siteAbelianInverseImageExact.{u + 1, u, u + 1, u, z}
      J' K' f).obj.mapDerivedCategoryFactorsh.hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The homotopy abelian inverse-image/pushforward adjunction descends to
derived categories. -/
instance derived.hasPair :
    CategoryTheory.Adjunction.TotalDerived.HasPair
      (G := (f.sheafPushforwardContinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
        (up ℤ))
      (F := (f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K').mapHomotopyCategory
        (up ℤ))
      (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ))
      (HomotopyCategory.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ))
      (L1 := DerivedCategory.Qh (C := Sheaf K' AddCommGrpCat.{z}))
      (L2 := DerivedCategory.Qh (C := Sheaf J' AddCommGrpCat.{z})) := by
  let W₁ := HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)
  let W₂ := HomotopyCategory.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ)
  let L := siteAbelianInverseImageExact.{u + 1, u, u + 1, u, z} J' K' f
  let R := f.sheafPushforwardCocontinuous AddCommGrpCat.{z} J' K'
  let LF := (inverseImageToDerived J' K' f).totalLeftDerived DerivedCategory.Qh W₁
  let RF := (toDerived J' K' f).totalRightDerived DerivedCategory.Qh W₂
  let α := (inverseImageToDerived J' K' f).totalLeftDerivedCounit DerivedCategory.Qh W₁
  let β := (toDerived J' K' f).totalRightDerivedUnit DerivedCategory.Qh W₂
  let e : LF ≅ L.mapDerivedCategory :=
    Functor.leftDerivedNatIso LF L.mapDerivedCategory α
      L.obj.mapDerivedCategoryFactorsh.hom W₁ (Iso.refl _)
  have hG : W₁.IsInvertedBy (inverseImageToDerived J' K' f) :=
    (MorphismProperty.IsInvertedBy.iff_of_iso W₁ L.obj.mapDerivedCategoryFactorsh).1
      (MorphismProperty.IsInvertedBy.of_comp W₁ DerivedCategory.Qh
        (Localization.inverts DerivedCategory.Qh W₁) L.mapDerivedCategory)
  haveI : IsIso α := Functor.isIso_of_isLeftDerivedFunctor_of_inverts LF α hG
  refine { toIsLeftDerivedFunctor := ?_, toIsRightDerivedFunctor := ?_ }
  · exact Functor.isLeftDerivedFunctor_of_inverts W₁ (LF ⋙ RF)
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso α) RF)
  · let q := HomotopyCategory.quotient (Sheaf J' AddCommGrpCat.{z}) (up ℤ)
    let δ := CategoryTheory.Adjunction.Derived.rightLeftUnit L.mapDerivedCategory β
    let γ := CategoryTheory.Adjunction.Derived.KInjective.rightLeftUnit L R
    let sourceIso : q ⋙ (toDerived J' K' f ⋙ L.mapDerivedCategory) ≅
        (R.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙ L.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.Homotopy.cochainIso R) L.mapDerivedCategory
    haveI : (toDerived J' K' f ⋙ L.mapDerivedCategory).IsLeftKanExtension sourceIso.inv :=
      isLeftKanExtension_of_fullyFaithful_precomp q _ sourceIso.symm
    letI := CategoryTheory.Adjunction.Derived.KInjective.hasPair L R
    haveI : (RF ⋙ L.mapDerivedCategory).IsLeftKanExtension γ :=
      Functor.IsRightDerivedFunctor.isLeftKanExtension _ γ
        (HomologicalComplex.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ))
    have hHom : (RF ⋙ L.mapDerivedCategory).IsLeftKanExtension δ :=
      (Functor.isLeftKanExtension_iff_postcompose sourceIso.inv
        DerivedCategory.Q (DerivedCategory.quotientCompQhIso _) δ γ (by
          ext A
          simp [sourceIso, δ, γ, CategoryTheory.Adjunction.Derived.rightLeftUnit,
            CategoryTheory.Adjunction.Derived.KInjective.rightLeftUnit,
            Functor.RightDerived.Homotopy.cochainUnit,
            Functor.RightDerived.Homotopy.unit, Category.assoc, ← Functor.map_comp]
          rfl)).2
        inferInstance
    refine ⟨(Functor.isLeftKanExtension_iff_of_iso₂
      (CategoryTheory.Adjunction.Derived.rightLeftUnit LF β) δ
      (Functor.isoWhiskerLeft (toDerived J' K' f) e) (Functor.isoWhiskerLeft RF e) ?_).2 hHom⟩
    ext X
    simpa only [δ, CategoryTheory.Adjunction.Derived.rightLeftUnit, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Category.comp_id, Category.id_comp, RF, Functor.comp_obj] using!
      e.hom.naturality (β.app X)

/-- Total right-derived abelian pushforward. -/
abbrev derived :
    DerivedCategory (Sheaf J' AddCommGrpCat.{z}) ⥤
      DerivedCategory (Sheaf K' AddCommGrpCat.{z}) :=
  Functor.totalRightDerived (toDerived J' K' f)
    DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ))

/-- The total-derived abelian inverse-image/pushforward adjunction. -/
def derived.totalAdjunction :
    Functor.totalLeftDerived (inverseImageToDerived J' K' f)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)) ⊣
      derived J' K' f :=
  CategoryTheory.Adjunction.TotalDerived.HasPair.derived
    (Adjunction.mapHomotopyCategoryAdjunction
      (f.sheafAdjunctionCocontinuous AddCommGrpCat.{z} J' K'))
    (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ))
    (HomotopyCategory.quasiIso (Sheaf J' AddCommGrpCat.{z}) (up ℤ))

/-- The total left-derived abelian inverse image agrees with the exact derived
inverse image. -/
def inverseImageTotalDerivedIso :
    Functor.totalLeftDerived (inverseImageToDerived J' K' f)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)) ≅
      siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f :=
  Functor.leftDerivedNatIso
    (Functor.totalLeftDerived (inverseImageToDerived J' K' f)
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)))
    (siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f)
    ((inverseImageToDerived J' K' f).totalLeftDerivedCounit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ)))
    (siteAbelianInverseImageExact.{u + 1, u, u + 1, u, z}
        J' K' f).obj.mapDerivedCategoryFactorsh.hom
    (HomotopyCategory.quasiIso (Sheaf K' AddCommGrpCat.{z}) (up ℤ))
    (Iso.refl _)

/-- Derived abelian inverse image is left adjoint to total right-derived
pushforward. -/
def derived.adjunction :
    siteAbelianInverseImageDerived.{u + 1, u, u + 1, u, z} J' K' f ⊣
      derived J' K' f :=
  (derived.totalAdjunction J' K' f).ofNatIsoLeft
    (inverseImageTotalDerivedIso J' K' f)

end CategoryTheory.Functor.AbelianPushforward
