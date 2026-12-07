module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Abelian

variable {A B C : Scheme.{u}}

-- The sites have objects in `u + 1` and morphisms in `u`; Mathlib's
-- small-category specialization of this comparison cannot be applied directly.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private def lanEvaluationIso {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (U : D) :
    (F.lan : (C ⥤ AddCommGrpCat.{u + 1}) ⥤ D ⥤ AddCommGrpCat.{u + 1}) ⋙
        (CategoryTheory.evaluation D AddCommGrpCat.{u + 1}).obj U ≅
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj
        (CostructuredArrow.proj F U) ⋙ colim :=
  NatIso.ofComponents (fun G ↦
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G U)
      (colimit.isColimit _)) (fun {G₁ G₂} φ ↦ by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ U).hom_ext
        intro T
        have h₁ := fun (G : C ⥤ AddCommGrpCat.{u + 1}) ↦
          IsColimit.comp_coconePointUniqueUpToIso_hom
            (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G U)
            (colimit.isColimit _) T
        have h₂ := congr_app (F.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)


/-- The direct image on abelian sheaves on small étale sites. -/
noncomputable abbrev directImage (a : A ⟶ B) :
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf B.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (Scheme.smallEtalePullback a).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    B.smallEtaleTopology A.smallEtaleTopology

/-- The inverse image on abelian sheaves on small étale sites. -/
noncomputable abbrev inverseImage (a : A ⟶ B) :
    Sheaf B.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf A.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (Scheme.smallEtalePullback a).sheafPullback AddCommGrpCat.{u + 1}
    B.smallEtaleTopology A.smallEtaleTopology

/-- The inverse image is left adjoint to the direct image on small étale sheaves. -/
noncomputable def adjunction (a : A ⟶ B) : inverseImage a ⊣ directImage a :=
  (Scheme.smallEtalePullback a).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    B.smallEtaleTopology A.smallEtaleTopology

/-- The direct image on abelian small étale sheaves is additive. -/
noncomputable instance directImage_additive (a : A ⟶ B) :
    (directImage a).Additive where
  map_add := by
    intro F G f g
    ext U
    rfl

/-- The inverse image on abelian small étale sheaves preserves finite limits. -/
noncomputable instance inverseImage_preservesFiniteLimits (a : A ⟶ B) :
    PreservesFiniteLimits (inverseImage a) := by
  letI : PreservesFiniteLimits (smallEtalePullback a) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ a))
  letI : RepresentablyFlat (smallEtalePullback a) := flat_of_preservesFiniteLimits _
  dsimp only [inverseImage]
  letI : PreservesFiniteLimits
      ((smallEtalePullback a).op.lan :
        (B.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ A.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation
    intro U
    letI : IsFiltered (CostructuredArrow (smallEtalePullback a).op U) :=
      IsFiltered.of_equivalence
        (structuredArrowOpEquivalence (smallEtalePullback a) (Opposite.unop U))
    letI : IsFiltered (AsSmall.{u + 1}
        (CostructuredArrow (smallEtalePullback a).op U)) :=
      IsFiltered.of_equivalence (AsSmall.equiv (C := CostructuredArrow (smallEtalePullback a).op U))
    letI : HasExactColimitsOfShape (CostructuredArrow (smallEtalePullback a).op U)
        AddCommGrpCat.{u + 1} :=
      HasExactColimitsOfShape.of_domain_equivalence AddCommGrpCat.{u + 1} (AsSmall.equiv (C := CostructuredArrow (smallEtalePullback a).op U)).symm
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIso _ _).symm
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- The inverse image preserves finite colimits because it is a left adjoint. -/
noncomputable instance inverseImage_preservesFiniteColimits (a : A ⟶ B) :
    PreservesFiniteColimits (inverseImage a) :=
  @PreservesColimitsOfSize.preservesFiniteColimits _ _ _ _ (inverseImage a)
    (Adjunction.leftAdjoint_preservesColimits (adjunction a) :
      PreservesColimitsOfSize.{u + 1, u + 1} (inverseImage a))

/-- The inverse image on abelian small étale sheaves is exact. -/
noncomputable abbrev inverseImageExact (a : A ⟶ B) :
    Sheaf B.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ₑ
      Sheaf A.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  ExactFunctor.of (inverseImage a)

/-- Composition of direct images is canonically the direct image of a composite. -/
noncomputable def directImageCompIso (a : A ⟶ B) (b : B ⟶ C) :
    directImage a ⋙ directImage b ≅ directImage (a ≫ b) :=
  let siteIso : Scheme.smallEtalePullback b ⋙ Scheme.smallEtalePullback a ≅
      Scheme.smallEtalePullback (a ≫ b) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) a b).symm
  Functor.sheafPushforwardContinuousComp' siteIso
    AddCommGrpCat.{u + 1} C.smallEtaleTopology B.smallEtaleTopology
      A.smallEtaleTopology

/-- Composition of inverse images is canonically the inverse image of a composite. -/
noncomputable def inverseImageCompIso (a : A ⟶ B) (b : B ⟶ C) :
    inverseImage (a ≫ b) ≅ inverseImage b ⋙ inverseImage a :=
  (Adjunction.leftAdjointCompIso (adjunction b) (adjunction a)
    (adjunction (a ≫ b)) (directImageCompIso a b)).symm

end AlgebraicGeometry.Scheme.Etale.Abelian

end
