module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Localization
public import ReasLib.CategoryTheory.Adjunction.Derived.Total.Computation
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Derived Adjunctions with a Descended Right Adjoint

This file compares arbitrary left- and right-derived models with localization lifts.  It then
transports Mathlib's derived adjunction across such a comparison on the right.  The construction
is independent of differential graded algebras and can be reused for any pair of localization
functors.
-/

@[expose] public section

noncomputable section

universe uC uD uH vC vD vH
universe uC1 uC2 uD1 uD2 vC1 vC2 vD1 vD2

namespace CategoryTheory.Functor

namespace IsRightDerivedFunctor

variable {C : Type uC} {D : Type uD} {H : Type uH}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable {F G : C ⥤ H} (W : MorphismProperty C)
variable {L : C ⥤ D} [L.IsLocalization W]

/-- A right-derived model of a functor naturally isomorphic to an inverted functor is canonically
isomorphic to the latter functor's localization lift. -/
@[stacks 0BYX "right-derived functor as a descended restriction functor"]
noncomputable def isoLiftOfIso (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] (hG : W.IsInvertedBy G) (e : F ≅ G) :
    RF ≅ Localization.lift G hG L :=
  Functor.rightDerivedNatIso RF (Localization.lift G hG L)
    α (Localization.fac G hG L).inv W e

end IsRightDerivedFunctor

namespace RightDerived

variable {C : Type uC} {D : Type uD} {H : Type uH}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable {F G : C ⥤ H} (W : MorphismProperty C)
variable {L : C ⥤ D} [L.IsLocalization W]

/-- The total right-derived functor of a functor naturally isomorphic to an inverted functor is
canonically isomorphic to the latter functor's localization lift. -/
@[stacks 0BYX "total right-derived functor as a localization lift"]
noncomputable def totalIsoLiftOfIso [F.HasRightDerivedFunctor W]
    (hG : W.IsInvertedBy G) (e : F ≅ G) :
    F.totalRightDerived L W ≅ Localization.lift G hG L :=
  IsRightDerivedFunctor.isoLiftOfIso W (F.totalRightDerived L W)
    (F.totalRightDerivedUnit L W) hG e

end RightDerived

namespace IsLeftDerivedFunctor

variable {C : Type uC} {D : Type uD} {H : Type uH}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable {F G : C ⥤ H} (W : MorphismProperty C)
variable {L : C ⥤ D} [L.IsLocalization W]

/-- The localization lift of an inverted functor is canonically isomorphic to any left-derived
model of a naturally isomorphic functor. -/
@[stacks 0BYX "descended restriction as a derived tensor functor"]
noncomputable def liftIsoOfIso (LF : D ⥤ H) (α : L ⋙ LF ⟶ G)
    [LF.IsLeftDerivedFunctor α W] (hF : W.IsInvertedBy F) (e : F ≅ G) :
    Localization.lift F hF L ≅ LF :=
  Functor.leftDerivedNatIso (Localization.lift F hF L) LF
    (Localization.fac F hF L).hom α W e

end IsLeftDerivedFunctor

namespace LeftDerived

variable {C : Type uC} {D : Type uD} {H : Type uH}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable {F G : C ⥤ H} (W : MorphismProperty C)
variable {L : C ⥤ D} [L.IsLocalization W]

/-- The localization lift of an inverted functor is canonically isomorphic to the total
left-derived functor of a naturally isomorphic functor. -/
@[stacks 0BYX "localization lift as a total left-derived functor"]
noncomputable def liftIsoTotalOfIso [G.HasLeftDerivedFunctor W]
    (hF : W.IsInvertedBy F) (e : F ≅ G) :
    Localization.lift F hF L ≅ G.totalLeftDerived L W :=
  IsLeftDerivedFunctor.liftIsoOfIso W (G.totalLeftDerived L W)
    (G.totalLeftDerivedCounit L W) hF e

end LeftDerived

namespace DerivedLocalization

variable {C1 : Type uC1} {C2 : Type uC2} {D1 : Type uD1} {D2 : Type uD2}
  [Category.{vC1} C1] [Category.{vC2} C2]
  [Category.{vD1} D1] [Category.{vD2} D2]
  (T : C1 ⥤ C2) (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
  (L1 : C1 ⥤ D1) (L2 : C2 ⥤ D2) [L1.IsLocalization W1] [L2.IsLocalization W2]

/-- The comparison of source functors is induced by the specified localization functor,
not by a supplied isomorphism of derived models. -/
noncomputable def sourceIso :
    (T ⋙ L2) ⋙ (Localization.equivalenceFromModel L2 W2).inverse ≅ T ⋙ W2.Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft T (Localization.compEquivalenceFromModelInverseIso L2 W2)

/-- Source-defined left-derived values remain source-defined after returning from a
localization model to the canonical localization. -/
theorem leftEverywhereDefined
    [LeftDerived.EverywhereDefined (T ⋙ L2) W1] :
    LeftDerived.EverywhereDefined (T ⋙ W2.Q) W1 := by
  refine ⟨fun X ↦ ⟨?_⟩⟩
  exact IsCofiltered.IsEssentiallyConstant.ofIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (StructuredArrow.proj (W1.Q.obj X) W1.Q)
        (sourceIso T W2 L2))
    ((LeftDerived.DefinedAt.isEssentiallyConstant
      (F := T ⋙ L2) (S := W1) (X := X)).map
        (Localization.equivalenceFromModel L2 W2).inverse)

/-- The analogous transport of source-defined right-derived values. -/
theorem rightEverywhereDefined
    [RightDerived.EverywhereDefined (T ⋙ L2) W1] :
    RightDerived.EverywhereDefined (T ⋙ W2.Q) W1 := by
  refine ⟨fun X ↦ ⟨?_⟩⟩
  exact IsFiltered.IsEssentiallyConstant.ofIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CostructuredArrow.proj W1.Q (W1.Q.obj X))
        (sourceIso T W2 L2))
    ((RightDerived.DefinedAt.isEssentiallyConstant
      (F := T ⋙ L2) (S := W1) (X := X)).map
        (Localization.equivalenceFromModel L2 W2).inverse)

section Left

variable [(T ⋙ W2.Q).HasPointwiseLeftDerivedFunctor W1]
  [(T ⋙ L2).HasPointwiseLeftDerivedFunctor W1]

/-- Counit of the canonical left-derived model, pulled back along the specified
localization equivalence on its domain. -/
noncomputable def canonicalLeftCounit :
    L1 ⋙ ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalLeftDerived W1.Q W1) ⟶ T ⋙ W2.Q :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Localization.compEquivalenceFromModelInverseIso L1 W1).hom _ ≫
      (T ⋙ W2.Q).totalLeftDerivedCounit W1.Q W1

/-- Counit of the chosen total left-derived model, sent back to the canonical target. -/
noncomputable def modelLeftCounit :
    L1 ⋙ ((T ⋙ L2).totalLeftDerived L1 W1 ⋙
      (Localization.equivalenceFromModel L2 W2).inverse) ⟶
        (T ⋙ L2) ⋙ (Localization.equivalenceFromModel L2 W2).inverse :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((T ⋙ L2).totalLeftDerivedCounit L1 W1) _

theorem canonicalLeft_isKan :
    ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalLeftDerived W1.Q W1).IsRightKanExtension
        (canonicalLeftCounit T W1 W2 L1) := by
  exact (Functor.isRightKanExtension_iff_postcomp₁ _
    (Localization.compEquivalenceFromModelInverseIso L1 W1)
    ((T ⋙ W2.Q).totalLeftDerivedCounit W1.Q W1)).mp
      (IsLeftDerivedFunctor.isRightKanExtension _ _ W1)

omit [(T ⋙ W2.Q).HasPointwiseLeftDerivedFunctor W1] in
theorem modelLeft_isKan :
    ((T ⋙ L2).totalLeftDerived L1 W1 ⋙
      (Localization.equivalenceFromModel L2 W2).inverse).IsRightKanExtension
        (modelLeftCounit T W1 W2 L1 L2) := by
  letI := (T ⋙ L2).hasPointwiseRightKanExtension_of_hasPointwiseLeftDerivedFunctor L1
  letI := IsLeftDerivedFunctor.isRightKanExtension
    ((T ⋙ L2).totalLeftDerived L1 W1) ((T ⋙ L2).totalLeftDerivedCounit L1 W1) W1
  exact Functor.PreservesRightKanExtension.preserves
    ((T ⋙ L2).totalLeftDerived L1 W1) ((T ⋙ L2).totalLeftDerivedCounit L1 W1)

/-- The canonical comparison of the left-derived functors on an arbitrary localization model.
Both directions are the mediating maps of the two right Kan extension universal properties. -/
noncomputable def leftIso :
    (Localization.equivalenceFromModel L1 W1).inverse ⋙
        (T ⋙ W2.Q).totalLeftDerived W1.Q W1 ≅
      (T ⋙ L2).totalLeftDerived L1 W1 ⋙
        (Localization.equivalenceFromModel L2 W2).inverse := by
  letI := canonicalLeft_isKan T W1 W2 L1
  letI := modelLeft_isKan T W1 W2 L1 L2
  exact Functor.rightKanExtensionUniqueOfIso _ (canonicalLeftCounit T W1 W2 L1)
    (sourceIso T W2 L2).symm _ (modelLeftCounit T W1 W2 L1 L2)

/-- The left comparison preserves the specified derived counits. -/
theorem leftIso_hom_fac :
    Functor.whiskerLeft L1 (leftIso T W1 W2 L1 L2).hom ≫
        modelLeftCounit T W1 W2 L1 L2 =
      canonicalLeftCounit T W1 W2 L1 ≫ (sourceIso T W2 L2).inv := by
  letI := canonicalLeft_isKan T W1 W2 L1
  letI := modelLeft_isKan T W1 W2 L1 L2
  exact Functor.liftOfIsRightKanExtension_fac
    ((T ⋙ L2).totalLeftDerived L1 W1 ⋙
      (Localization.equivalenceFromModel L2 W2).inverse)
    (modelLeftCounit T W1 W2 L1 L2) _
    (canonicalLeftCounit T W1 W2 L1 ≫ (sourceIso T W2 L2).inv)

/-- The inverse left comparison preserves the derived counits. -/
theorem leftIso_inv_fac :
    Functor.whiskerLeft L1 (leftIso T W1 W2 L1 L2).inv ≫
        canonicalLeftCounit T W1 W2 L1 =
      modelLeftCounit T W1 W2 L1 L2 ≫ (sourceIso T W2 L2).hom := by
  letI := canonicalLeft_isKan T W1 W2 L1
  letI := modelLeft_isKan T W1 W2 L1 L2
  exact Functor.liftOfIsRightKanExtension_fac
    ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalLeftDerived W1.Q W1)
    (canonicalLeftCounit T W1 W2 L1) _
    (modelLeftCounit T W1 W2 L1 L2 ≫ (sourceIso T W2 L2).hom)

/-- The left comparison is uniquely determined by its counit equation. -/
theorem leftIso_hom_unique
    (γ : (Localization.equivalenceFromModel L1 W1).inverse ⋙
        (T ⋙ W2.Q).totalLeftDerived W1.Q W1 ⟶
      (T ⋙ L2).totalLeftDerived L1 W1 ⋙
        (Localization.equivalenceFromModel L2 W2).inverse)
    (hγ : Functor.whiskerLeft L1 γ ≫ modelLeftCounit T W1 W2 L1 L2 =
      canonicalLeftCounit T W1 W2 L1 ≫ (sourceIso T W2 L2).inv) :
    γ = (leftIso T W1 W2 L1 L2).hom := by
  letI := modelLeft_isKan T W1 W2 L1 L2
  exact Functor.hom_ext_of_isRightKanExtension _
    (modelLeftCounit T W1 W2 L1 L2) γ _
    (hγ.trans (leftIso_hom_fac T W1 W2 L1 L2).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The left comparison counit identity at a source object. -/
@[reassoc]
theorem leftIso_hom_fac_app (X : C1) :
    (leftIso T W1 W2 L1 L2).hom.app (L1.obj X) ≫
        (Localization.equivalenceFromModel L2 W2).inverse.map
          (((T ⋙ L2).totalLeftDerivedCounit L1 W1).app X) =
      ((T ⋙ W2.Q).totalLeftDerived W1.Q W1).map
          ((Localization.compEquivalenceFromModelInverseIso L1 W1).hom.app X) ≫
        ((T ⋙ W2.Q).totalLeftDerivedCounit W1.Q W1).app X ≫
          (Localization.compEquivalenceFromModelInverseIso L2 W2).inv.app (T.obj X) := by
  simpa [canonicalLeftCounit, modelLeftCounit, sourceIso, Functor.comp_obj, Category.assoc] using
    congr_app (leftIso_hom_fac T W1 W2 L1 L2) X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse left comparison obeys the same counit identity. -/
@[reassoc]
theorem leftIso_inv_fac_app (X : C1) :
    (leftIso T W1 W2 L1 L2).inv.app (L1.obj X) ≫
        ((T ⋙ W2.Q).totalLeftDerived W1.Q W1).map
          ((Localization.compEquivalenceFromModelInverseIso L1 W1).hom.app X) ≫
        ((T ⋙ W2.Q).totalLeftDerivedCounit W1.Q W1).app X =
      (Localization.equivalenceFromModel L2 W2).inverse.map
          (((T ⋙ L2).totalLeftDerivedCounit L1 W1).app X) ≫
        (Localization.compEquivalenceFromModelInverseIso L2 W2).hom.app (T.obj X) := by
  simpa [canonicalLeftCounit, modelLeftCounit, sourceIso, Functor.comp_obj, Category.assoc] using
    congr_app (leftIso_inv_fac T W1 W2 L1 L2) X

end Left

section Right

variable [(T ⋙ W2.Q).HasPointwiseRightDerivedFunctor W1]
  [(T ⋙ L2).HasPointwiseRightDerivedFunctor W1]

/-- Unit of the canonical right-derived model, pulled back along the specified equivalence. -/
noncomputable def canonicalRightUnit :
    T ⋙ W2.Q ⟶ L1 ⋙ ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalRightDerived W1.Q W1) :=
  (T ⋙ W2.Q).totalRightDerivedUnit W1.Q W1 ≫
    Functor.whiskerRight (Localization.compEquivalenceFromModelInverseIso L1 W1).inv _ ≫
      (Functor.associator _ _ _).hom

/-- Unit of the chosen total right-derived model, sent back to the canonical target. -/
noncomputable def modelRightUnit :
    (T ⋙ L2) ⋙ (Localization.equivalenceFromModel L2 W2).inverse ⟶
      L1 ⋙ ((T ⋙ L2).totalRightDerived L1 W1 ⋙
        (Localization.equivalenceFromModel L2 W2).inverse) :=
  Functor.whiskerRight ((T ⋙ L2).totalRightDerivedUnit L1 W1) _ ≫
    (Functor.associator _ _ _).hom

theorem canonicalRight_isKan :
    ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalRightDerived W1.Q W1).IsLeftKanExtension
        (canonicalRightUnit T W1 W2 L1) := by
  exact (Functor.isLeftKanExtension_iff_postcomp₁ _
    (Localization.compEquivalenceFromModelInverseIso L1 W1)
    ((T ⋙ W2.Q).totalRightDerivedUnit W1.Q W1)).mp
      (IsRightDerivedFunctor.isLeftKanExtension _ _ W1)

omit [(T ⋙ W2.Q).HasPointwiseRightDerivedFunctor W1] in
theorem modelRight_isKan :
    ((T ⋙ L2).totalRightDerived L1 W1 ⋙
      (Localization.equivalenceFromModel L2 W2).inverse).IsLeftKanExtension
        (modelRightUnit T W1 W2 L1 L2) := by
  letI := (T ⋙ L2).hasPointwiseLeftKanExtension_of_hasPointwiseRightDerivedFunctor L1
  letI := IsRightDerivedFunctor.isLeftKanExtension
    ((T ⋙ L2).totalRightDerived L1 W1) ((T ⋙ L2).totalRightDerivedUnit L1 W1) W1
  exact Functor.PreservesLeftKanExtension.preserves
    ((T ⋙ L2).totalRightDerived L1 W1) ((T ⋙ L2).totalRightDerivedUnit L1 W1)

/-- The canonical comparison of the right-derived functors on an arbitrary localization model.
Its two maps are supplied by the left Kan extension universal properties. -/
noncomputable def rightIso :
    (Localization.equivalenceFromModel L1 W1).inverse ⋙
        (T ⋙ W2.Q).totalRightDerived W1.Q W1 ≅
      (T ⋙ L2).totalRightDerived L1 W1 ⋙
        (Localization.equivalenceFromModel L2 W2).inverse := by
  letI := canonicalRight_isKan T W1 W2 L1
  letI := modelRight_isKan T W1 W2 L1 L2
  exact Functor.leftKanExtensionUniqueOfIso _ (canonicalRightUnit T W1 W2 L1)
    (sourceIso T W2 L2).symm _ (modelRightUnit T W1 W2 L1 L2)

/-- The right comparison preserves the specified derived units. -/
theorem rightIso_hom_fac :
    canonicalRightUnit T W1 W2 L1 ≫
        Functor.whiskerLeft L1 (rightIso T W1 W2 L1 L2).hom =
      (sourceIso T W2 L2).inv ≫ modelRightUnit T W1 W2 L1 L2 := by
  letI := canonicalRight_isKan T W1 W2 L1
  letI := modelRight_isKan T W1 W2 L1 L2
  exact Functor.descOfIsLeftKanExtension_fac
    ((Localization.equivalenceFromModel L1 W1).inverse ⋙
      (T ⋙ W2.Q).totalRightDerived W1.Q W1)
    (canonicalRightUnit T W1 W2 L1) _
    ((sourceIso T W2 L2).inv ≫ modelRightUnit T W1 W2 L1 L2)

/-- The inverse right comparison preserves the derived units. -/
theorem rightIso_inv_fac :
    modelRightUnit T W1 W2 L1 L2 ≫
        Functor.whiskerLeft L1 (rightIso T W1 W2 L1 L2).inv =
      (sourceIso T W2 L2).hom ≫ canonicalRightUnit T W1 W2 L1 := by
  letI := canonicalRight_isKan T W1 W2 L1
  letI := modelRight_isKan T W1 W2 L1 L2
  exact Functor.descOfIsLeftKanExtension_fac
    ((T ⋙ L2).totalRightDerived L1 W1 ⋙
      (Localization.equivalenceFromModel L2 W2).inverse)
    (modelRightUnit T W1 W2 L1 L2) _
    ((sourceIso T W2 L2).hom ≫ canonicalRightUnit T W1 W2 L1)

/-- The right comparison is uniquely determined by its unit equation. -/
theorem rightIso_hom_unique
    (γ : (Localization.equivalenceFromModel L1 W1).inverse ⋙
        (T ⋙ W2.Q).totalRightDerived W1.Q W1 ⟶
      (T ⋙ L2).totalRightDerived L1 W1 ⋙
        (Localization.equivalenceFromModel L2 W2).inverse)
    (hγ : canonicalRightUnit T W1 W2 L1 ≫ Functor.whiskerLeft L1 γ =
      (sourceIso T W2 L2).inv ≫ modelRightUnit T W1 W2 L1 L2) :
    γ = (rightIso T W1 W2 L1 L2).hom := by
  letI := canonicalRight_isKan T W1 W2 L1
  exact Functor.hom_ext_of_isLeftKanExtension _
    (canonicalRightUnit T W1 W2 L1) γ _
    (hγ.trans (rightIso_hom_fac T W1 W2 L1 L2).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The right comparison unit identity at a source object. -/
@[reassoc]
theorem rightIso_hom_fac_app (X : C1) :
    ((T ⋙ W2.Q).totalRightDerivedUnit W1.Q W1).app X ≫
        ((T ⋙ W2.Q).totalRightDerived W1.Q W1).map
          ((Localization.compEquivalenceFromModelInverseIso L1 W1).inv.app X) ≫
        (rightIso T W1 W2 L1 L2).hom.app (L1.obj X) =
      (Localization.compEquivalenceFromModelInverseIso L2 W2).inv.app (T.obj X) ≫
        (Localization.equivalenceFromModel L2 W2).inverse.map
          (((T ⋙ L2).totalRightDerivedUnit L1 W1).app X) := by
  simpa [canonicalRightUnit, modelRightUnit, sourceIso, Functor.comp_obj, Category.assoc] using
    congr_app (rightIso_hom_fac T W1 W2 L1 L2) X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse right comparison obeys the same unit identity. -/
@[reassoc]
theorem rightIso_inv_fac_app (X : C1) :
    (Localization.equivalenceFromModel L2 W2).inverse.map
          (((T ⋙ L2).totalRightDerivedUnit L1 W1).app X) ≫
        (rightIso T W1 W2 L1 L2).inv.app (L1.obj X) =
      (Localization.compEquivalenceFromModelInverseIso L2 W2).hom.app (T.obj X) ≫
        ((T ⋙ W2.Q).totalRightDerivedUnit W1.Q W1).app X ≫
        ((T ⋙ W2.Q).totalRightDerived W1.Q W1).map
          ((Localization.compEquivalenceFromModelInverseIso L1 W1).inv.app X) := by
  simpa [canonicalRightUnit, modelRightUnit, sourceIso, Functor.comp_obj, Category.assoc] using
    congr_app (rightIso_inv_fac T W1 W2 L1 L2) X

end Right

end DerivedLocalization

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction.Derived

variable {C1 : Type uC1} {C2 : Type uC2} {D1 : Type uD1} {D2 : Type uD2}
variable [Category.{vC1} C1] [Category.{vC2} C2]
variable [Category.{vD1} D1] [Category.{vD2} D2]
variable {G : C1 ⥤ C2} {F : C2 ⥤ C1} {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}

/-- The structure map for postcomposing a left-derived model with a right-derived model. -/
abbrev leftRightFactor {LF : D1 ⥤ D2} (RF : D2 ⥤ D1)
    (α : L1 ⋙ LF ⟶ G ⋙ L2) :
    L1 ⋙ (LF ⋙ RF) ⟶ (G ⋙ L2) ⋙ RF :=
  (Functor.associator L1 LF RF).inv ≫ Functor.whiskerRight α RF

/-- The structure map for postcomposing a right-derived model with a left-derived model. -/
abbrev rightLeftUnit (LF : D1 ⥤ D2) {RF : D2 ⥤ D1}
    (β : F ⋙ L1 ⟶ L2 ⋙ RF) :
    (F ⋙ L1) ⋙ LF ⟶ L2 ⋙ (RF ⋙ LF) :=
  Functor.whiskerRight β LF ≫ (Functor.associator L2 RF LF).hom

/-- The two composite-derived hypotheses of `Adjunction.derived`, for specified models and
structure maps. This only asks for stability under postcomposition with the other model, rather
than absoluteness under every functor. The individual derived-functor hypotheses are separate.

This is the common owner of the total-derived, bounded-below, K-injective, and topology-comparison
pair conditions. The total-derived `HasPair` is a transparent specialization. The other facades
retain their legacy fields and provide `hasPair_iff_derivedHasPair` and one-way instance bridges
to this class. -/
class HasPair (LF : D1 ⥤ D2) (RF : D2 ⥤ D1)
    (α : L1 ⋙ LF ⟶ G ⋙ L2) (β : F ⋙ L1 ⟶ L2 ⋙ RF)
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    [L1.IsLocalization W1] [L2.IsLocalization W2] : Prop extends
    (LF ⋙ RF).IsLeftDerivedFunctor (leftRightFactor RF α) W1,
    (RF ⋙ LF).IsRightDerivedFunctor (rightLeftUnit LF β) W2

/-- The common pair condition is exactly the conjunction of Mathlib's composite hypotheses. -/
theorem hasPair_iff (LF : D1 ⥤ D2) (RF : D2 ⥤ D1)
    (α : L1 ⋙ LF ⟶ G ⋙ L2) (β : F ⋙ L1 ⟶ L2 ⋙ RF)
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    [L1.IsLocalization W1] [L2.IsLocalization W2] :
    HasPair LF RF α β W1 W2 ↔
      (LF ⋙ RF).IsLeftDerivedFunctor (leftRightFactor RF α) W1 ∧
      (RF ⋙ LF).IsRightDerivedFunctor (rightLeftUnit LF β) W2 := by
  constructor
  · intro h
    exact ⟨h.toIsLeftDerivedFunctor, h.toIsRightDerivedFunctor⟩
  · rintro ⟨hleft, hright⟩
    exact { toIsLeftDerivedFunctor := hleft, toIsRightDerivedFunctor := hright }

/-- Bridge from the common pair condition to Mathlib's canonical derived adjunction. -/
noncomputable def HasPair.derived (adj : G ⊣ F)
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    {LF : D1 ⥤ D2} {RF : D2 ⥤ D1}
    (α : L1 ⋙ LF ⟶ G ⋙ L2) (β : F ⋙ L1 ⟶ L2 ⋙ RF)
    [LF.IsLeftDerivedFunctor α W1] [RF.IsRightDerivedFunctor β W2]
    [HasPair LF RF α β W1 W2] : LF ⊣ RF :=
  adj.derived W1 W2 α β

end CategoryTheory.Adjunction.Derived

namespace CategoryTheory.Adjunction.TotalDerived

variable {C1 : Type uC1} {C2 : Type uC2} {D1 : Type uD1} {D2 : Type uD2}
variable [Category.{vC1} C1] [Category.{vC2} C2]
variable [Category.{vD1} D1] [Category.{vD2} D2]
variable {G : C1 ⥤ C2} {F : C2 ⥤ C1} (adj : G ⊣ F)

section EverywhereDefined

variable (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
  (L1 : C1 ⥤ D1) (L2 : C2 ⥤ D2)
  [L1.IsLocalization W1] [L2.IsLocalization W2]
  [W2.HasLeftCalculusOfFractions] [W1.HasRightCalculusOfFractions]
  [Functor.RightDerived.EverywhereDefined (F ⋙ L1) W2]
  [Functor.LeftDerived.EverywhereDefined (G ⋙ L2) W1]

open Functor.DerivedLocalization

/-- The source-defined derived adjunction on arbitrary localization models.
The canonical `W.Q` adjunction is restricted along the two specified localization equivalences,
using the derived-functor comparisons determined by their structure maps. -/
@[stacks 09T5]
noncomputable def fromEverywhereDefined :
    (G ⋙ L2).totalLeftDerived L1 W1 ⊣
      (F ⋙ L1).totalRightDerived L2 W2 := by
  letI := leftEverywhereDefined G W1 W2 L2
  letI := rightEverywhereDefined F W2 W1 L1
  exact (CategoryTheory.Adjunction.Total.adjunction adj W2 W1).restrictFullyFaithful
    (Localization.equivalenceFromModel L1 W1).fullyFaithfulInverse
    (Localization.equivalenceFromModel L2 W2).fullyFaithfulInverse
    (leftIso G W1 W2 L1 L2) (rightIso F W2 W1 L2 L1)

/-- The transported unit, computed using the two canonical derived comparisons. -/
theorem fromEverywhereDefined_unit_map_app (X : D1) :
    letI := leftEverywhereDefined G W1 W2 L2
    letI := rightEverywhereDefined F W2 W1 L1
    (Localization.equivalenceFromModel L1 W1).inverse.map
        ((fromEverywhereDefined adj W1 W2 L1 L2).unit.app X) =
      (CategoryTheory.Adjunction.Total.adjunction adj W2 W1).unit.app
          ((Localization.equivalenceFromModel L1 W1).inverse.obj X) ≫
        ((F ⋙ W1.Q).totalRightDerived W2.Q W2).map
          ((leftIso G W1 W2 L1 L2).hom.app X) ≫
        (rightIso F W2 W1 L2 L1).hom.app
          (((G ⋙ L2).totalLeftDerived L1 W1).obj X) :=
by
  letI := leftEverywhereDefined G W1 W2 L2
  letI := rightEverywhereDefined F W2 W1 L1
  exact Adjunction.map_restrictFullyFaithful_unit_app _ _ _ _ _ X

/-- The transported counit, computed using the two canonical derived comparisons. -/
theorem fromEverywhereDefined_counit_map_app (X : D2) :
    letI := leftEverywhereDefined G W1 W2 L2
    letI := rightEverywhereDefined F W2 W1 L1
    (Localization.equivalenceFromModel L2 W2).inverse.map
        ((fromEverywhereDefined adj W1 W2 L1 L2).counit.app X) =
      (leftIso G W1 W2 L1 L2).inv.app
          (((F ⋙ L1).totalRightDerived L2 W2).obj X) ≫
        ((G ⋙ W2.Q).totalLeftDerived W1.Q W1).map
          ((rightIso F W2 W1 L2 L1).inv.app X) ≫
        (CategoryTheory.Adjunction.Total.adjunction adj W2 W1).counit.app
          ((Localization.equivalenceFromModel L2 W2).inverse.obj X) :=
by
  letI := leftEverywhereDefined G W1 W2 L2
  letI := rightEverywhereDefined F W2 W1 L1
  exact Adjunction.map_restrictFullyFaithful_counit_app _ _ _ _ _ X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The derived unit on the specified localization models satisfies the underived unit square. -/
@[stacks 09T5]
theorem fromEverywhereDefined_unit_fac_app (X : C1) :
    (fromEverywhereDefined adj W1 W2 L1 L2).unit.app (L1.obj X) ≫
        ((F ⋙ L1).totalRightDerived L2 W2).map
          (((G ⋙ L2).totalLeftDerivedCounit L1 W1).app X) =
      L1.map (adj.unit.app X) ≫
        ((F ⋙ L1).totalRightDerivedUnit L2 W2).app (G.obj X) := by
  letI := leftEverywhereDefined G W1 W2 L2
  letI := rightEverywhereDefined F W2 W1 L1
  apply (Localization.equivalenceFromModel L1 W1).fullyFaithfulInverse.map_injective
  simp only [Functor.map_comp, Functor.comp_obj, Functor.id_obj]
  erw [fromEverywhereDefined_unit_map_app]
  simp only [Category.assoc]
  erw [← (rightIso F W2 W1 L2 L1).hom.naturality]
  erw [← Functor.map_comp_assoc, leftIso_hom_fac_app]
  simp only [Functor.map_comp, Category.assoc]
  erw [← (CategoryTheory.Adjunction.Total.adjunction adj W2 W1).unit.naturality_assoc]
  erw [CategoryTheory.Adjunction.Total.adjunction_unit_fac_app_assoc]
  simp only [Category.assoc, Functor.id_map]
  erw [rightIso_hom_fac_app]
  erw [← (Localization.compEquivalenceFromModelInverseIso L1 W1).hom.naturality_assoc]
  simp [Functor.comp_obj]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The derived counit on the specified localization models satisfies the underived counit square. -/
@[stacks 09T5]
theorem fromEverywhereDefined_counit_fac_app (X : C2) :
    ((G ⋙ L2).totalLeftDerived L1 W1).map
          (((F ⋙ L1).totalRightDerivedUnit L2 W2).app X) ≫
        (fromEverywhereDefined adj W1 W2 L1 L2).counit.app (L2.obj X) =
      ((G ⋙ L2).totalLeftDerivedCounit L1 W1).app (F.obj X) ≫
        L2.map (adj.counit.app X) := by
  letI := leftEverywhereDefined G W1 W2 L2
  letI := rightEverywhereDefined F W2 W1 L1
  apply (Localization.equivalenceFromModel L2 W2).fullyFaithfulInverse.map_injective
  simp only [Functor.map_comp, Functor.comp_obj, Functor.id_obj]
  erw [fromEverywhereDefined_counit_map_app]
  erw [← Category.assoc, (leftIso G W1 W2 L1 L2).inv.naturality]
  simp only [Category.assoc, Functor.comp_map]
  erw [← Functor.map_comp_assoc, rightIso_inv_fac_app]
  simp only [Functor.map_comp, Category.assoc]
  erw [(CategoryTheory.Adjunction.Total.adjunction adj W2 W1).counit.naturality]
  simp only [Functor.id_map]
  erw [CategoryTheory.Adjunction.Total.adjunction_counit_fac_app_assoc]
  erw [leftIso_inv_fac_app_assoc]
  erw [← (Localization.compEquivalenceFromModelInverseIso L2 W2).hom.naturality_assoc]
  simp [Functor.comp_obj]

end EverywhereDefined

/-- Transparent specialization of `Adjunction.Derived.HasPair` to the canonical total-derived
models. It supplies exactly the composite hypotheses required by `Adjunction.derived`. -/
@[stacks 0BYX "absolute total-derived adjunction pair"]
abbrev HasPair (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2] : Prop :=
  Derived.HasPair ((G ⋙ L2).totalLeftDerived L1 W1)
    ((F ⋙ L1).totalRightDerived L2 W2)
    ((G ⋙ L2).totalLeftDerivedCounit L1 W1)
    ((F ⋙ L1).totalRightDerivedUnit L2 W2) W1 W2

/-- Compatibility constructor for callers supplying the two total-derived universal properties.
The result is the common pair condition, with no additional wrapper. -/
abbrev HasPair.mk {W1 : MorphismProperty C1} {W2 : MorphismProperty C2}
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    (toIsLeftDerivedFunctor :
      ((G ⋙ L2).totalLeftDerived L1 W1 ⋙
        (F ⋙ L1).totalRightDerived L2 W2).IsLeftDerivedFunctor
          (Derived.leftRightFactor ((F ⋙ L1).totalRightDerived L2 W2)
            ((G ⋙ L2).totalLeftDerivedCounit L1 W1)) W1)
    (toIsRightDerivedFunctor :
      ((F ⋙ L1).totalRightDerived L2 W2 ⋙
        (G ⋙ L2).totalLeftDerived L1 W1).IsRightDerivedFunctor
          (Derived.rightLeftUnit ((G ⋙ L2).totalLeftDerived L1 W1)
            ((F ⋙ L1).totalRightDerivedUnit L2 W2)) W2) :
    HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2) :=
  { toIsLeftDerivedFunctor := toIsLeftDerivedFunctor,
    toIsRightDerivedFunctor := toIsRightDerivedFunctor }

/-- Compatibility projection; the inherited instance is owned by `Derived.HasPair`. -/
abbrev HasPair.toIsLeftDerivedFunctor
    {W1 : MorphismProperty C1} {W2 : MorphismProperty C2}
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [self : HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)] :=
  Derived.HasPair.toIsLeftDerivedFunctor (self := self)

/-- Compatibility projection; the inherited instance is owned by `Derived.HasPair`. -/
abbrev HasPair.toIsRightDerivedFunctor
    {W1 : MorphismProperty C1} {W2 : MorphismProperty C2}
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [self : HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)] :=
  Derived.HasPair.toIsRightDerivedFunctor (self := self)

/-- The absolute total-derived pair condition consists exactly of the two composite-derived
conditions used by `Adjunction.derived`. -/
@[stacks 0BYX "absolute total-derived pair criterion"]
theorem hasPair_iff
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2] :
    HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2) ↔
      (((G ⋙ L2).totalLeftDerived L1 W1 ⋙
          (F ⋙ L1).totalRightDerived L2 W2).IsLeftDerivedFunctor
        ((Functor.associator L1 ((G ⋙ L2).totalLeftDerived L1 W1)
              ((F ⋙ L1).totalRightDerived L2 W2)).inv ≫
          Functor.whiskerRight ((G ⋙ L2).totalLeftDerivedCounit L1 W1)
            ((F ⋙ L1).totalRightDerived L2 W2)) W1 ∧
        ((F ⋙ L1).totalRightDerived L2 W2 ⋙
          (G ⋙ L2).totalLeftDerived L1 W1).IsRightDerivedFunctor
        (Functor.whiskerRight ((F ⋙ L1).totalRightDerivedUnit L2 W2)
              ((G ⋙ L2).totalLeftDerived L1 W1) ≫
          (Functor.associator L2 ((F ⋙ L1).totalRightDerived L2 W2)
            ((G ⋙ L2).totalLeftDerived L1 W1)).hom) W2) :=
  Derived.hasPair_iff _ _ _ _ W1 W2

/-- Construct the derived adjunction from the bundled absolute-derived pair condition. -/
@[stacks 0BYX "adjunction from an absolute total-derived pair"]
noncomputable def HasPair.derived
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [h : HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)] :
    (G ⋙ L2).totalLeftDerived L1 W1 ⊣
      (F ⋙ L1).totalRightDerived L2 W2 :=
  Derived.HasPair.derived adj W1 W2
    ((G ⋙ L2).totalLeftDerivedCounit L1 W1)
    ((F ⋙ L1).totalRightDerivedUnit L2 W2)

/-- The total-derived adjunction is independent of the proof of the absolute-derived pair
condition. -/
@[stacks 0BYX "total-derived adjunction proof independence"]
theorem HasPair.derived_eq
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    (h₁ h₂ : HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)) :
    HasPair.derived (G := G) (F := F) (h := h₁) adj W1 W2
      (L1 := L1) (L2 := L2) =
      HasPair.derived (G := G) (F := F) (h := h₂) adj W1 W2
        (L1 := L1) (L2 := L2) := sorry

/-- The unit of the total-derived adjunction satisfies the canonical factorization through the
underived unit and the two derived-functor structure maps. -/
@[stacks 0BYX "total-derived adjunction unit factorization"]
theorem HasPair.derived_unit_fac_app
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)]
    (X : C1) :
    (HasPair.derived adj W1 W2).unit.app (L1.obj X) ≫
        ((F ⋙ L1).totalRightDerived L2 W2).map
          (((G ⋙ L2).totalLeftDerivedCounit L1 W1).app X) =
      L1.map (adj.unit.app X) ≫
        ((F ⋙ L1).totalRightDerivedUnit L2 W2).app (G.obj X) := sorry

/-- The counit of the total-derived adjunction satisfies the canonical factorization through the
underived counit and the two derived-functor structure maps. -/
@[stacks 0BYX "total-derived adjunction counit factorization",
  stacks 0FPI "derived pullback-pushforward counit square"]
theorem HasPair.derived_counit_fac_app
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)]
    (X : C2) :
    ((G ⋙ L2).totalLeftDerived L1 W1).map
          (((F ⋙ L1).totalRightDerivedUnit L2 W2).app X) ≫
        (HasPair.derived adj W1 W2).counit.app (L2.obj X) =
      ((G ⋙ L2).totalLeftDerivedCounit L1 W1).app (F.obj X) ≫
        L2.map (adj.counit.app X) := sorry

/-- If the underived right adjoint is naturally isomorphic to a functor which descends through
the localization, then the canonical total left-derived functor is left adjoint to that descended
functor. -/
@[stacks 0BYX "derived tensor is left adjoint to descended restriction"]
noncomputable def withDescendedRight
    {S : C2 ⥤ C1}
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)]
    (hS : W2.IsInvertedBy (S ⋙ L1)) (e : F ≅ S) :
    (G ⋙ L2).totalLeftDerived L1 W1 ⊣ Localization.lift (S ⋙ L1) hS L2 :=
  (HasPair.derived adj W1 W2).ofNatIsoRight
    (Functor.IsRightDerivedFunctor.isoLiftOfIso W2
      ((F ⋙ L1).totalRightDerived L2 W2)
      ((F ⋙ L1).totalRightDerivedUnit L2 W2) hS
      (Functor.isoWhiskerRight e L1))

/-- The hom-set equivalence induced by `withDescendedRight`. -/
@[stacks 0BYX "derived tensor-Hom equivalence with descended right adjoint"]
noncomputable def homEquivDescendedRight
    {S : C2 ⥤ C1}
    (W1 : MorphismProperty C1) (W2 : MorphismProperty C2)
    {L1 : C1 ⥤ D1} {L2 : C2 ⥤ D2}
    [L1.IsLocalization W1] [L2.IsLocalization W2]
    [(G ⋙ L2).HasLeftDerivedFunctor W1]
    [(F ⋙ L1).HasRightDerivedFunctor W2]
    [HasPair (G := G) (F := F) W1 W2 (L1 := L1) (L2 := L2)]
    (hS : W2.IsInvertedBy (S ⋙ L1)) (e : F ≅ S) (X : D1) (Y : D2) :
    (((G ⋙ L2).totalLeftDerived L1 W1).obj X ⟶ Y) ≃
      (X ⟶ (Localization.lift (S ⋙ L1) hS L2).obj Y) :=
  (withDescendedRight adj W1 W2 hS e).homEquiv X Y

end CategoryTheory.Adjunction.TotalDerived
