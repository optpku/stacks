module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison

/-!
# Derived étale-to-pro-étale adjunction

The bounded-below derived adjunction `ε⁻¹ ⊣ Rε_*` induced by `etaleToProEt`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify (ProEt.topology X) AddCommGrpCat.{u + 1}]

-- Use the given sheafification witness directly, avoiding a broad right-adjoint search.
local instance : HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{u + 1} :=
  HasSheafify.isRightAdjoint

/-- Restriction of abelian sheaves preserves addition of morphisms pointwise. -/
instance etaleToProEtSheaf_additive :
    (etaleToProEtSheaf X AddCommGrpCat.{u + 1}).Additive where
  map_add := by
    intro F G f g
    ext U
    rfl

attribute [-instance] Functor.sheafPushforwardContinuous_additive in
/-- The bounded-below right-derived functor of abelian `ε_*` exists. -/
instance etaleToProEtSheaf_hasRightDerivedFunctor :
    letI := etaleToProEtSheaf_additive X
    (etaleToProEtSheaf X AddCommGrpCat.{u + 1}).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1})) := by
  letI := etaleToProEtSheaf_additive X
  exact Functor.HasRightDerivedFunctor.mk'
    (α := (etaleToProEtSheaf X AddCommGrpCat.{u + 1}).rightDerivedFunctorPlusUnit)

attribute [-instance] Functor.sheafPushforwardContinuous_additive in
/-- Bounded-below derived direct image `Rε_*` on `D⁺`. -/
def etaleToProEt_plusPushforward :
    DerivedCategory.Plus (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  letI := etaleToProEtSheaf_additive X
  exact Adjunction.Derived.Plus.right (etaleToProEtSheaf X AddCommGrpCat.{u + 1})

/-- Derived direct image `Rε_*` is the bounded-below right-derived functor of abelian
`etaleToProEtSheaf`. -/
theorem etaleToProEt_plusPushforward_eq :
    etaleToProEt_plusPushforward X =
      Adjunction.Derived.Plus.right (etaleToProEtSheaf X AddCommGrpCat.{u + 1}) :=
  rfl

variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleToProEt X).op.HasLeftKanExtension F]

local instance : HasColimitsOfSize.{u, u + 1} AddCommGrpCat.{u + 1} := by
  infer_instance

local instance (Y : X.ProEtᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (etaleToProEt X).op Y) AddCommGrpCat.{u + 1} :=
  HasColimitsOfSize.has_colimits_of_shape _

local instance (F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (etaleToProEt X).op.HasPointwiseLeftKanExtension F :=
  fun _ => HasColimitsOfShape.has_colimit _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the left Kan extension on abelian presheaves is a colimit over
the corresponding costructured-arrow category. -/
private def etaleToProEtAbelianLanEvaluationIso (Y : X.ProEtᵒᵖ) :
    (etaleToProEt X).op.lan ⋙
      (CategoryTheory.evaluation X.ProEtᵒᵖ AddCommGrpCat.{u + 1}).obj Y ≅
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj
        (CostructuredArrow.proj (etaleToProEt X).op Y) ⋙ colim :=
  NatIso.ofComponents (fun F =>
    (etaleToProEt X).op.leftKanExtensionObjIsoColimit F Y) (fun {F₁ F₂} φ => by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
      (etaleToProEt X).op F₁ Y).hom_ext
    intro T
    have h₂ := congr_app ((etaleToProEt X).op.lanUnit.naturality φ) T.left
    change φ.app T.left ≫ ((etaleToProEt X).op.leftKanExtensionUnit F₂).app T.left =
      ((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.lan.map φ).app ((etaleToProEt X).op.obj T.left) at h₂
    change
      (((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₁).map T.hom) ≫
          (((etaleToProEt X).op.lan.map φ).app Y ≫
            ((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₂ Y).hom) =
      (((etaleToProEt X).op.leftKanExtensionUnit F₁).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₁).map T.hom) ≫
          (((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₁ Y).hom ≫
            colim.map (Functor.whiskerLeft (CostructuredArrow.proj _ Y) φ))
    simp only [Category.assoc, NatTrans.naturality_assoc,
      ← reassoc_of% h₂, Functor.ι_leftKanExtensionObjIsoColimit_hom_assoc]
    change φ.app T.left ≫
        ((etaleToProEt X).op.leftKanExtensionUnit F₂).app T.left ≫
        ((etaleToProEt X).op.leftKanExtension F₂).map T.hom ≫
        ((etaleToProEt X).op.leftKanExtensionObjIsoColimit F₂ Y).hom =
      colimit.ι _ T ≫ colimMap (Functor.whiskerLeft (CostructuredArrow.proj _ Y) φ)
    rw [Functor.ι_leftKanExtensionObjIsoColimit_hom, ι_colimMap]
    rfl)

/-- The sheaf-level adjunction unit of abelian `ε⁻¹ ⊣ ε_*` is an isomorphism. -/
instance etaleToProEt_sheafAdjunction_addCommGrp_unit_app_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso ((etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1}).unit.app F) :=
  sorry

/-- Higher direct images `R^q ε_* (ε⁻¹ I)` vanish for injective abelian sheaves and `0 < q`. -/
theorem etaleToProEtSheaf_rightDerived_pullback_isZero
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) [Injective I]
    (q : ℕ) (hq : 0 < q) :
    IsZero
      (((etaleToProEtSheaf X AddCommGrpCat.{u + 1}).rightDerived q).obj
        ((etaleToProEtPullback X AddCommGrpCat.{u + 1}).obj I)) :=
  sorry

/-- Inverse image of abelian sheaves from the small étale site to the small
pro-étale site preserves finite limits. -/
instance etaleToProEtPullback_addCommGrp_preservesFiniteLimits :
    PreservesFiniteLimits (etaleToProEtPullback X AddCommGrpCat.{u + 1}) := by
  letI : RepresentablyFlat (etaleToProEt X) :=
    flat_of_preservesFiniteLimits (etaleToProEt X)
  have : PreservesFiniteLimits
      ((etaleToProEt X).op.lan :
        (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) := by
    have : AB5OfSize.{u, u + 1} AddCommGrpCat.{u + 1} :=
      AB5OfSize_of_univLE AddCommGrpCat.{u + 1}
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u + 1}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation _ J
    intro Y
    have : IsFiltered (CostructuredArrow (etaleToProEt X).op Y) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence (etaleToProEt X) (unop Y))
    letI : HasExactColimitsOfShape (CostructuredArrow (etaleToProEt X).op Y)
        AddCommGrpCat.{u + 1} := AB5OfSize.ofShape _
    letI : PreservesFiniteLimits
        (colim : (CostructuredArrow (etaleToProEt X).op Y ⥤ AddCommGrpCat.{u + 1}) ⥤ _) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    letI : PreservesLimitsOfShape J
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj
          (CostructuredArrow.proj (etaleToProEt X).op Y)) :=
      whiskeringLeft_preservesLimitsOfShape J _
    letI : PreservesLimitsOfShape J
        (colim : (CostructuredArrow (etaleToProEt X).op Y ⥤ AddCommGrpCat.{u + 1}) ⥤ _) :=
      preservesLimitsOfShapeOfPreservesFiniteLimits _ J
    letI : PreservesLimitsOfShape J
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj
          (CostructuredArrow.proj (etaleToProEt X).op Y) ⋙ colim) :=
      comp_preservesLimitsOfShape _ _
    exact preservesLimitsOfShape_of_natIso (etaleToProEtAbelianLanEvaluationIso X Y).symm
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- Inverse image of abelian sheaves from the small étale site to the small
pro-étale site preserves finite colimits. -/
instance etaleToProEtPullback_addCommGrp_preservesFiniteColimits :
    PreservesFiniteColimits (etaleToProEtPullback X AddCommGrpCat.{u + 1}) where
  preservesFiniteColimits J _ _ :=
    (etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1}).leftAdjoint_preservesColimits
      |>.preservesColimitsOfShape (J := J)

/-- Bounded-below derived inverse image `ε⁻¹` on `D⁺`. -/
def etaleToProEt_plusPullback :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  Adjunction.Derived.Plus.left
    (ExactFunctor.of (etaleToProEtPullback X AddCommGrpCat.{u + 1}))

/-- Derived inverse image `ε⁻¹` is the exact-left bounded-below derived functor of abelian
`etaleToProEtPullback`. -/
theorem etaleToProEt_plusPullback_eq :
    etaleToProEt_plusPullback X =
      Adjunction.Derived.Plus.left
        (ExactFunctor.of (etaleToProEtPullback X AddCommGrpCat.{u + 1})) :=
  rfl

attribute [-instance] Functor.sheafPushforwardContinuous_additive in
/-- Bounded-below derived adjunction `ε⁻¹ ⊣ Rε_*` on `D⁺`. -/
def etaleToProEt_plusAdjunction :
    etaleToProEt_plusPullback X ⊣ etaleToProEt_plusPushforward X := by
  letI := etaleToProEtSheaf_additive X
  exact Adjunction.Derived.Plus.adjunction
    (ExactFunctor.of (etaleToProEtPullback X AddCommGrpCat.{u + 1}))
    (etaleToProEtSheaf X AddCommGrpCat.{u + 1})
    (etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1})

/-- The `D⁺` adjunction `ε⁻¹ ⊣ Rε_*` is the exact-left bounded-below derived adjunction of
abelian `ε⁻¹ ⊣ ε_*`. -/
theorem etaleToProEt_plusAdjunction_eq :
    etaleToProEt_plusAdjunction X =
      Adjunction.Derived.Plus.adjunction
        (ExactFunctor.of (etaleToProEtPullback X AddCommGrpCat.{u + 1}))
        (etaleToProEtSheaf X AddCommGrpCat.{u + 1})
        (etaleToProEt_sheafAdjunction X AddCommGrpCat.{u + 1}) :=
  rfl

/-- The canonical derived unit `K ⟶ Rε_* ε⁻¹ K`. -/
def etaleToProEt_derivedUnit
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    K ⟶ (etaleToProEt_plusPushforward X).obj ((etaleToProEt_plusPullback X).obj K) :=
  (etaleToProEt_plusAdjunction X).unit.app K

/-- `etaleToProEt_derivedUnit` is the unit of `etaleToProEt_plusAdjunction`. -/
theorem etaleToProEt_derivedUnit_eq
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    etaleToProEt_derivedUnit X K = (etaleToProEt_plusAdjunction X).unit.app K :=
  rfl

/-- The canonical derived unit from a bounded-below complex of abelian étale sheaves
to its pro-étale inverse-image/direct-image composite is an isomorphism. -/
instance etaleToProEt_plusAdjunction_unit_app_isIso
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso (etaleToProEt_derivedUnit X K) :=
  sorry

/-- The canonical derived unit on an abelian étale sheaf placed in degree zero
is an isomorphism. -/
instance etaleToProEt_plusAdjunction_unit_app_single_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso
      (etaleToProEt_derivedUnit X
        ((DerivedCategory.Plus.singleFunctor
            (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (0 : ℤ)).obj F)) :=
  etaleToProEt_plusAdjunction_unit_app_isIso X _

end AlgebraicGeometry.Scheme

end

end
