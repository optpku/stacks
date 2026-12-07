module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactPrecomposition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/-- Inverse image of an abelian small-étale sheaf along a morphism of schemes. -/
abbrev abelianPullbackAlong {A B : Scheme.{u}} (morphism : A ⟶ B)
    (sheaf : Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleAbelianSheafPullback morphism).obj sheaf

/-- The continuous direct-image functor for abelian sheaves on small étale sites. -/
abbrev abelianPushforwardAlong {A B : Scheme.{u}} (morphism : A ⟶ B) :
    Sheaf A.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf B.smallEtaleTopology AddCommGrpCat.{u} :=
  (smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
    B.smallEtaleTopology A.smallEtaleTopology

/-- Inverse image of abelian small-étale sheaves along a composite is the composite
of the inverse-image functors. -/
def etaleAbelianSheafPullback_comp {A B C : Scheme.{u}}
    (first : B ⟶ A) (second : C ⟶ B) :
    etaleAbelianSheafPullback first ⋙ etaleAbelianSheafPullback second ≅
      etaleAbelianSheafPullback (second ≫ first) :=
  let siteIso : smallEtalePullback first ⋙ smallEtalePullback second ≅
      smallEtalePullback (second ≫ first) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) second first).symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (second ≫ first)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology C.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso AddCommGrpCat.{u}
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

/-- A cartesian square of schemes induces the corresponding square of étale
inverse-image functors. -/
def etaleAbelianSheafPullback_square
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) :
    etaleAbelianSheafPullback g ⋙ etaleAbelianSheafPullback f' ≅
      etaleAbelianSheafPullback f ⋙ etaleAbelianSheafPullback g' :=
  etaleAbelianSheafPullback_comp g f' ≪≫
    eqToIso (congrArg (fun morphism : X' ⟶ Y ↦ etaleAbelianSheafPullback morphism)
      h_cart.w.symm) ≪≫
    (etaleAbelianSheafPullback_comp f g').symm

/-- The underived base-change mate from inverse image of direct image to
direct image of inverse image. -/
def underivedBaseChange
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) :
    abelianPushforwardAlong f ⋙ etaleAbelianSheafPullback g ⟶
      etaleAbelianSheafPullback g' ⋙ abelianPushforwardAlong f' :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleAbelianSheafPullback_square f g f' g' h_cart)

set_option backward.isDefEq.respectTransparency false in
/-- The mate map satisfies the defining counit equation.  This is the
componentwise interface used by local-section calculations; it is a direct
specialization of the generic derived-base-change identity. -/
theorem underivedBaseChange_app_comp_counit
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleAbelianSheafPullback_square f g f' g' h_cart).inv.app
          ((abelianPushforwardAlong f).obj F) ≫
        (etaleAbelianSheafPullback f').map
          ((underivedBaseChange f g f' g' h_cart).app F) ≫
        ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y'.smallEtaleTopology X'.smallEtaleTopology).counit.app
          ((etaleAbelianSheafPullback g').obj F) =
      (etaleAbelianSheafPullback g').map
        (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).counit.app F) := by
  have h := mateEquiv_counit
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleAbelianSheafPullback_square f g f' g' h_cart).hom F
  exact (congrArg
    (fun k ↦ (etaleAbelianSheafPullback_square f g f' g' h_cart).inv.app
      ((abelianPushforwardAlong f).obj F) ≫ k) h).trans
    (by rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp])

/-- The mate is the transpose of the canonical pullback-square map. -/
theorem underivedBaseChange_app_map_spec
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y'.smallEtaleTopology X'.smallEtaleTopology).homEquiv
      ((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F))
      ((etaleAbelianSheafPullback g').obj F)).symm
      ((underivedBaseChange f g f' g' h_cart).app F) =
      (etaleAbelianSheafPullback_square f g f' g' h_cart).hom.app
          ((abelianPushforwardAlong f).obj F) ≫
        (etaleAbelianSheafPullback g').map
          (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).counit.app F) := by
  rw [Adjunction.homEquiv_counit]
  exact mateEquiv_counit
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleAbelianSheafPullback_square f g f' g' h_cart).hom F

/-- The degreewise right-derived component of the underived base-change mate
between the two composite functors. -/
def higherDirectImage_baseChangeHom
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    ((abelianPushforwardAlong f ⋙ etaleAbelianSheafPullback g).rightDerived degree).obj
        sheaf ⟶
      ((etaleAbelianSheafPullback g' ⋙ abelianPushforwardAlong f').rightDerived degree).obj
        sheaf :=
  (NatTrans.rightDerived (underivedBaseChange f g f' g' h_cart) degree).app sheaf

/-- The composite-derived base-change morphism is computed by deriving the
underived base-change natural transformation. -/
theorem higherDirectImage_baseChangeHom_eq
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    higherDirectImage_baseChangeHom f g f' g' h_cart sheaf degree =
      (NatTrans.rightDerived (underivedBaseChange f g f' g' h_cart) degree).app sheaf :=
  rfl

/-- The canonical base-change comparison from inverse image of a higher direct
image to the higher direct image of the inverse-image sheaf. -/
def higherDirectImageBaseChange
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    abelianPullbackAlong g (schemeHigherDirectImage f sheaf degree) ⟶
      schemeHigherDirectImage f' (abelianPullbackAlong g' sheaf) degree := by
  letI : PreservesFiniteLimits (etaleAbelianSheafPullback g) :=
    Etale.smallEtalePullbackAbelian_preservesFiniteLimits g
  letI : PreservesFiniteLimits (etaleAbelianSheafPullback g') :=
    Etale.smallEtalePullbackAbelian_preservesFiniteLimits g'
  letI : HasWeakSheafify Y'.smallEtaleTopology AddCommGrpCat.{u} :=
    HasSheafify.isRightAdjoint (J := Y'.smallEtaleTopology) (A := AddCommGrpCat.{u})
  letI : HasWeakSheafify X'.smallEtaleTopology AddCommGrpCat.{u} :=
    HasSheafify.isRightAdjoint (J := X'.smallEtaleTopology) (A := AddCommGrpCat.{u})
  letI : PreservesColimitsOfSize.{u + 1, u + 1} (etaleAbelianSheafPullback g) :=
    (Etale.smallEtaleSheafAdjunction g).leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{u + 1, u + 1} (etaleAbelianSheafPullback g') :=
    (Etale.smallEtaleSheafAdjunction g').leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits (etaleAbelianSheafPullback g) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  letI : PreservesFiniteColimits (etaleAbelianSheafPullback g') :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  letI : (etaleAbelianSheafPullback g).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  letI : (etaleAbelianSheafPullback g').PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact (Functor.RightDerived.postcompObjIso (abelianPushforwardAlong f)
      (etaleAbelianSheafPullback g) degree sheaf).inv ≫
    higherDirectImage_baseChangeHom f g f' g' h_cart sheaf degree ≫
    Functor.RightDerived.precompExactComparisonApp (etaleAbelianSheafPullback g')
      (abelianPushforwardAlong f') degree sheaf

/-- The same canonical comparison after lifting its coefficient universe.

The map itself is transported by the canonical sheaf-valued `ULift` functor;
this declaration is the data-level part of the comparison with the
`AddCommGrpCat.{u + 1}` derived model. -/
noncomputable def higherDirectImageBaseChange_universeLift
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    (Etale.Derived.universeLift Y').obj
        (abelianPullbackAlong g (schemeHigherDirectImage f sheaf degree)) ⟶
      (Etale.Derived.universeLift Y').obj
        (schemeHigherDirectImage f' (abelianPullbackAlong g' sheaf) degree) :=
  (Etale.Derived.universeLift Y').map
    (higherDirectImageBaseChange f g f' g' h_cart sheaf degree)

/-- The lifted base-change map acts by the canonical sheaf composition
functor on the original base-change morphism; no comparison witness is chosen. -/
theorem higherDirectImageBaseChange_universeLift_eq
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    higherDirectImageBaseChange_universeLift f g f' g' h_cart sheaf degree =
      (sheafCompose Y'.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
        (higherDirectImageBaseChange f g f' g' h_cart sheaf degree) :=
  Etale.Derived.universeLift_map_eq Y' _

/-- Lifting coefficients reflects whether the canonical higher-direct-image
base-change map is an isomorphism. -/
theorem higherDirectImageBaseChange_universeLift_isIso_iff
    (f : X ⟶ Y) {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (sheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (degree : ℕ) :
    IsIso (higherDirectImageBaseChange f g f' g' h_cart sheaf degree) ↔
      IsIso (higherDirectImageBaseChange_universeLift f g f' g' h_cart sheaf degree) := by
  constructor
  · intro h
    letI := h
    dsimp [higherDirectImageBaseChange_universeLift]
    infer_instance
  · intro h
    exact (isIso_iff_of_reflects_iso
      (higherDirectImageBaseChange f g f' g' h_cart sheaf degree)
      (Etale.Derived.universeLift Y')).mp h

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

/-- The canonical continuous direct-image comparison for a composite. -/
def etaleAbelianSheafPushforward_comp {A B C : Scheme.{u}}
    (first : B ⟶ A) (second : C ⟶ B) :
    abelianPushforwardAlong second ⋙ abelianPushforwardAlong first ≅
      abelianPushforwardAlong (second ≫ first) :=
  Functor.sheafPushforwardContinuousComp'
    (F := smallEtalePullback first) (G := smallEtalePullback second)
    (FG := smallEtalePullback (second ≫ first))
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) second first).symm
    AddCommGrpCat.{u} A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology

/-- The right-adjoint comparison uses precisely the canonical continuous
direct-image composition comparison. -/
theorem etaleAbelianSheafPullback_comp_conjugate {A B C : Scheme.{u}}
    (first : B ⟶ A) (second : C ⟶ B) :
    conjugateEquiv
      (((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
        A.smallEtaleTopology B.smallEtaleTopology).comp
        ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
          B.smallEtaleTopology C.smallEtaleTopology))
      ((smallEtalePullback (second ≫ first)).sheafAdjunctionContinuous AddCommGrpCat.{u}
        A.smallEtaleTopology C.smallEtaleTopology)
      (etaleAbelianSheafPullback_comp first second).inv =
      (etaleAbelianSheafPushforward_comp first second).hom := by
  exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (second ≫ first)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      A.smallEtaleTopology C.smallEtaleTopology)
    (etaleAbelianSheafPushforward_comp first second)

/-- The continuous direct-image square is the composite of the specified
composition comparisons and the commutativity of the scheme square. -/
def etaleAbelianSheafPushforward_square
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) :
    abelianPushforwardAlong g' ⋙ abelianPushforwardAlong f ≅
      abelianPushforwardAlong f' ⋙ abelianPushforwardAlong g :=
  etaleAbelianSheafPushforward_comp f g' ≪≫
    eqToIso (congrArg (fun h : X' ⟶ Y ↦ abelianPushforwardAlong h) h_cart.w) ≪≫
    (etaleAbelianSheafPushforward_comp g f').symm

set_option backward.isDefEq.respectTransparency false in
/-- Taking the right-adjoint comparison of the specified inverse-image square
recovers the canonical continuous direct-image square. -/
theorem etaleAbelianSheafPullback_square_conjugate
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) :
    conjugateEquiv
      (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).comp
        ((smallEtalePullback g').sheafAdjunctionContinuous AddCommGrpCat.{u}
          X.smallEtaleTopology X'.smallEtaleTopology))
      (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology Y'.smallEtaleTopology).comp
        ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y'.smallEtaleTopology X'.smallEtaleTopology))
      (etaleAbelianSheafPullback_square f g f' g' h_cart).hom =
      (etaleAbelianSheafPushforward_square f g f' g' h_cart).hom := by
  have hcongr : ∀ (p q : X' ⟶ Y) (e : p = q),
      conjugateEquiv
        ((smallEtalePullback q).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X'.smallEtaleTopology)
        ((smallEtalePullback p).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X'.smallEtaleTopology)
        (eqToHom (congrArg (fun h : X' ⟶ Y ↦ etaleAbelianSheafPullback h) e)) =
        eqToHom (congrArg (fun h : X' ⟶ Y ↦ abelianPushforwardAlong h) e.symm) := by
    intro p q e
    subst q
    simp
  have hhom (a : Y' ⟶ Y) (b : X' ⟶ Y') :
      conjugateEquiv
        ((smallEtalePullback (b ≫ a)).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X'.smallEtaleTopology)
        (((smallEtalePullback a).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).comp
          ((smallEtalePullback b).sheafAdjunctionContinuous AddCommGrpCat.{u}
            Y'.smallEtaleTopology X'.smallEtaleTopology))
        (etaleAbelianSheafPullback_comp a b).hom =
        (etaleAbelianSheafPushforward_comp a b).inv := by
    apply (cancel_mono (etaleAbelianSheafPushforward_comp a b).hom).1
    rw [← etaleAbelianSheafPullback_comp_conjugate, conjugateEquiv_comp]
    simp only [Iso.inv_hom_id, conjugateEquiv_id]
    rw [etaleAbelianSheafPullback_comp_conjugate]
    simp
  simp only [etaleAbelianSheafPullback_square, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [← conjugateEquiv_comp _
    ((smallEtalePullback (f' ≫ g)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X'.smallEtaleTopology) _]
  rw [← conjugateEquiv_comp _
    ((smallEtalePullback (g' ≫ f)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X'.smallEtaleTopology) _]
  rw [etaleAbelianSheafPullback_comp_conjugate f g',
    hcongr _ _ h_cart.w.symm, hhom g f']
  simp only [etaleAbelianSheafPushforward_square, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, Category.assoc]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a chart the canonical right-adjoint square is restriction along the
specified comparison of the two iterated pullbacks. -/
theorem etaleAbelianSheafPushforward_square_app
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale) :
    ((etaleAbelianSheafPushforward_square f g f' g' h_cart).hom.app F).hom.app
        (Opposite.op U) =
      F.obj.map ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U).op := by
  have hcongr : ∀ (p q : X' ⟶ Y) (e : p = q),
      ((eqToHom (congrArg (fun h : X' ⟶ Y ↦ abelianPushforwardAlong h) e)).app
        F).hom.app (Opposite.op U) =
      F.obj.map ((eqToHom (congrArg smallEtalePullback e.symm)).app U).op := by
    intro p q e
    subst q
    simp <;> rfl
  change F.obj.map
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g' f).hom.app U).op ≫
    ((eqToHom (congrArg (fun h : X' ⟶ Y ↦ abelianPushforwardAlong h) h_cart.w)).app
      F).hom.app (Opposite.op U) ≫
    F.obj.map
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).inv.app U).op = _
  rw [hcongr _ _ h_cart.w]
  simp only [smallEtalePullbackSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    eqToIso.hom, op_comp, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The unit representative for `g`, followed by the ordinary base-change mate,
is the unit for `g'` followed by the canonical continuous direct-image square. -/
theorem underivedBaseChange_unit_rightSquare
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
          ((abelianPushforwardAlong f).obj F) ≫
      (abelianPushforwardAlong g).map
        ((underivedBaseChange f g f' g' h_cart).app F) =
    (abelianPushforwardAlong f).map
      (((smallEtalePullback g').sheafAdjunctionContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology X'.smallEtaleTopology).unit.app F) ≫
      (etaleAbelianSheafPushforward_square f g f' g' h_cart).hom.app
        ((etaleAbelianSheafPullback g').obj F) := by
  let af := (smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology
  let af' := (smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y'.smallEtaleTopology X'.smallEtaleTopology
  let ag := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology Y'.smallEtaleTopology
  let ag' := (smallEtalePullback g').sheafAdjunctionContinuous AddCommGrpCat.{u}
    X.smallEtaleTopology X'.smallEtaleTopology
  have hi := iterated_mateEquiv_conjugateEquiv af af' ag ag'
    (etaleAbelianSheafPullback_square f g f' g' h_cart).hom
  change (mateEquiv ag' ag (underivedBaseChange f g f' g' h_cart)).natTrans = _ at hi
  rw [etaleAbelianSheafPullback_square_conjugate] at hi
  have h := unit_mateEquiv ag' ag (underivedBaseChange f g f' g' h_cart) F
  change _ ≫ (mateEquiv ag' ag
    (underivedBaseChange f g f' g' h_cart)).natTrans.app _ = _ at h
  rw [hi] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unit formula evaluated as an additive map on a genuine étale chart. -/
theorem underivedBaseChange_unit_hom
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale) :
    (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
          ((abelianPushforwardAlong f).obj F)).hom.app (Opposite.op U) ≫
      ((underivedBaseChange f g f' g' h_cart).app F).hom.app
        (Opposite.op ((smallEtalePullback g).obj U)) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj ((smallEtalePullback g).obj U))
      ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U) := by
  have h := congrArg (fun k ↦ k.hom.app (Opposite.op U))
    (underivedBaseChange_unit_rightSquare f g f' g' h_cart F)
  change
    (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
        ((abelianPushforwardAlong f).obj F)).hom.app (Opposite.op U) ≫
      ((underivedBaseChange f g f' g' h_cart).app F).hom.app
        (Opposite.op ((smallEtalePullback g).obj U)) =
    (((smallEtalePullback g').sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology X'.smallEtaleTopology).unit.app F).hom.app
        (Opposite.op ((smallEtalePullback f).obj U)) ≫
      ((etaleAbelianSheafPushforward_square f g f' g' h_cart).hom.app
        ((etaleAbelianSheafPullback g').obj F)).hom.app (Opposite.op U) at h
  exact h.trans (congrArg (fun k ↦
    (((smallEtalePullback g').sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology X'.smallEtaleTopology).unit.app F).hom.app
        (Opposite.op ((smallEtalePullback f).obj U)) ≫ k)
    (etaleAbelianSheafPushforward_square_app f g f' g' h_cart
      ((etaleAbelianSheafPullback g').obj F) U))

set_option maxHeartbeats 800000 in
/-- The specified ordinary mate evaluated on a unit section at an actual étale
chart is the unit section for `g'`, restricted along the specified chart square. -/
theorem underivedBaseChange_unit_app
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (τ : F.obj.obj (Opposite.op ((smallEtalePullback f).obj U))) :
    ((underivedBaseChange f g f' g' h_cart).app F).hom.app
      (Opposite.op ((smallEtalePullback g).obj U))
      ((((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
          ((abelianPushforwardAlong f).obj F)).hom.app (Opposite.op U) τ) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj ((smallEtalePullback g).obj U))
      ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U) τ :=
  congrArg (fun k ↦ k τ) (underivedBaseChange_unit_hom f g f' g' h_cart F U)

/-- Naturality of the ordinary mate as a map between the actual chart groups. -/
theorem underivedBaseChange_section_naturality
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V W : Y'.Etale} (c : W ⟶ V) :
    ((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F)).obj.map c.op ≫
      ((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op W) =
    ((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op V) ≫
      ((etaleAbelianSheafPullback g').obj F).obj.map ((smallEtalePullback f').map c).op :=
  ((underivedBaseChange f g f' g' h_cart).app F).hom.naturality c.op

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary mate on a unit representative restricted along a genuine chart
arrow `j`. The arrow on the right is explicitly the pullback of `j` followed by
the specified chart-square comparison. -/
theorem underivedBaseChange_unit_section
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale) (W : Y'.Etale)
    (j : W ⟶ (smallEtalePullback g).obj U)
    (τ : F.obj.obj (Opposite.op ((smallEtalePullback f).obj U))) :
    ((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op W)
      (abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j τ) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj W)
      ((smallEtalePullback f').map j ≫
        (smallEtalePullbackSquare f g f' g' h_cart).hom.app U) τ := by
  have hn := congrArg
    (fun k ↦ k ((((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
        ((abelianPushforwardAlong f).obj F)).hom.app (Opposite.op U) τ))
    (underivedBaseChange_section_naturality f g f' g' h_cart F j)
  change _ =
    ((etaleAbelianSheafPullback g').obj F).obj.map ((smallEtalePullback f').map j).op
      (((underivedBaseChange f g f' g' h_cart).app F).hom.app
        (Opposite.op ((smallEtalePullback g).obj U)) _) at hn
  rw [underivedBaseChange_unit_app] at hn
  exact hn.trans (by
    simp only [abelianSheafSectionPullback_apply, op_comp,
      Functor.map_comp, AddCommGrpCat.comp_apply])

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the ordinary mate to a chart on which its input has a unit
representative computes its value by the same explicit chart arrow. -/
theorem underivedBaseChange_section_restrict
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V W : Y'.Etale) (c : W ⟶ V)
    (σ : ((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F)).obj.obj
      (Opposite.op V)) (U : Y.Etale) (j : W ⟶ (smallEtalePullback g).obj U)
    (τ : F.obj.obj (Opposite.op ((smallEtalePullback f).obj U)))
    (hσ : ((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F)).obj.map
      c.op σ = abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j τ) :
    ((etaleAbelianSheafPullback g').obj F).obj.map ((smallEtalePullback f').map c).op
      (((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op V) σ) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj W)
      ((smallEtalePullback f').map j ≫
        (smallEtalePullbackSquare f g f' g' h_cart).hom.app U) τ := by
  calc
    _ = ((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op W)
        (((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F)).obj.map
          c.op σ) :=
      (congrArg (fun k ↦ k σ)
        (underivedBaseChange_section_naturality f g f' g' h_cart F c)).symm
    _ = ((underivedBaseChange f g f' g' h_cart).app F).hom.app (Opposite.op W)
        (abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j τ) :=
      congrArg _ hσ
    _ = _ := underivedBaseChange_unit_section f g f' g' h_cart F U W j τ

end AlgebraicGeometry.Scheme.Hom

end
