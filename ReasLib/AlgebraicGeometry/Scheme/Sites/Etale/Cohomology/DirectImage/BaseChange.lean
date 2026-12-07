module

public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactSquare
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace HigherDirectImage

/-- Horizontal pasting of commutative scheme squares. No square need be cartesian. -/
theorem baseChange_comp_square
    {S₀ X₀ S₁ X₁ S₂ X₂ : Scheme.{u}}
    (v₀ : X₀ ⟶ S₀) (v₁ : X₁ ⟶ S₁) (v₂ : X₂ ⟶ S₂)
    (t₁ : X₁ ⟶ X₀) (b₁ : S₁ ⟶ S₀) (t₂ : X₂ ⟶ X₁) (b₂ : S₂ ⟶ S₁)
    (w₁ : t₁ ≫ v₀ = v₁ ≫ b₁) (w₂ : t₂ ≫ v₁ = v₂ ≫ b₂) :
    (t₂ ≫ t₁) ≫ v₀ = v₂ ≫ (b₂ ≫ b₁) := by
  rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc]

variable [∀ {S X : Scheme.{u}} (morphism : X ⟶ S),
    ((smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]

/-- Inverse image of abelian étale sheaves preserves finite colimits by its adjunction. -/
instance inverseImage_preservesFiniteColimits {S X : Scheme.{u}} (morphism : X ⟶ S) :
    PreservesFiniteColimits ((smallEtalePullback morphism).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology) where
  preservesFiniteColimits := fun _ _ _ =>
    ((smallEtalePullback morphism).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology).leftAdjoint_preservesColimits
        |>.preservesColimitsOfShape

/-- Successive inverse images of abelian étale sheaves identify with inverse image
along the composite scheme morphism. -/
def inverseImageCompIso {S X Y : Scheme.{u}} (first : Y ⟶ X) (second : X ⟶ S) :
    (smallEtalePullback second).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback first).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology Y.smallEtaleTopology ≅
    (smallEtalePullback (first ≫ second)).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology :=
  let siteIso : smallEtalePullback second ⋙ smallEtalePullback first ≅
      smallEtalePullback (first ≫ second) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) first second).symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Y.smallEtaleTopology)
    ((smallEtalePullback (first ≫ second)).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp'
      siteIso
      AddCommGrpCat.{u} S.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology)

/-- The canonical composition comparison with a separately specified composite.
It is induced by the pullback-composition map and the supplied equality. -/
def inverseImageCompIsoOfEq {S X Y : Scheme.{u}} (first : Y ⟶ X) (second : X ⟶ S)
    (composite : Y ⟶ S) (h : first ≫ second = composite) :
    (smallEtalePullback second).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback first).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology Y.smallEtaleTopology ≅
    (smallEtalePullback composite).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology :=
  let siteIso : smallEtalePullback second ⋙ smallEtalePullback first ≅
      smallEtalePullback composite :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) first second).symm ≪≫
      eqToIso (congrArg smallEtalePullback h)
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback second).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback first).sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Y.smallEtaleTopology)
    ((smallEtalePullback composite).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology Y.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso
      AddCommGrpCat.{u} S.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology)

/-- Equality transport of the composite agrees with the canonical comparison. -/
theorem inverseImageCompIsoOfEq_eq {S X Y : Scheme.{u}} (first : Y ⟶ X) (second : X ⟶ S)
    (composite : Y ⟶ S) (h : first ≫ second = composite) :
    inverseImageCompIsoOfEq first second composite h =
      inverseImageCompIso first second ≪≫
        eqToIso (congrArg
          (fun f => (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
            S.smallEtaleTopology Y.smallEtaleTopology) h) := by
  subst composite
  simp [inverseImageCompIsoOfEq, inverseImageCompIso]

/-- A commutative square of schemes induces ordinary higher-direct-image base change,
without a cartesianness assumption. -/
def baseChange {S X S' X' : Scheme.{u}}
    (vertical : X ⟶ S) (vertical' : X' ⟶ S')
    (top : X' ⟶ X) (bottom : S' ⟶ S)
    (comm : top ≫ vertical = vertical' ≫ bottom)
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify S'.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})]
    (degree : ℕ) :
    ((smallEtalePullback vertical).sheafPushforwardContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology X.smallEtaleTopology).rightDerived degree ⋙
      (smallEtalePullback bottom).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology S'.smallEtaleTopology ⟶
    (smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
        X.smallEtaleTopology X'.smallEtaleTopology ⋙
      ((smallEtalePullback vertical').sheafPushforwardContinuous AddCommGrpCat.{u}
        S'.smallEtaleTopology X'.smallEtaleTopology).rightDerived degree :=
  let inverseSquare := (inverseImageCompIso vertical' bottom) ≪≫
    eqToIso (congrArg
      (fun morphism => (smallEtalePullback morphism).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology X'.smallEtaleTopology) comm.symm) ≪≫
    (inverseImageCompIso top vertical).symm
  let square := (mateEquiv
    (G := (smallEtalePullback bottom).sheafPullback AddCommGrpCat.{u}
      S.smallEtaleTopology S'.smallEtaleTopology)
    (H := (smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology X'.smallEtaleTopology)
    ((smallEtalePullback vertical).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback vertical').sheafAdjunctionContinuous AddCommGrpCat.{u}
      S'.smallEtaleTopology X'.smallEtaleTopology)) inverseSquare.hom
  Functor.RightDerived.exactSquare _ _ _ _ square.natTrans degree

section Naturality

variable {S X S' X' : Scheme.{u}}
variable (vertical : X ⟶ S) (vertical' : X' ⟶ S')
variable (top : X' ⟶ X) (bottom : S' ⟶ S)
variable (comm : top ≫ vertical = vertical' ≫ bottom)
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})]
variable (degree : ℕ)

/-- Base change commutes with coefficient morphisms, expressed using the public
higher-direct-image map rather than an unfolded derived functor. -/
theorem baseChange_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    ((smallEtalePullback bottom).sheafPullback AddCommGrpCat.{u}
        S.smallEtaleTopology S'.smallEtaleTopology).map
        (schemeHigherDirectImageMap vertical φ degree) ≫
      (baseChange vertical vertical' top bottom comm degree).app G =
    (baseChange vertical vertical' top bottom comm degree).app F ≫
      schemeHigherDirectImageMap vertical'
        (((smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
          X.smallEtaleTopology X'.smallEtaleTopology).map φ) degree := by
  exact (baseChange vertical vertical' top bottom comm degree).naturality φ

/-- Postcomposing base change with two coefficient maps agrees with applying
higher direct image to their composite. This applies in particular to a
transition followed by a colimit injection. -/
theorem baseChange_postcomp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {G H : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : ((smallEtalePullback top).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology X'.smallEtaleTopology).obj F ⟶ G) (ψ : G ⟶ H) :
    (baseChange vertical vertical' top bottom comm degree).app F ≫
        schemeHigherDirectImageMap vertical' (φ ≫ ψ) degree =
      ((baseChange vertical vertical' top bottom comm degree).app F ≫
        schemeHigherDirectImageMap vertical' φ degree) ≫
          schemeHigherDirectImageMap vertical' ψ degree := by
  change _ ≫ (((smallEtalePullback vertical').sheafPushforwardContinuous
    AddCommGrpCat.{u} S'.smallEtaleTopology X'.smallEtaleTopology).rightDerived degree).map
      (φ ≫ ψ) = _
  rw [Functor.map_comp, Category.assoc]
  rfl

end Naturality

section Composition

variable {S₀ X₀ S₁ X₁ S₂ X₂ : Scheme.{u}}
variable (v₀ : X₀ ⟶ S₀) (v₁ : X₁ ⟶ S₁) (v₂ : X₂ ⟶ S₂)
variable (t₁ : X₁ ⟶ X₀) (b₁ : S₁ ⟶ S₀) (t₂ : X₂ ⟶ X₁) (b₂ : S₂ ⟶ S₁)
variable (w₁ : t₁ ≫ v₀ = v₁ ≫ b₁) (w₂ : t₂ ≫ v₁ = v₂ ≫ b₂)
variable [HasSheafify S₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X₀.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X₁.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X₂.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasInjectiveResolutions (Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X₁.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X₂.smallEtaleTopology AddCommGrpCat.{u})]

-- Auxiliary comparisons use the actual inverse-image composition isomorphisms.

section
variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasInjectiveResolutions A] [HasInjectiveResolutions C]
  (F : A ⥤ B) (G : C ⥤ D) (L : A ⥤ C) (T T' : B ⥤ D)
  [F.Additive] [G.Additive] [L.Additive] [T.Additive] [T'.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  (τ : T ⟶ T') (α : F ⋙ T' ⟶ L ⋙ G) (n : ℕ) (X : A)
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem exactSquareApp_whiskerLeft :
    Functor.RightDerived.exactSquareApp F G L T
        (Functor.whiskerLeft F τ ≫ α) n X =
      τ.app ((F.rightDerived n).obj X) ≫
        Functor.RightDerived.exactSquareApp F G L T' α n X := by
  rw [Functor.RightDerived.exactSquareApp_eq_leftHomologyMap,
    Functor.RightDerived.exactSquareApp_eq_leftHomologyMap]
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  let I := injectiveResolution X
  let J := injectiveResolution (L.obj X)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let U := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let c := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)
  let S := HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n
  let c' := (NatTrans.mapHomologicalComplex (Functor.whiskerLeft F τ ≫ α)
      (ComplexShape.up ℕ)).app I.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)
  change ShortComplex.leftHomologyMap' (S.map c')
      ((K.sc n).homologyData.left.map T) (U.sc n).homologyData.left =
    τ.app (K.sc n).homologyData.left.H ≫
      ShortComplex.leftHomologyMap' (S.map c)
        ((K.sc n).homologyData.left.map T') (U.sc n).homologyData.left
  have ht := (ShortComplex.LeftHomologyMapData.natTransApp
    (K.sc n).homologyData.left τ).leftHomologyMap'_eq
  change ShortComplex.leftHomologyMap' ((K.sc n).mapNatTrans τ)
      ((K.sc n).homologyData.left.map T) ((K.sc n).homologyData.left.map T') =
    τ.app (K.sc n).homologyData.left.H at ht
  rw [← ht, ← ShortComplex.leftHomologyMap'_comp]
  congr 1
  ext <;> simp [K, S, c, c', NatTrans.mapHomologicalComplex]
end

section
variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
  {G G' : A ⥤ C} {H H' : B ⥤ D}
  (s : G ⟶ G') (t : H ⟶ H')
  (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (β : G' ⋙ L₂ ⟶ L₁ ⋙ H')
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem mateEquiv_whisker
    (h : α ≫ Functor.whiskerLeft L₁ t = Functor.whiskerRight s L₂ ≫ β) :
    (mateEquiv a₁ a₂ α).natTrans ≫ Functor.whiskerRight t R₂ =
      Functor.whiskerLeft R₁ s ≫ (mateEquiv a₁ a₂ β).natTrans := by
  apply NatTrans.ext
  funext X
  have hh := NatTrans.congr_app h (R₁.obj X)
  change α.app (R₁.obj X) ≫ t.app (L₁.obj (R₁.obj X)) =
    L₂.map (s.app (R₁.obj X)) ≫ β.app (R₁.obj X) at hh
  apply (a₂.homEquiv _ _).symm.injective
  rw [a₂.homEquiv_counit, a₂.homEquiv_counit]
  change L₂.map ((mateEquiv a₁ a₂ α).app X ≫ R₂.map (t.app X)) ≫
      a₂.counit.app (H'.obj X) =
    L₂.map (s.app (R₁.obj X) ≫ (mateEquiv a₁ a₂ β).app X) ≫
      a₂.counit.app (H'.obj X)
  have hα := mateEquiv_counit a₁ a₂ α X
  have hβ := mateEquiv_counit a₁ a₂ β X
  calc
    _ = (α.app (R₁.obj X) ≫ H.map (a₁.counit.app X)) ≫ t.app X := by
      erw [L₂.map_comp, Category.assoc, a₂.counit_naturality,
        ← Category.assoc, hα]
    _ = (L₂.map (s.app (R₁.obj X)) ≫ β.app (R₁.obj X)) ≫
        H'.map (a₁.counit.app X) := by
      erw [Category.assoc, t.naturality, ← Category.assoc, hh]
    _ = _ := by
      simp only [L₂.map_comp, Category.assoc]
      erw [hβ]
end

private abbrev baseChangePullback {S X : Scheme.{u}} (f : X ⟶ S) :=
  (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
    S.smallEtaleTopology X.smallEtaleTopology
private abbrev baseChangeComp {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X)
    (fg : Y ⟶ S) (hfg : g ≫ f = fg) :=
  PullbackCoherence.sheafComp AddCommGrpCat.{u} f g fg hfg
private def inverseImageSquareIso {S X S' X' : Scheme.{u}} (v : X ⟶ S) (v' : X' ⟶ S')
    (t : X' ⟶ X) (b : S' ⟶ S) (w : t ≫ v = v' ≫ b) :
    baseChangePullback b ⋙ baseChangePullback v' ≅ baseChangePullback v ⋙ baseChangePullback t :=
  baseChangeComp b v' (v' ≫ b) rfl ≪≫ (baseChangeComp v t (v' ≫ b) w).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem baseChangeComp_eq {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X)
    (fg : Y ⟶ S) (hfg : g ≫ f = fg) :
    baseChangeComp f g fg hfg = inverseImageCompIso g f ≪≫
      eqToIso (congrArg (fun h => baseChangePullback h) hfg) := by
  change inverseImageCompIsoOfEq g f fg hfg = _
  exact inverseImageCompIsoOfEq_eq g f fg hfg

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem inverseImageSquareIso_eq {S X S' X' : Scheme.{u}} (v : X ⟶ S) (v' : X' ⟶ S')
    (t : X' ⟶ X) (b : S' ⟶ S) (w : t ≫ v = v' ≫ b) :
    inverseImageSquareIso v v' t b w = inverseImageCompIso v' b ≪≫
      eqToIso (congrArg (fun h => baseChangePullback h) w.symm) ≪≫ (inverseImageCompIso t v).symm := by
  simp [inverseImageSquareIso, baseChangeComp_eq]
  rfl
private abbrev baseChangePushforward {S X : Scheme.{u}} (f : X ⟶ S) :=
  (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology X.smallEtaleTopology
private abbrev baseChangeAdjunction {S X : Scheme.{u}} (f : X ⟶ S) :=
  PullbackCoherence.sheafAdjunction AddCommGrpCat.{u} f
private def ordinaryBaseChangeSquare {S X S' X' : Scheme.{u}} (v : X ⟶ S) (v' : X' ⟶ S')
    (t : X' ⟶ X) (b : S' ⟶ S) (w : t ≫ v = v' ≫ b) :
    baseChangePushforward v ⋙ baseChangePullback b ⟶ baseChangePullback t ⋙ baseChangePushforward v' :=
  (mateEquiv (baseChangeAdjunction v) (baseChangeAdjunction v') (inverseImageSquareIso v v' t b w).hom).natTrans
private theorem isoPasting_cancel {E : Type*} [Category E]
    {V₀ V₁ V₂ V₃ V₄ V₅ V₆ V₇ : E}
    (a : V₀ ⟶ V₁) (b : V₂ ≅ V₁) (c : V₂ ⟶ V₃)
    (d : V₄ ≅ V₃) (e : V₄ ≅ V₅) (f : V₀ ⟶ V₆) (g : V₆ ⟶ V₇)
    (h : V₅ ≅ V₇) (i : V₁ ⟶ V₇) (j : V₃ ⟶ V₇)
    (hA : a ≫ i = f ≫ g) (hB : b.hom ≫ i = c ≫ j)
    (hC : e.hom ≫ h.hom = d.hom ≫ j) :
    a ≫ b.inv ≫ c ≫ d.inv ≫ e.hom = f ≫ g ≫ h.inv := by
  apply (cancel_mono h.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hC]
  simp only [Iso.inv_hom_id_assoc]
  rw [← hB]
  simp only [Iso.inv_hom_id_assoc]
  exact hA

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem inverseImageSquareIso_horizontal_comp :
    (TwoSquare.hComp (inverseImageSquareIso v₀ v₁ t₁ b₁ w₁).hom (inverseImageSquareIso v₁ v₂ t₂ b₂ w₂).hom).natTrans ≫
        Functor.whiskerLeft (baseChangePullback v₀) (inverseImageCompIso t₂ t₁).hom =
      Functor.whiskerRight (inverseImageCompIso b₂ b₁).hom (baseChangePullback v₂) ≫
        (inverseImageSquareIso v₀ v₂ (t₂ ≫ t₁) (b₂ ≫ b₁)
          (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂)).hom := by
  have w : t₂ ≫ (v₁ ≫ b₁) = v₂ ≫ (b₂ ≫ b₁) := by
    rw [← Category.assoc, w₂, Category.assoc]
  have hA := PullbackCoherence.sheafComp_assoc AddCommGrpCat.{u}
    b₁ b₂ v₂ (b₂ ≫ b₁) (v₂ ≫ b₂) (v₂ ≫ (b₂ ≫ b₁))
    rfl rfl (Category.assoc _ _ _) rfl
  have hB := PullbackCoherence.sheafComp_assoc AddCommGrpCat.{u}
    b₁ v₁ t₂ (v₁ ≫ b₁) (v₂ ≫ b₂) (v₂ ≫ (b₂ ≫ b₁))
    rfl w₂ (Category.assoc _ _ _) w
  have hC := PullbackCoherence.sheafComp_assoc AddCommGrpCat.{u}
    v₀ t₁ t₂ (v₁ ≫ b₁) (t₂ ≫ t₁) (v₂ ≫ (b₂ ≫ b₁))
    w₁ rfl (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂) w
  apply NatTrans.ext
  funext M
  have hc {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ X) :
      baseChangeComp f g (g ≫ f) rfl = inverseImageCompIso g f := by
    simpa only [eqToIso_refl, Iso.trans_refl] using baseChangeComp_eq f g (g ≫ f) rfl
  rw [← hc b₁ b₂, ← hc t₁ t₂]
  have hA' := NatTrans.congr_app (congrArg Iso.hom hA) M
  have hB' := NatTrans.congr_app (congrArg Iso.hom hB) M
  have hC' := NatTrans.congr_app (congrArg Iso.hom hC) M
  dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Functor.comp_obj] at hA' hB' hC'
  simp only [Iso.symm_hom, Functor.associator_inv_app, Category.id_comp] at hA' hB' hC'
  replace hA' := hA'.trans (Category.id_comp _)
  replace hB' := hB'.trans (Category.id_comp _)
  replace hC' := hC'.trans (Category.id_comp _)
  let a := (baseChangeComp b₂ v₂ (v₂ ≫ b₂) rfl).hom.app ((baseChangePullback b₁).obj M)
  let b := (baseChangeComp v₁ t₂ (v₂ ≫ b₂) w₂).app ((baseChangePullback b₁).obj M)
  let c := (baseChangePullback t₂).map ((baseChangeComp b₁ v₁ (v₁ ≫ b₁) rfl).hom.app M)
  let d := (baseChangePullback t₂).mapIso ((baseChangeComp v₀ t₁ (v₁ ≫ b₁) w₁).app M)
  let e := (baseChangeComp t₁ t₂ (t₂ ≫ t₁) rfl).app ((baseChangePullback v₀).obj M)
  let f := (baseChangePullback v₂).map ((baseChangeComp b₁ b₂ (b₂ ≫ b₁) rfl).hom.app M)
  let g := (baseChangeComp (b₂ ≫ b₁) v₂ (v₂ ≫ (b₂ ≫ b₁)) rfl).hom.app M
  let h := (baseChangeComp v₀ (t₂ ≫ t₁) (v₂ ≫ (b₂ ≫ b₁))
    (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂)).app M
  let i := (baseChangeComp b₁ (v₂ ≫ b₂) (v₂ ≫ (b₂ ≫ b₁)) (Category.assoc _ _ _)).hom.app M
  let j := (baseChangeComp (v₁ ≫ b₁) t₂ (v₂ ≫ (b₂ ≫ b₁)) w).hom.app M
  have H := isoPasting_cancel a b c d e f g h i j hA' hB' hC'
  change (TwoSquare.hComp (inverseImageSquareIso v₀ v₁ t₁ b₁ w₁).hom
      (inverseImageSquareIso v₁ v₂ t₂ b₂ w₂).hom).app M ≫ e.hom = f ≫ g ≫ h.inv
  rw [TwoSquare.hComp_app]
  change (((a ≫ b.inv) ≫ (baseChangePullback t₂).map
      ((baseChangeComp b₁ v₁ (v₁ ≫ b₁) rfl).hom.app M ≫
        (baseChangeComp v₀ t₁ (v₁ ≫ b₁) w₁).inv.app M)) ≫ e.hom) = f ≫ g ≫ h.inv
  erw [(baseChangePullback t₂).map_comp
    ((baseChangeComp b₁ v₁ (v₁ ≫ b₁) rfl).hom.app M)
    ((baseChangeComp v₀ t₁ (v₁ ≫ b₁) w₁).inv.app M)]
  change ((a ≫ b.inv) ≫ (c ≫ d.inv)) ≫ e.hom = f ≫ g ≫ h.inv
  simpa only [Category.assoc] using H

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBaseChangeSquare_horizontal_comp :
    Functor.RightDerived.horizontalNatTrans (baseChangePushforward v₀) (baseChangePushforward v₁) (baseChangePullback t₁) (baseChangePullback b₁)
        (baseChangePushforward v₂) (baseChangePullback t₂) (baseChangePullback b₂) (α := ordinaryBaseChangeSquare v₀ v₁ t₁ b₁ w₁) (β := ordinaryBaseChangeSquare v₁ v₂ t₂ b₂ w₂) ≫
      Functor.whiskerRight (inverseImageCompIso t₂ t₁).hom (baseChangePushforward v₂) =
    Functor.whiskerLeft (baseChangePushforward v₀) (inverseImageCompIso b₂ b₁).hom ≫
      ordinaryBaseChangeSquare v₀ v₂ (t₂ ≫ t₁) (b₂ ≫ b₁)
        (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂) := by
  have h := mateEquiv_whisker (baseChangeAdjunction v₀) (baseChangeAdjunction v₂)
    (inverseImageCompIso b₂ b₁).hom (inverseImageCompIso t₂ t₁).hom
    (TwoSquare.hComp (inverseImageSquareIso v₀ v₁ t₁ b₁ w₁).hom (inverseImageSquareIso v₁ v₂ t₂ b₂ w₂).hom).natTrans
    (inverseImageSquareIso v₀ v₂ (t₂ ≫ t₁) (b₂ ≫ b₁)
      (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂)).hom
    (inverseImageSquareIso_horizontal_comp v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂)
  rw [mateEquiv_vcomp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
private theorem baseChange_eq_exactSquare (n : ℕ) :
    baseChange v₀ v₁ t₁ b₁ w₁ n =
      Functor.RightDerived.exactSquare (baseChangePushforward v₀) (baseChangePushforward v₁) (baseChangePullback t₁) (baseChangePullback b₁)
        (ordinaryBaseChangeSquare v₀ v₁ t₁ b₁ w₁) n := by
  simp only [baseChange, ordinaryBaseChangeSquare, inverseImageSquareIso_eq]
  rfl

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 1500000 in
/-- Successive ordinary higher-direct-image base changes give the base change
of the outer rectangle, with the canonical inverse-image composition maps on
both sides (Stacks, Cohomology on Sites, horizontal composition of base change). -/
theorem baseChange_comp (degree : ℕ)
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) :
    ((smallEtalePullback b₂).sheafPullback AddCommGrpCat.{u}
        S₁.smallEtaleTopology S₂.smallEtaleTopology).map
        ((baseChange v₀ v₁ t₁ b₁ w₁ degree).app F) ≫
      (baseChange v₁ v₂ t₂ b₂ w₂ degree).app
        (((smallEtalePullback t₁).sheafPullback AddCommGrpCat.{u}
          X₀.smallEtaleTopology X₁.smallEtaleTopology).obj F) ≫
      schemeHigherDirectImageMap v₂ ((inverseImageCompIso t₂ t₁).hom.app F) degree =
    (inverseImageCompIso b₂ b₁).hom.app (schemeHigherDirectImage v₀ F degree) ≫
      (baseChange v₀ v₂ (t₂ ≫ t₁) (b₂ ≫ b₁)
        (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂) degree).app F := by
  change (baseChangePullback b₂).map
      ((baseChange v₀ v₁ t₁ b₁ w₁ degree).app F) ≫
    (baseChange v₁ v₂ t₂ b₂ w₂ degree).app ((baseChangePullback t₁).obj F) ≫
      ((baseChangePushforward v₂).rightDerived degree).map
        ((inverseImageCompIso t₂ t₁).hom.app F) =
    (inverseImageCompIso b₂ b₁).hom.app
        (((baseChangePushforward v₀).rightDerived degree).obj F) ≫
      (baseChange v₀ v₂ (t₂ ≫ t₁) (b₂ ≫ b₁)
        (baseChange_comp_square v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂) degree).app F
  simp only [baseChange_eq_exactSquare, Functor.RightDerived.exactSquare]
  rw [← Category.assoc, ← Functor.RightDerived.exactSquareApp_horizontal_comp,
    Functor.RightDerived.exactSquareApp_transport_iso,
    ordinaryBaseChangeSquare_horizontal_comp]
  exact exactSquareApp_whiskerLeft _ _ _ _ _ _ _ _ _

/-- The pasting formula also applies when the outer horizontal arrows are
specified separately, as for system transitions and cone projections. The
equalities transport only along the specified scheme morphisms. -/
theorem baseChange_comp_of_eq
    (t : X₂ ⟶ X₀) (b : S₂ ⟶ S₀)
    (ht : t₂ ≫ t₁ = t) (hb : b₂ ≫ b₁ = b)
    (w : t ≫ v₀ = v₂ ≫ b) (degree : ℕ)
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) :
    ((smallEtalePullback b₂).sheafPullback AddCommGrpCat.{u}
        S₁.smallEtaleTopology S₂.smallEtaleTopology).map
        ((baseChange v₀ v₁ t₁ b₁ w₁ degree).app F) ≫
      (baseChange v₁ v₂ t₂ b₂ w₂ degree).app
        (((smallEtalePullback t₁).sheafPullback AddCommGrpCat.{u}
          X₀.smallEtaleTopology X₁.smallEtaleTopology).obj F) ≫
      schemeHigherDirectImageMap v₂
        (((inverseImageCompIso t₂ t₁) ≪≫ eqToIso (congrArg
          (fun f => (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
            X₀.smallEtaleTopology X₂.smallEtaleTopology) ht)).hom.app F) degree =
    ((inverseImageCompIso b₂ b₁) ≪≫ eqToIso (congrArg
      (fun f => (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
        S₀.smallEtaleTopology S₂.smallEtaleTopology) hb)).hom.app
        (schemeHigherDirectImage v₀ F degree) ≫
      (baseChange v₀ v₂ t b w degree).app F := by
  subst t
  subst b
  simpa using baseChange_comp v₀ v₁ v₂ t₁ b₁ t₂ b₂ w₁ w₂ degree F

end Composition

section Cone

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})

/-- The transition composition isomorphism is the owner composition isomorphism
transported along functoriality of the given inverse system. -/
theorem transitionPullbackCompIso_eq {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    transitionPullbackCompIso D hij hjk =
      inverseImageCompIso (OrderDualInverseSystem.transitionMap D hjk)
        (OrderDualInverseSystem.transitionMap D hij) ≪≫
      eqToIso (congrArg
        (fun f => (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
          (D.obj (OrderDual.toDual i)).smallEtaleTopology
          (D.obj (OrderDual.toDual k)).smallEtaleTopology)
        (OrderDualInverseSystem.transitionMap_comp D hij hjk).symm) := by
  change inverseImageCompIsoOfEq
    (OrderDualInverseSystem.transitionMap D hjk)
    (OrderDualInverseSystem.transitionMap D hij)
    (OrderDualInverseSystem.transitionMap D (le_trans hij hjk))
    (OrderDualInverseSystem.transitionMap_comp D hij hjk).symm = _
  exact inverseImageCompIsoOfEq_eq _ _ _ _

variable (c : Cone D)

/-- The cone composition isomorphism is the owner composition isomorphism
transported along the actual cone equation. -/
theorem conePullbackCompIso_eq {i j : I} (hij : i ≤ j) :
    conePullbackCompIso D c hij =
      inverseImageCompIso (c.π.app (OrderDual.toDual j))
        (OrderDualInverseSystem.transitionMap D hij) ≪≫
      eqToIso (congrArg
        (fun f => (smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
          (D.obj (OrderDual.toDual i)).smallEtaleTopology c.pt.smallEtaleTopology)
        (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij)))) := by
  change inverseImageCompIsoOfEq (c.π.app (OrderDual.toDual j))
    (OrderDualInverseSystem.transitionMap D hij) (c.π.app (OrderDual.toDual i))
    (c.w (homOfLE (OrderDual.toDual_le_toDual.mpr hij))) = _
  exact inverseImageCompIsoOfEq_eq _ _ _ _

/-- The two canonical ways to identify a triple pullback along a pair of
transitions and a cone projection agree. This includes reflexive transitions. -/
theorem conePullbackCompIso_assoc {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (F : Sheaf (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}) :
    (conePullbackCompIso D c (le_trans hij hjk)).inv.app F ≫
        (conePullback D c k).map ((transitionPullbackCompIso D hij hjk).inv.app F) =
      (conePullbackCompIso D c hij).inv.app F ≫
        (conePullbackCompIso D c hjk).inv.app ((transitionPullback D hij).obj F) := by
  exact AlgebraicGeometry.Scheme.Etale.conePullbackCompIso_assoc D c hij hjk F

variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S)
    (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]

/-- The canonical colimit legs respect the original sheaf-system transitions. -/
theorem colimitInverseImage_ι_naturality (F : AbelianSheafSystem D)
    [HasColimit (inverseImageDiagram D c F)] {i j : I} (hij : i ≤ j) :
    (conePullbackCompIso D c hij).inv.app (F.obj i) ≫
        (conePullback D c j).map (F.transition hij) ≫ colimitInverseImage_ι D c F j =
      colimitInverseImage_ι D c F i := by
  unfold colimitInverseImage_ι colimitInverseImage
  simpa only [inverseImageDiagram, PreorderWithAdjoinedIdentities.lift,
    PreorderWithAdjoinedIdentities.liftMap, PreorderWithAdjoinedIdentities.transition,
    Category.assoc] using
    (colimit.w (inverseImageDiagram D c F)
      (PreorderWithAdjoinedIdentities.transition hij))

end Cone

end HigherDirectImage

end AlgebraicGeometry.Scheme.Etale
