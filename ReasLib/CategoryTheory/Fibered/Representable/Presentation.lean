module

import Mathlib.CategoryTheory.HomCongr
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.FullyFaithful

/-!
# Presentations by slice fibrations

Morphisms between fibred groupoids presented by slice fibrations, modulo `2`-isomorphism,
correspond to morphisms between their representing objects. The induced-morphism relation
records compatibility with the chosen presentations.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory
open Functor.IsHomLift

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

namespace Presentation

/-- Transport a morphism between representing objects back through chosen presentations. -/
@[stacks 04SF "transport a morphism through represented presentations"]
def map {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y) : P ⟶ Q :=
  (eP.hom ≫ FiberedCategoryOver.Groupoids.overMap f) ≫ eQ.inv

/-- Transport a morphism through chosen slice presentations and recover its base morphism. -/
@[stacks 04SF "recover a morphism through represented presentations"]
def recover {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (F : P ⟶ Q) : X ⟶ Y :=
  slice.eval ((eP.inv ≫ F) ≫ eQ.hom)

namespace recover

/-- `2`-isomorphic morphisms through the same presentations recover the same base morphism. -/
theorem eq_of_isomorphic
    {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y)
    {F G : P ⟶ Q} (h : IsIsomorphic F G) :
    recover eP eQ F = recover eP eQ G := by
  apply slice.eval.eq_of_isomorphic
  obtain ⟨i⟩ := h
  exact ⟨Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso eP.inv i) eQ.hom⟩

/-- Recovery through chosen presentations is surjective. -/
@[stacks 04SF "(1)"]
theorem surjective {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) :
    Function.Surjective (recover eP eQ) := by
  intro f
  let e := (Iso.homCongr
    (Bicategory.HomotopyCategory.isoOfEquivalence eP)
    (Bicategory.HomotopyCategory.isoOfEquivalence eQ)).trans (slice.evalEquiv X Y)
  obtain ⟨F, hF⟩ := Quotient.exists_rep (e.symm f)
  refine ⟨F, ?_⟩
  change e (Bicategory.HomotopyCategory.mkHom F) = f
  exact (congrArg e hF).trans (e.apply_symm_apply f)

/-- Two morphisms recover the same base morphism exactly when they are `2`-isomorphic. -/
@[stacks 04SF "(1)"]
theorem eq_iff_isomorphic {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (F G : P ⟶ Q) :
    recover eP eQ F = recover eP eQ G ↔ IsIsomorphic F G := by
  let e := (Iso.homCongr
    (Bicategory.HomotopyCategory.isoOfEquivalence eP)
    (Bicategory.HomotopyCategory.isoOfEquivalence eQ)).trans (slice.evalEquiv X Y)
  change e (Bicategory.HomotopyCategory.mkHom F) =
    e (Bicategory.HomotopyCategory.mkHom G) ↔ _
  rw [e.injective.eq_iff, Bicategory.HomotopyCategory.mkHom.eq_iff_isomorphic]

/-- Recovering the explicit presentation map returns the original base morphism. -/
@[simp]
theorem map
    {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y) :
    recover eP eQ (Presentation.map eP eQ f) = f := by
  let g := FiberedCategoryOver.Groupoids.overMap f
  have h : IsIsomorphic ((eP.inv ≫ ((eP.hom ≫ g) ≫ eQ.inv)) ≫ eQ.hom) g := by
    exact ⟨Bicategory.whiskerRightIso
      ((α_ eP.inv (eP.hom ≫ g) eQ.inv).symm ≪≫
        Bicategory.whiskerRightIso
          ((α_ eP.inv eP.hom g).symm ≪≫
            Bicategory.whiskerRightIso eP.counit g ≪≫ λ_ g) eQ.inv) eQ.hom ≪≫
      α_ g eQ.inv eQ.hom ≪≫
      Bicategory.whiskerLeftIso g eQ.counit ≪≫ ρ_ g⟩
  exact (slice.eval.eq_of_isomorphic h).trans (slice.eval.overMap f)

end recover

/-- Homotopy classes of morphisms through chosen presentations are canonically equivalent to
morphisms between their representing objects. -/
@[stacks 04SF "Hom equivalence for represented fibred groupoids"]
noncomputable def homEquiv
    {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) :
    (Bicategory.HomotopyCategory.mk P ⟶
      Bicategory.HomotopyCategory.mk Q) ≃ (X ⟶ Y) :=
  (Iso.homCongr
    (Bicategory.HomotopyCategory.isoOfEquivalence eP)
    (Bicategory.HomotopyCategory.isoOfEquivalence eQ)).trans
      (slice.evalEquiv X Y)

namespace homEquiv

/-- The represented Hom equivalence evaluates a transported representative. -/
@[simp]
theorem apply.mkHom
    {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (F : P ⟶ Q) :
    homEquiv eP eQ (Bicategory.HomotopyCategory.mkHom F) = recover eP eQ F := rfl

/-- The inverse Hom equivalence is the explicit presentation map. -/
@[simp]
theorem symm.apply
    {P Q : FiberedCategoryOver.Groupoids C} {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y) :
    (homEquiv eP eQ).symm f =
      Bicategory.HomotopyCategory.mkHom (Presentation.map eP eQ f) := rfl

end homEquiv

end Presentation

variable {P Q : FiberedCategoryOver.Groupoids C}

/-- A morphism `F : P ⟶ Q` induces `f : X ⟶ Y` relative to presentation maps `j` and
`j'` when `F ≫ j'` is `2`-isomorphic to `j ≫ overMap f`. -/
@[stacks 04SF "morphism induced through represented presentations"]
def InducesHom {X Y : C}
    (F : P ⟶ Q) (j : P ⟶ slice X) (j' : Q ⟶ slice Y) (f : X ⟶ Y) : Prop :=
  Nonempty ((F ≫ j') ≅ (j ≫ FiberedCategoryOver.Groupoids.overMap f))

/-- The explicit presentation map induces the base morphism from which it was constructed. -/
theorem Presentation.map.induces {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y) :
    InducesHom (Presentation.map eP eQ f) eP.hom eQ.hom f := by
  exact ⟨α_ (eP.hom ≫ overMap f) eQ.inv eQ.hom ≪≫
    Bicategory.whiskerLeftIso (eP.hom ≫ overMap f) eQ.counit ≪≫
    ρ_ (eP.hom ≫ overMap f)⟩

namespace InducesHom

/-- The base morphism recovered from a morphism is induced by that morphism. -/
theorem recover {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (F : P ⟶ Q) :
    InducesHom F eP.hom eQ.hom (Presentation.recover eP eQ F) := by
  obtain ⟨i⟩ := (slice.eval.eq_iff_isomorphic
    ((eP.inv ≫ F) ≫ eQ.hom)
    (overMap (Presentation.recover eP eQ F))).mp
      (slice.eval.overMap (Presentation.recover eP eQ F)).symm
  exact ⟨(λ_ (F ≫ eQ.hom)).symm ≪≫
    Bicategory.whiskerRightIso eP.unit (F ≫ eQ.hom) ≪≫
    α_ eP.hom eP.inv (F ≫ eQ.hom) ≪≫
    Bicategory.whiskerLeftIso eP.hom (α_ eP.inv F eQ.hom).symm ≪≫
    Bicategory.whiskerLeftIso eP.hom i⟩

/-- A morphism induces `f` exactly when its recovered base morphism is `f`. -/
theorem iff_recover_eq {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (F : P ⟶ Q) (f : X ⟶ Y) :
    InducesHom F eP.hom eQ.hom f ↔ Presentation.recover eP eQ F = f := by
  constructor
  · rintro ⟨i⟩
    have h : IsIsomorphic ((eP.inv ≫ F) ≫ eQ.hom) (overMap f) := by
      exact ⟨α_ eP.inv F eQ.hom ≪≫ Bicategory.whiskerLeftIso eP.inv i ≪≫
        (α_ eP.inv eP.hom (overMap f)).symm ≪≫
        Bicategory.whiskerRightIso eP.counit (overMap f) ≪≫ λ_ (overMap f)⟩
    exact (slice.eval.eq_of_isomorphic h).trans (slice.eval.overMap f)
  · intro h
    rw [← h]
    exact recover eP eQ F

/-- Every morphism between representing objects is induced by a morphism between the
presentations. -/
@[stacks 04SF "(2)"]
theorem exists_morphism {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y) :
    ∃ F : P ⟶ Q, InducesHom F eP.hom eQ.hom f := by
  exact ⟨Presentation.map eP eQ f, Presentation.map.induces eP eQ f⟩

/-- Two morphisms inducing the same base morphism are `2`-isomorphic. -/
@[stacks 04SF "(2)"]
theorem nonempty_iso {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y)
    {F G : P ⟶ Q} (hF : InducesHom F eP.hom eQ.hom f)
    (hG : InducesHom G eP.hom eQ.hom f) :
    Nonempty (F ≅ G) := by
  apply (Presentation.recover.eq_iff_isomorphic eP eQ F G).mp
  exact ((iff_recover_eq eP eQ F f).mp hF).trans
    ((iff_recover_eq eP eQ G f).mp hG).symm

/-- The `2`-isomorphism between two morphisms inducing the same base morphism is unique. -/
@[stacks 04SF "(2)"]
theorem subsingleton_iso {X Y : C}
    (eP : P ≌ slice X) (eQ : Q ≌ slice Y) (f : X ⟶ Y)
    {F G : P ⟶ Q} (hF : InducesHom F eP.hom eQ.hom f)
    (hG : InducesHom G eP.hom eQ.hom f) :
    Subsingleton (F ≅ G) := by
  clear hF hG
  constructor
  intro a b
  apply Iso.ext
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  let J := toFunctor eQ.hom
  let K := toFunctor eQ.inv
  let t : 𝟭 Q.total ≅ J ⋙ K :=
    (BasedNatTrans.forgetful Q.toBasedCategory Q.toBasedCategory).mapIso
      (toBasedFunctorIso eQ.unit)
  letI : J.Faithful := Functor.Faithful.of_comp_iso t.symm
  apply J.map_injective
  apply Over.OverMorphism.ext
  let aa := toBasedNatTrans (a.hom ▷ eQ.hom)
  let bb := toBasedNatTrans (b.hom ▷ eQ.hom)
  have haa : (slice Y).p.IsHomLift
      (𝟙 (P.p.obj x)) (aa.toNatTrans.app x) := aa.isHomLift' x
  have hbb : (slice Y).p.IsHomLift
      (𝟙 (P.p.obj x)) (bb.toNatTrans.app x) := bb.isHomLift' x
  letI := haa
  letI := hbb
  have h : (slice Y).p.map (aa.toNatTrans.app x) =
      (slice Y).p.map (bb.toNatTrans.app x) :=
    (IsHomLift.fac' (slice Y).p (𝟙 (P.p.obj x)) (aa.toNatTrans.app x)).trans
      (IsHomLift.fac' (slice Y).p (𝟙 (P.p.obj x)) (bb.toNatTrans.app x)).symm
  change ((toFunctor eQ.hom).map (a.hom.hom.toNatTrans.app x)).left =
    ((toFunctor eQ.hom).map (b.hom.hom.toNatTrans.app x)).left at h
  exact h

end InducesHom

/-- If two maps from a fibred groupoid to slice fibrations are equivalences over the base,
their representing objects admit an isomorphism compatible with both maps up to a
`2`-isomorphism. -/
theorem Presentation.uniqueUpToIso.of_isEquivalence
    {P : FiberedCategoryOver.Groupoids C} {X X' : C}
    (j : P ⟶ slice X) (j' : P ⟶ slice X')
    (hj : BasedFunctor.IsEquivalence (toBasedFunctor j))
    (hj' : BasedFunctor.IsEquivalence (toBasedFunctor j')) :
    ∃ i : X ≅ X', Nonempty (j' ≅ j ≫ overMap i.hom) := by
  obtain ⟨q⟩ := hj.nonempty
  obtain ⟨q'⟩ := hj'.nonempty
  let e : P ≌ slice X := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := j) (g := ofBasedFunctor q.inverse)
    (Bicategory.InducedBicategory.isoMk q.unitIso)
    (Bicategory.InducedBicategory.isoMk q.counitIso)
  let e' : P ≌ slice X' := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := j') (g := ofBasedFunctor q'.inverse)
    (Bicategory.InducedBicategory.isoMk q'.unitIso)
    (Bicategory.InducedBicategory.isoMk q'.counitIso)
  let i : X ≅ X' := (slice.functor.fullyFaithful C).preimageIso
    ((Bicategory.HomotopyCategory.isoOfEquivalence e).symm ≪≫
      Bicategory.HomotopyCategory.isoOfEquivalence e')
  refine ⟨i, ?_⟩
  obtain ⟨k⟩ := (slice.eval.eq_iff_isomorphic (e.inv ≫ j')
    (overMap (slice.eval (e.inv ≫ j')))).mp
      (slice.eval.overMap (slice.eval (e.inv ≫ j'))).symm
  exact ⟨(λ_ j').symm ≪≫ Bicategory.whiskerRightIso e.unit j' ≪≫
    α_ j e.inv j' ≪≫ Bicategory.whiskerLeftIso j k⟩

/-- Objects whose slice fibrations are equivalent over the base to the same fibred groupoid
are isomorphic. -/
theorem Presentation.objectsIsomorphic.of_isEquivalence
    {P : FiberedCategoryOver.Groupoids C} {X X' : C}
    (j : P ⟶ slice X) (j' : P ⟶ slice X')
    (hj : BasedFunctor.IsEquivalence (toBasedFunctor j))
    (hj' : BasedFunctor.IsEquivalence (toBasedFunctor j')) :
    Nonempty (X ≅ X') := by
  obtain ⟨i, _⟩ := Presentation.uniqueUpToIso.of_isEquivalence j j' hj hj'
  exact ⟨i⟩

/-- Two bicategorical presentations of the same fibred groupoid have isomorphic representing
objects, compatibly with the presentations. -/
@[stacks 02Y3 "(2)"]
theorem Presentation.uniqueUpToIso
    {P : FiberedCategoryOver.Groupoids C} {X X' : C}
    (j : P ≌ slice X) (j' : P ≌ slice X') :
    ∃ i : X ≅ X', Nonempty (j'.hom ≅ j.hom ≫ overMap i.hom) := by
  apply Presentation.uniqueUpToIso.of_isEquivalence j.hom j'.hom
  · exact ⟨⟨{ inverse := toBasedFunctor j.inv
              unitIso := toBasedFunctorIso j.unit
              counitIso := toBasedFunctorIso j.counit }⟩⟩
  · exact ⟨⟨{ inverse := toBasedFunctor j'.inv
              unitIso := toBasedFunctorIso j'.unit
              counitIso := toBasedFunctorIso j'.counit }⟩⟩

/-- The representing objects of two bicategorical slice presentations are isomorphic. -/
theorem Presentation.objectsIsomorphic
    {P : FiberedCategoryOver.Groupoids C} {X X' : C}
    (j : P ≌ slice X) (j' : P ≌ slice X') :
    Nonempty (X ≅ X') := by
  obtain ⟨i, _⟩ := Presentation.uniqueUpToIso j j'
  exact ⟨i⟩

end FiberedCategoryOver.Groupoids

end CategoryTheory

/- Data and axiom audit: `Presentation.map`, `recover`, and `homEquiv` explicitly transport the
canonical slice data. `sorryAx` is confined to inverse, functor, and bicategorical coherence laws;
no representative is selected from a quotient class. -/
