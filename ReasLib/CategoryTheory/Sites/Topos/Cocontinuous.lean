module

public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cocontinuous functors of sites

This file owns the sheaf-theoretic functors and the induced morphism of topoi
attached to a cocontinuous functor of sites.  The coefficient-generic
pullback is separated from the set-valued adjunction and exactness API,
because the latter uses the canonical right-Kan-extension description of
cocontinuous pushforward.

## Main declarations

- `Functor.sheafPullbackCocontinuous` is the coefficient-generic sheafified
  pullback.
- `Functor.sheafPullbackCocontinuousAdjunction` and
  `Functor.sheafPullbackCocontinuous_exact` give its set-valued adjunction
  and exactness properties.
- `Functor.morphismOfTopoiInOfCocontinuous` packages the resulting geometric
  morphism.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- The coefficient-generic pullback of sheaves along a cocontinuous functor:
forget to presheaves, precompose along the opposite functor, and sheafify. -/
def sheafPullbackCocontinuous
    (G : C ⥤ D)
    (A : Type (w + 1)) [Category.{w} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify J A] :
    Sheaf K A ⥤ Sheaf J A :=
  sheafToPresheaf K A ⋙
    (whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op ⋙
    presheafToSheaf J A

section ContinuousCocontinuous

variable (G : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [G.IsContinuous J K] [G.IsCocontinuous J K]
variable [∀ F : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension F]

/-- The component of the comparison from cocontinuous pullback to continuous
pushforward for a functor of sites which has both properties. -/
noncomputable def CocontinuousPullback.comparisonApp
    (F : Sheaf K (Type w)) :
    (G.sheafPullbackCocontinuous (Type w) J K).obj F ⟶
      (G.sheafPushforwardContinuous (Type w) J K).obj F :=
  (G.pushforwardContinuousSheafificationCompatibility (Type w) J K).hom.app F.obj ≫
    (G.sheafPushforwardContinuous (Type w) J K).map (sheafificationIso F).inv

/-- The cocontinuous-to-continuous comparison components are natural in the
input sheaf. -/
theorem CocontinuousPullback.comparisonApp_naturality
    {F F' : Sheaf K (Type w)} (η : F ⟶ F') :
    (G.sheafPullbackCocontinuous (Type w) J K).map η ≫
        CocontinuousPullback.comparisonApp G J K F' =
      CocontinuousPullback.comparisonApp G J K F ≫
        (G.sheafPushforwardContinuous (Type w) J K).map η := sorry

/-- The natural comparison from cocontinuous sheaf pullback to continuous
sheaf pushforward. -/
@[stacks 06NW "cocontinuous-to-continuous comparison"]
noncomputable def CocontinuousPullback.comparison :
    G.sheafPullbackCocontinuous (Type w) J K ⟶
      G.sheafPushforwardContinuous (Type w) J K :=
  NatTrans.mk
    (fun F ↦ CocontinuousPullback.comparisonApp G J K F)
    (fun {_ _} η ↦
      CocontinuousPullback.comparisonApp_naturality G J K η)

/-- The isomorphism from cocontinuous pullback to continuous pushforward is the
sheafification compatibility isomorphism followed by the inverse of the
pushforward of the sheafification isomorphism. -/
@[stacks 06NW "actual cocontinuous-to-continuous comparison"]
noncomputable def CocontinuousPullback.comparisonIso :
    G.sheafPullbackCocontinuous (Type w) J K ≅
      G.sheafPushforwardContinuous (Type w) J K :=
  NatIso.ofComponents
    (fun F =>
      (G.pushforwardContinuousSheafificationCompatibility (Type w) J K).app F.obj ≪≫
        ((G.sheafPushforwardContinuous (Type w) J K).mapIso (sheafificationIso F)).symm)
    (fun {_ _} η ↦ CocontinuousPullback.comparisonApp_naturality G J K η)

/-- The actual isomorphism's forward transformation is the canonical comparison. -/
@[simp]
theorem CocontinuousPullback.comparisonIso_hom :
    (CocontinuousPullback.comparisonIso G J K).hom =
      CocontinuousPullback.comparison G J K :=
  rfl

/-- The canonical comparison from cocontinuous pullback to continuous
pushforward is invertible. -/
@[stacks 06NW "invertibility of the cocontinuous-to-continuous comparison"]
instance CocontinuousPullback.comparison.isIso :
    IsIso (CocontinuousPullback.comparison G J K) :=
  (CocontinuousPullback.comparisonIso G J K).isIso_hom

/-- An explicit isomorphism presentation of the canonical cocontinuous-to-continuous
comparison.  The equality field is part of the presentation, so downstream constructions can
use the inverse data without carrying an unrelated proof argument alongside the isomorphism. -/
@[stacks 06NW "explicit cocontinuous-to-continuous comparison"]
structure CocontinuousPullback.ComparisonIso where
  /-- The displayed isomorphism between the two sheaf functors. -/
  iso : G.sheafPullbackCocontinuous (Type w) J K ≅
    G.sheafPushforwardContinuous (Type w) J K
  /-- The forward map is the canonical comparison. -/
  hom_eq : iso.hom = CocontinuousPullback.comparison G J K

/-- Package an isomorphism and a proof that its forward map is the canonical comparison. -/
def CocontinuousPullback.ComparisonIso.ofIso
    (e : G.sheafPullbackCocontinuous (Type w) J K ≅
      G.sheafPushforwardContinuous (Type w) J K)
    (h : e.hom = CocontinuousPullback.comparison G J K) :
    CocontinuousPullback.ComparisonIso G J K :=
  ⟨e, h⟩

/-- Explicit presentations of the canonical cocontinuous-to-continuous comparison are unique. -/
theorem CocontinuousPullback.ComparisonIso.eq
    (e e' : CocontinuousPullback.ComparisonIso G J K) : e = e' := sorry

/- The structure is a proof-carrying presentation of the canonical comparison.  Its fields and
   the two small constructors are tagged separately so consumers can find the exact data/spec
   boundary without searching through the parent comparison declaration. -/
attribute [stacks 06NW "cocontinuous comparison isomorphism field"]
  CocontinuousPullback.ComparisonIso.iso
attribute [stacks 06NW "cocontinuous comparison specification field"]
  CocontinuousPullback.ComparisonIso.hom_eq
attribute [stacks 06NW "cocontinuous comparison isomorphism constructor"]
  CocontinuousPullback.ComparisonIso.ofIso
attribute [stacks 06NW "cocontinuous comparison presentation uniqueness"]
  CocontinuousPullback.ComparisonIso.eq

end ContinuousCocontinuous

section ContinuousCocontinuousEpimorphisms

variable {G : C ⥤ D}
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [G.IsContinuous J K]

namespace SheafPushforwardContinuous

/-- Continuous direct image along a cocontinuous functor of sites preserves
locally surjective morphisms of `Type`-valued sheaves.  The generic mapped
morphism instance is supplied by `Functor.PreservesLocallySurjective`. -/
instance preservesLocallySurjective
    [G.IsCocontinuous J K] :
    (G.sheafPushforwardContinuous (Type w) J K).PreservesLocallySurjective := sorry

/-- Stacks' covering condition, expressed using all arrows of covering sieves.

The coefficient universe contains both sites' object and morphism universes.
Thus `S.Arrow` and `R.Arrow` index actual coproducts here, with no assumption
that covering sieves admit smaller generating families.  Write `a` for the
sheafified representable functor.  The equation says exactly that
`∐ a(G(W)) → a(G(U))` factors through `∐ a(V) → a(G(U))`.

This is the covering-family condition of Stacks, Lemma 04D7: replace a family
by all arrows in its generated sieve.  Each added arrow factors through an
original member, so the two coproduct maps factor through each other.
The same argument applies to source families after applying `G`.
Empty covering sieves are included. -/
def HasSheafifiedCoverFactorization
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasWeakSheafify K (Type (max w u₁ v₁ u₂ v₂))] : Prop :=
  let a := uliftYoneda.{max w u₁ v₁ u₂ v₂} ⋙
    presheafToSheaf K (Type (max w u₁ v₁ u₂ v₂))
  ∀ (U : C) (S : K.Cover (G.obj U)), ∃ (R : J.Cover U),
    ∃ (φ : (∐ fun i : R.Arrow ↦ a.obj (G.obj i.Y)) ⟶
        (∐ fun i : S.Arrow ↦ a.obj i.Y)),
      φ ≫ Sigma.desc (fun i : S.Arrow ↦ a.map i.f) =
        Sigma.desc (fun i : R.Arrow ↦ a.map (G.map i.f))

/-- Cocontinuity implies Stacks' sheafified covering condition: take the
pulled-back covering sieve and send each summand to its image summand.
This proof uses no choice of factorizations or unproved existence result. -/
theorem hasSheafifiedCoverFactorization_of_isCocontinuous
    [HasWeakSheafify K (Type (max w u₁ v₁ u₂ v₂))]
    [G.IsCocontinuous J K] : HasSheafifiedCoverFactorization.{w} G J K := by
  let a := uliftYoneda.{max w u₁ v₁ u₂ v₂} ⋙
    presheafToSheaf K (Type (max w u₁ v₁ u₂ v₂))
  intro U S
  let R : J.Cover U := ⟨(S : Sieve (G.obj U)).functorPullback G,
    G.cover_lift J K S.property⟩
  let k : R.Arrow → S.Arrow := fun i ↦ ⟨G.obj i.Y, G.map i.f, i.hf⟩
  refine ⟨R, Sigma.desc (fun i : R.Arrow ↦
    Sigma.ι (fun j : S.Arrow ↦ a.obj j.Y) (k i)), ?_⟩
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_desc_assoc, Sigma.ι_desc]
  rfl

/-- Stacks' weaker criterion for preservation of local surjectivity.

Only factorization after sheafification is required; membership of the
original image arrows in the covering sieve is not required.  Continuity
suffices to define direct image, so no exactness assumption on inverse image
is needed.  The coefficient universe is large enough for all covering sieves
of both sites, as in Stacks' small-site convention. -/
theorem preservesLocallySurjective_of_stacks
    [HasWeakSheafify K (Type (max w u₁ v₁ u₂ v₂))]
    (h : HasSheafifiedCoverFactorization.{w} G J K) :
    (G.sheafPushforwardContinuous (Type (max w u₁ v₁ u₂ v₂)) J K).PreservesLocallySurjective := sorry

/-- Continuous direct image along a cocontinuous functor of sites preserves epimorphisms of
`Type`-valued sheaves whenever local surjectivity detects epimorphisms in the input sheaf
category. -/
instance preservesEpimorphisms
    [G.IsCocontinuous J K] [HasSheafify K (Type w)] :
    (G.sheafPushforwardContinuous (Type w) J K).PreservesEpimorphisms := sorry

end SheafPushforwardContinuous

end ContinuousCocontinuousEpimorphisms

section Cocontinuous

variable (G : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsCocontinuous J K]
variable [∀ F : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseRightKanExtension F]

/-- The set-valued cocontinuous sheaf pullback is left adjoint to the
cocontinuous sheaf pushforward. -/
noncomputable def sheafPullbackCocontinuousAdjunction
    [HasWeakSheafify J (Type w)] :
    G.sheafPullbackCocontinuous (Type w) J K ⊣ G.sheafPushforwardCocontinuous (Type w) J K :=
  ((G.op.ranAdjunction (Type w)).comp (sheafificationAdjunction J (Type w))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K (Type w)) (Functor.FullyFaithful.id _)
    (Iso.refl _)
    (G.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type w) J K).symm

/-- The set-valued cocontinuous sheaf pullback preserves finite limits and
finite colimits. -/
theorem sheafPullbackCocontinuous_exact
    [HasSheafify J (Type w)] :
    exactFunctor (Sheaf K (Type w)) (Sheaf J (Type w))
      (G.sheafPullbackCocontinuous (Type w) J K) := by
  change PreservesFiniteLimits (G.sheafPullbackCocontinuous (Type w) J K) ∧
    PreservesFiniteColimits (G.sheafPullbackCocontinuous (Type w) J K)
  constructor
  · unfold sheafPullbackCocontinuous
    letI := comp_preservesFiniteLimits
      ((whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).obj G.op) (presheafToSheaf J (Type w))
    exact comp_preservesFiniteLimits _ _
  · letI := (G.sheafPullbackCocontinuousAdjunction J K).leftAdjoint_preservesColimits
    infer_instance

/-- A cocontinuous functor of sites determines a morphism of topoi whose
inverse image is the sheafified pullback and whose direct image is the
cocontinuous sheaf pushforward. -/
def morphismOfTopoiInOfCocontinuous
    [HasSheafify J (Type w)] : MorphismOfTopoiIn K J where
  inverseImageFunctor :=
    (LeftExactFunctor.ofExact (Sheaf K (Type w)) (Sheaf J (Type w))).obj
      ⟨G.sheafPullbackCocontinuous (Type w) J K,
        G.sheafPullbackCocontinuous_exact J K⟩
  pushforward := G.sheafPushforwardCocontinuous (Type w) J K
  adjunction := G.sheafPullbackCocontinuousAdjunction J K

/-- The direct image of the cocontinuously induced morphism of topoi is the
cocontinuous sheaf pushforward. -/
@[simp] theorem morphismOfTopoiInOfCocontinuous_pushforward
    [HasSheafify J (Type w)] :
    (G.morphismOfTopoiInOfCocontinuous J K).pushforward =
      G.sheafPushforwardCocontinuous (Type w) J K := rfl

/-- The inverse image of the cocontinuously induced morphism of topoi is the
sheafified cocontinuous pullback. -/
@[simp] theorem morphismOfTopoiInOfCocontinuous_inverseImage
    [HasSheafify J (Type w)] :
    (G.morphismOfTopoiInOfCocontinuous J K).inverseImage =
      G.sheafPullbackCocontinuous (Type w) J K := rfl

/-- The adjunction stored by the cocontinuously induced morphism of topoi is
the canonical cocontinuous pullback-pushforward adjunction. -/
theorem morphismOfTopoiInOfCocontinuous_spec
    [HasSheafify J (Type w)] :
    (G.morphismOfTopoiInOfCocontinuous J K).adjunction =
      G.sheafPullbackCocontinuousAdjunction J K := rfl

end Cocontinuous

end CategoryTheory.Functor
