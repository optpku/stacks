module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood.UniversalProperty

/-!
# Affine Spf morphisms from algebra maps

An `A`-algebra structure on a ring `B` induces a morphism of fppf sheafy
formal spectra
`completionAlongSubspace (V(IB) ↪ Spec(B)) ⟶
completionAlongSubspace (Spec(A ⧸ I) ↪ Spec(A))`, by postcomposition with
`Spec.map (algebraMap A B)`. The power-stage maps
`Spec(B ⧸ (IB) ^ (n + 1)) ⟶ Spec(A ⧸ I ^ (n + 1))` remain as a comparison
bridge, not as the `Spf` morphism itself.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A commutative square of closed immersions induces a map of their
positive-order infinitesimal neighbourhoods over the ambient map. -/
theorem exists_neighbourhoodMap_of_commSq
    {S : Scheme.{u}} {Z X Z' X' : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i']
    (a : Z ⟶ Z') (f : X ⟶ X') (sq : CommSq a i i' f)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Hom.InfinitesimalNeighbourhood.space i n ⟶
        Hom.InfinitesimalNeighbourhood.space i' n,
      g ≫ Hom.InfinitesimalNeighbourhood.toAmbient i' n =
        Hom.InfinitesimalNeighbourhood.toAmbient i n ≫ f := by
  let b := Hom.InfinitesimalNeighbourhood.toAmbient i n ≫ f
  have sq' : CommSq a (Hom.InfinitesimalNeighbourhood.fromSource i n) i' b := by
    refine ⟨sq.w.trans ?_⟩
    exact (congrArg (fun g ↦ g ≫ f)
      (Hom.InfinitesimalNeighbourhood.fromSource_toAmbient i n)).symm.trans
        (Category.assoc _ _ _)
  obtain ⟨lift⟩ := Hom.InfinitesimalNeighbourhood.existsUnique_lift i' n hn
    (Hom.InfinitesimalNeighbourhood.fromSource i n) a b sq'
  exact ⟨lift.default.l, lift.default.fac_right⟩

/-- Postcomposition along a square of closed immersions takes a section of the
`n`th neighbourhood to a section of the `(n + 1)`st neighbourhood. -/
theorem factorsThroughNeighbourhood_of_commSq
    {S : Scheme.{u}} {Z X Z' X' : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i']
    (a : Z ⟶ Z') (f : X ⟶ X') (sq : CommSq a i i' f)
    (n : ℕ) {U : (Over S)ᵒᵖ} {x : X.functorOfPoints.obj U}
    (hx : factorsThroughNeighbourhood i n x) :
    factorsThroughNeighbourhood i' (n + 1) (f.app U x) := by
  rcases hx with ⟨y, hy⟩
  -- Pass to a positive-order neighbourhood to use its universal property.
  obtain ⟨t, ht⟩ : ∃ t : Hom.InfinitesimalNeighbourhood.space i n ⟶
      Hom.InfinitesimalNeighbourhood.space i (n + 1),
      t ≫ Hom.InfinitesimalNeighbourhood.toAmbient i (n + 1) =
        Hom.InfinitesimalNeighbourhood.toAmbient i n :=
    ⟨Hom.InfinitesimalNeighbourhood.transition i (Nat.le_succ n),
      Hom.InfinitesimalNeighbourhood.transition_comp_toAmbient i (Nat.le_succ n)⟩
  obtain ⟨g, hg⟩ := exists_neighbourhoodMap_of_commSq i i' a f sq (n + 1)
    (Nat.succ_le_succ (Nat.zero_le n))
  refine ⟨g.app _ (t.app _ y), ?_⟩
  have ht' := congrArg (fun τ : Hom.InfinitesimalNeighbourhood.space i n ⟶ X ↦
    τ.app U y) ht
  have hg' := congrArg
    (fun τ : Hom.InfinitesimalNeighbourhood.space i (n + 1) ⟶ X' ↦
      τ.app U (t.app _ y)) hg
  exact hg'.trans (congrArg (f.app _) (ht'.trans hy))

/-- A commutative square of closed immersions preserves fppf-local factorization
through infinitesimal neighbourhoods under postcomposition. -/
theorem fppfLocallyFactorsThroughNeighbourhood_of_commSq
    {S : Scheme.{u}} {Z X Z' X' : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i']
    (a : Z ⟶ Z') (f : X ⟶ X') (sq : CommSq a i i' f)
    {U : (Over S)ᵒᵖ} {x : X.functorOfPoints.obj U}
    (hx : fppfLocallyFactorsThroughNeighbourhood i x) :
    fppfLocallyFactorsThroughNeighbourhood i' (f.app U x) := by
  rcases hx with ⟨κ, cover, π, hcover, hx⟩
  refine ⟨κ, cover, π, hcover, ?_⟩
  intro k
  rcases hx k with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  simpa only [NatTrans.naturality_apply] using
    factorsThroughNeighbourhood_of_commSq i i' a f sq n hn

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The affine scheme `Spec(A)` as an algebraic space over `S`. -/
def specOver {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) : AlgebraicSpace S :=
  ofOver (Over.mk hA)

/-- `specOver hA` is `ofOver` of the structure morphism `hA`. -/
theorem specOver_eq {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) :
    specOver hA = ofOver (Over.mk hA) :=
  rfl

/-- The closed immersion `Spec(A ⧸ I) ⟶ Spec(A)` of algebraic spaces over `S`. -/
def closedImmersion {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) (I : Ideal A) :
    specOver (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hA) ⟶
      specOver hA :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) rfl

/-- `closedImmersion hA I` is `ofOverHomMk` of `Spec.map` of `Ideal.Quotient.mk I`. -/
theorem closedImmersion_eq {A : Type u} [CommRing A] {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) (I : Ideal A) :
    closedImmersion hA I =
      ofOverHomMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) rfl :=
  rfl

/-- `closedImmersion hA I` is a closed immersion of algebraic spaces. -/
instance instIsClosedImmersion_closedImmersion {A : Type u} [CommRing A]
    {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) (I : Ideal A) :
    AlgebraicSpace.IsClosedImmersion (closedImmersion hA I) :=
  (AlgebraicSpace.isClosedImmersion_iff _).2 <| by
    letI : (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)
        (X := S)).IsStableUnderBaseChange :=
      { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
          (P := @AlgebraicGeometry.IsClosedImmersion)
          (sq.map (Over.forget S)) h }
    change (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)).presheaf
      (AlgebraicSpace.ofOverHomMk
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) rfl)
    rw [AlgebraicSpace.ofOverHomMk_eq]
    apply MorphismProperty.relative_map_iff.mpr
    change AlgebraicGeometry.IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    exact AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _
      Ideal.Quotient.mk_surjective

/-- The morphism `Spec(B) ⟶ Spec(A)` of algebraic spaces over `S` induced by
`algebraMap A B`. -/
def algebraMapOver {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) :
    specOver (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA) ⟶ specOver hA :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) rfl

/-- `algebraMapOver B hA` is `ofOverHomMk` of `Spec.map` of `algebraMap A B`. -/
theorem algebraMapOver_eq {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) :
    algebraMapOver B hA =
      ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) rfl :=
  rfl

/-- If a Yoneda section of `Spec(B)` fppf-locally factors through a neighbourhood
of `V(IB)`, then its postcomposition with `algebraMapOver B hA` fppf-locally
factors through a neighbourhood of `Spec(A ⧸ I)`. -/
theorem fppfLocallyFactorsThroughNeighbourhood_algebraMap {A : Type u}
    (B : Type u) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)
    {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) {U : (Over S)ᵒᵖ}
    {x : (specOver (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)).functorOfPoints.obj U}
    (hx :
      fppfLocallyFactorsThroughNeighbourhood
        (closedImmersion
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
          (I.map (algebraMap A B)))
        x) :
    fppfLocallyFactorsThroughNeighbourhood (closedImmersion hA I)
      ((algebraMapOver B hA).app U x) := by
  let iA := closedImmersion hA I
  let iB := closedImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA) (I.map (algebraMap A B))
  let f := algebraMapOver B hA
  let q := Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B)
    (Ideal.le_comap_map (f := algebraMap A B))
  have hq : Spec.map (CommRingCat.ofHom q) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
    simp only [q, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Ideal.quotientMap_comp_mk]
  let a : specOver
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B)))) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)) ⟶
      specOver (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hA) :=
    ofOverHomMk (Spec.map (CommRingCat.ofHom q)) (by
      rw [← Category.assoc, hq, Category.assoc])
  have square : CommSq a iB iA f := by
    constructor
    change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    rw [← yoneda.map_comp, ← yoneda.map_comp]
    apply congrArg yoneda.map
    apply Over.OverMorphism.ext
    exact hq
  exact fppfLocallyFactorsThroughNeighbourhood_of_commSq iB iA a f square hx

/-- The morphism `Spf(B) ⟶ Spf(A)` of fppf sheafy formal spectra induced by
`algebraMap A B`. -/
def spfAdicCompletionMap {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) (I : Ideal A) :
    completionAlongSubspace
        (closedImmersion
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
          (I.map (algebraMap A B))) ⟶
      completionAlongSubspace (closedImmersion hA I) where
  app U :=
    ofHom fun x ↦
      ⟨(algebraMapOver B hA).app U x.1,
        fppfLocallyFactorsThroughNeighbourhood_algebraMap B I hA x.2⟩
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- The underlying section of `spfAdicCompletionMap` is the component of
`algebraMapOver`. -/
theorem spfAdicCompletionMap_app {A : Type u} (B : Type u) [CommRing A]
    [CommRing B] [Algebra A B] {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S)
    (I : Ideal A) (U : (Over S)ᵒᵖ)
    (x :
      (completionAlongSubspace
          (closedImmersion
            (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
            (I.map (algebraMap A B)))).obj
        U) :
    (completionAlongSubspace.ι (closedImmersion hA I)).app U
        ((spfAdicCompletionMap B hA I).app U x) =
      (algebraMapOver B hA).app U
        ((completionAlongSubspace.ι
            (closedImmersion
              (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
              (I.map (algebraMap A B)))).app
          U x) :=
  rfl

/-- The kernel inequality needed to induce
`A ⧸ I ^ n →+* B ⧸ (I.map (algebraMap A B)) ^ n` from `algebraMap A B`. -/
theorem le_comap_map_pow {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) (n : ℕ) :
    I ^ n ≤ ((I.map (algebraMap A B)) ^ n).comap (algebraMap A B) :=
  (Ideal.pow_right_mono (Ideal.le_comap_map (f := algebraMap A B)) n).trans
    (Ideal.le_comap_pow (f := algebraMap A B) (K := I.map (algebraMap A B)) n)

/-- The affine stage map
`Spec(B ⧸ (IB) ^ (n + 1)) ⟶ Spec(A ⧸ I ^ (n + 1))` over `S` induced by
`algebraMap A B`. -/
def powerStageMap {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) (n : ℕ) {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) :
    powerStage (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
      (I.map (algebraMap A B)) n ⟶
      powerStage hA I n :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (n + 1))
        (algebraMap A B) (le_comap_map_pow B I (n + 1)))))
    (by
      change Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (n + 1))
            (algebraMap A B) (le_comap_map_pow B I (n + 1)))) ≫
          (powerStage hA I n).hom =
        (powerStage (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
          (I.map (algebraMap A B)) n).hom
      change Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (n + 1))
            (algebraMap A B) (le_comap_map_pow B I (n + 1)))) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ hA) =
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk ((I.map (algebraMap A B)) ^ (n + 1)))) ≫
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
      simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Ideal.quotientMap_comp_mk])

/-- The underlying scheme morphism of `powerStageMap` is `Spec.map` of
`Ideal.quotientMap` applied to `algebraMap A B`. -/
theorem powerStageMap_left {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) (n : ℕ) {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) :
    (powerStageMap B I n hA).left =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (n + 1))
          (algebraMap A B) (le_comap_map_pow B I (n + 1)))) := by
  rfl

/-- The morphism of power-thickening diagrams induced by `algebraMap A B`. -/
def powerThickeningsMap {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) {S : Scheme.{u}} (hA : Spec (.of A) ⟶ S) :
    powerThickenings (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ hA)
      (I.map (algebraMap A B)) ⟶
      powerThickenings hA I where
  app n := powerStageMap B I n hA
  naturality := by
    intro m n transitionHom
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow
        (I.map (algebraMap A B))
        (Nat.succ_le_succ (leOfHom transitionHom)))) ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (n + 1))
            (algebraMap A B) (le_comap_map_pow B I (n + 1)))) =
      Spec.map (CommRingCat.ofHom
          (Ideal.quotientMap ((I.map (algebraMap A B)) ^ (m + 1))
            (algebraMap A B) (le_comap_map_pow B I (m + 1)))) ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.factorPow I
            (Nat.succ_le_succ (leOfHom transitionHom))))
    rw [← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp [Ideal.Quotient.factorPow, ← Ideal.Quotient.mk_algebraMap]

/-- Components of `powerThickeningsMap` are the stage maps `powerStageMap`. -/
theorem powerThickeningsMap_app {A : Type u} (B : Type u) [CommRing A]
    [CommRing B] [Algebra A B] (I : Ideal A) (n : ℕ) {S : Scheme.{u}}
    (hA : Spec (.of A) ⟶ S) :
    (powerThickeningsMap B I hA).app n = powerStageMap B I n hA :=
  rfl

end AlgebraicGeometry.AffineFormalAlgebraicSpace
