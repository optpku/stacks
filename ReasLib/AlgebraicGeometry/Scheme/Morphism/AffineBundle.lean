module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Logic.Equiv.Fin.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Geometric properties of affine-space bundles

Morphisms locally isomorphic over their target to finite-dimensional relative affine space
are flat and have the corresponding relative dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom


/-- The relative affine-space model commutes with arbitrary base change, over the new base. -/
def affineSpaceBaseChangeIso (n : Type u) {T Y : Scheme.{u}} (g : T ⟶ Y) :
    Over.mk (pullback.snd (𝔸(n; Y) ↘ Y) g) ≅ Over.mk (𝔸(n; T) ↘ T) :=
  Over.isoMk (AffineSpace.isPullback_map (n := n) g).isoPullback.symm
    (AffineSpace.isPullback_map (n := n) g).isoPullback_inv_snd

/-- Split the coordinates into two groups, keeping the second group as base coordinates. -/
def affineSpaceSumToIterated (m n : Type u) (Y : Scheme.{u}) :
    𝔸(m ⊕ n; Y) ⟶ 𝔸(m; 𝔸(n; Y)) :=
  AffineSpace.homOfVector (AffineSpace.reindex Sum.inr Y)
    (fun i ↦ AffineSpace.coord Y (Sum.inl i))

/-- Join the coordinates of iterated affine space, pulling back the inner coordinates. -/
def affineSpaceIteratedToSum (m n : Type u) (Y : Scheme.{u}) :
    𝔸(m; 𝔸(n; Y)) ⟶ 𝔸(m ⊕ n; Y) :=
  AffineSpace.homOfVector (𝔸(m; 𝔸(n; Y)) ↘ 𝔸(n; Y) ≫ 𝔸(n; Y) ↘ Y)
    (Sum.elim (AffineSpace.coord 𝔸(n; Y))
      (fun i ↦ (𝔸(m; 𝔸(n; Y)) ↘ 𝔸(n; Y)).appTop (AffineSpace.coord Y i)))

/-- The intermediate projection in the coordinate splitting is the coordinate projection. -/
@[simp] theorem affineSpaceSumToIterated_over (m n : Type u) (Y : Scheme.{u}) :
    affineSpaceSumToIterated m n Y ≫ 𝔸(m; 𝔸(n; Y)) ↘ 𝔸(n; Y) =
      AffineSpace.reindex Sum.inr Y := by
  simp [affineSpaceSumToIterated]

/-- Joining coordinates preserves the intermediate projection. -/
@[simp] theorem affineSpaceIteratedToSum_reindex (m n : Type u) (Y : Scheme.{u}) :
    affineSpaceIteratedToSum m n Y ≫ AffineSpace.reindex Sum.inr Y =
      𝔸(m; 𝔸(n; Y)) ↘ 𝔸(n; Y) := by
  apply AffineSpace.hom_ext
  · simp [Category.assoc, affineSpaceIteratedToSum]
  · intro i
    simp [affineSpaceIteratedToSum]

/-- Relative affine space on a sum of index types is iterated relative affine space.
Both directions are given by their coordinates. -/
def affineSpaceSumIso (m n : Type u) (Y : Scheme.{u}) :
    𝔸(m ⊕ n; Y) ≅ 𝔸(m; 𝔸(n; Y)) where
  hom := affineSpaceSumToIterated m n Y
  inv := affineSpaceIteratedToSum m n Y
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · simp only [affineSpaceIteratedToSum, Category.assoc,
        AffineSpace.homOfVector_over, Category.id_comp]
      rw [← Category.assoc, affineSpaceSumToIterated_over, AffineSpace.reindex_over]
    · intro i
      cases i with
      | inl i => simp [affineSpaceIteratedToSum, affineSpaceSumToIterated]
      | inr i =>
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          affineSpaceIteratedToSum, AffineSpace.homOfVector_appTop_coord, Sum.elim_inr]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          affineSpaceSumToIterated_over]
        simp
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · simp [Category.assoc]
    · intro i
      simp [affineSpaceIteratedToSum, affineSpaceSumToIterated]


/-- An equivalence of coordinate index types explicitly reindexes relative affine space. -/
def affineSpaceReindexIso {m n : Type u} (e : m ≃ n) (Y : Scheme.{u}) :
    𝔸(n; Y) ≅ 𝔸(m; Y) where
  hom := AffineSpace.reindex e Y
  inv := AffineSpace.reindex e.symm Y
  hom_inv_id := by
    apply AffineSpace.hom_ext <;> simp
  inv_hom_id := by
    apply AffineSpace.hom_ext <;> simp

/-- Splitting coordinates preserves the original projection to the base. -/
theorem affineSpaceSumToIterated_toBase (m n : Type u) (Y : Scheme.{u}) :
    affineSpaceSumToIterated m n Y ≫
      (𝔸(m; 𝔸(n; Y)) ↘ 𝔸(n; Y) ≫ 𝔸(n; Y) ↘ Y) = 𝔸(m ⊕ n; Y) ↘ Y := by
  rw [← Category.assoc, affineSpaceSumToIterated_over, AffineSpace.reindex_over]

/-- Split finite-dimensional affine space into two ranks over an arbitrary base.
Taking the first rank to be one gives the successive affine-line factorization. -/
def affineSpaceAddIso (a b : ℕ) (Y : Scheme.{u}) :
    𝔸(ULift.{u} (Fin (a + b)); Y) ≅
      𝔸(ULift.{u} (Fin a); 𝔸(ULift.{u} (Fin b); Y)) :=
  affineSpaceReindexIso
    (((Equiv.ulift : ULift.{u} (Fin a) ≃ Fin a).sumCongr
      (Equiv.ulift : ULift.{u} (Fin b) ≃ Fin b)).trans
      (finSumFinEquiv.trans Equiv.ulift.symm)) Y ≪≫
    affineSpaceSumIso _ _ Y

/-- The finite-rank splitting commutes with the original projection. -/
@[simp] theorem affineSpaceAddIso_hom_over (a b : ℕ) (Y : Scheme.{u}) :
    (affineSpaceAddIso a b Y).hom ≫
        𝔸(ULift.{u} (Fin a); 𝔸(ULift.{u} (Fin b); Y)) ↘
          𝔸(ULift.{u} (Fin b); Y) ≫ 𝔸(ULift.{u} (Fin b); Y) ↘ Y =
      𝔸(ULift.{u} (Fin (a + b)); Y) ↘ Y := by
  simp only [affineSpaceAddIso, affineSpaceReindexIso, affineSpaceSumIso, Iso.trans_hom,
    Category.assoc, affineSpaceSumToIterated_toBase, AffineSpace.reindex_over]

/-- Local affine-space triviality is stable under arbitrary base change.
A trivializing open pulls back to its inverse image; no compactness of the base is assumed. -/
theorem localAffineSpace_pullback_snd {X Y T : Scheme.{u}}
    (f : X ⟶ Y) (g : T ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    ∀ t : T, ∃ V : T.Opens, t ∈ V ∧
      Nonempty (Over.mk ((pullback.snd f g) ∣_ V) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); V.toScheme) ↘ V.toScheme)) := by
  intro t
  obtain ⟨U, ht, ⟨e⟩⟩ := h_local (g t)
  refine ⟨g ⁻¹ᵁ U, ht, ?_⟩
  have hW : (pullback.snd f g) ⁻¹ᵁ (g ⁻¹ᵁ U) =
      (pullback.fst f g) ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ (pullback.snd f g) ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    simp only [← Scheme.Hom.comp_preimage, pullback.condition, inf_idem]
  have hs := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f g)
    (US := U) (UT := g ⁻¹ᵁ U) (UX := f ⁻¹ᵁ U) le_rfl le_rfl hW
  simp only [Scheme.Hom.resLE, Scheme.homOfLE_rfl, Category.id_comp] at hs
  let e₁ : Over.mk ((pullback.snd f g) ∣_ (g ⁻¹ᵁ U)) ≅
      Over.mk (pullback.snd (f ∣_ U) (g ∣_ U)) :=
    Over.isoMk hs.isoPullback hs.isoPullback_hom_snd
  exact ⟨e₁ ≪≫ (Over.pullback (g ∣_ U)).mapIso e ≪≫
    affineSpaceBaseChangeIso (ULift.{u} (Fin r)) (g ∣_ U)⟩


/-- Transfer a property local on the target from relative affine space to a locally
trivial affine-space bundle. The local identifications are only eliminated into a proposition. -/
theorem property_of_localAffineSpace
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme)))
    (h_affine : ∀ T : Scheme.{u}, P (𝔸(ULift.{u} (Fin r); T) ↘ T)) : P f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro y
  obtain ⟨U, hy, ⟨e⟩⟩ := h_local y
  exact ⟨U, hy, (P.comma_iso_iff e).mpr (h_affine U.toScheme)⟩

/-- An affine-space bundle is affine over its target, without any compactness assumption
on the target. -/
theorem isAffineHom_of_localAffineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    IsAffineHom f :=
  property_of_localAffineSpace (@IsAffineHom) f r h_local (fun _ ↦ inferInstance)

/-- Affine-space bundles are quasi-compact morphisms; the schemes need not be quasi-compact. -/
theorem quasiCompact_of_localAffineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    QuasiCompact f :=
  property_of_localAffineSpace (@QuasiCompact) f r h_local (fun _ ↦ inferInstance)

/-- A rank-zero affine-space bundle is an isomorphism of its specified projection.
This does not choose a local or global inverse as additional data. -/
theorem isIso_of_localAffineSpace_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin 0); U.toScheme) ↘ U.toScheme))) :
    IsIso f :=
  property_of_localAffineSpace (MorphismProperty.isomorphisms Scheme) f 0 h_local
    (fun _ ↦ inferInstance)

/-- A morphism locally isomorphic over its target to relative affine space is flat. -/
theorem flat_of_localAffineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    Flat f := by
  apply property_of_localAffineSpace (@Flat) f r h_local
  intro T
  apply MorphismProperty.pullback_fst
  have := CategoryTheory.Limits.isIso_of_isTerminal
    AlgebraicGeometry.specULiftZIsTerminal CategoryTheory.Limits.terminalIsTerminal
    (CategoryTheory.Limits.terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))))
  rw [← CategoryTheory.Limits.terminal.comp_from
    (Spec.map (CommRingCat.ofHom MvPolynomial.C)),
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat),
    HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap (ULift.{u} ℤ)
    (MvPolynomial (ULift.{u} (Fin r)) (ULift.{u} ℤ))).Flat
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- A morphism locally isomorphic over its target to relative affine `r`-space is locally
of finite type and has relative dimension `r`. -/
theorem relativeDimension_of_localAffineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    RelativeDimension f r := sorry

/-- Local finite type of an affine-space bundle follows directly from its local models,
independently of the relative-dimension calculation. -/
theorem locallyOfFiniteType_of_localAffineSpace {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      Nonempty (Over.mk (f ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    LocallyOfFiniteType f :=
  property_of_localAffineSpace (@LocallyOfFiniteType) f r h_local (fun _ ↦ inferInstance)

/-- The source of an affine-space bundle over a scheme locally of finite type over a base
is locally of finite type over that base. -/
theorem locallyOfFiniteType_over_of_localAffineSpace {S : Scheme.{u}}
    (X Y : Over S) [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) (r : ℕ)
    (h_local : ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧
      Nonempty (Over.mk (f.left ∣_ U) ≅
        Over.mk (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme))) :
    LocallyOfFiniteType X.hom := by
  have hcomp : LocallyOfFiniteType (f.left ≫ Y.hom) :=
    @locallyOfFiniteType_comp _ _ _ f.left Y.hom
      (locallyOfFiniteType_of_localAffineSpace f.left r h_local)
      inferInstance
  rwa [Over.w f] at hcomp

end AlgebraicGeometry.Scheme.Hom
