module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangles of pseudo-coherent derived modules

For a fixed degree, pseudo-coherence has the shifted two-out-of-three behavior expected from
bounded finite-free approximations.  The API is attached to the canonical
`DerivedCategory.IsMPseudoCoherent` predicate, independently of the proof model used to establish
the approximation theorem.

@stack 064R
-/

@[expose] public section

noncomputable section

open CategoryTheory ObjectProperty Pretriangulated
open scoped ZeroObject

universe u

namespace CategoryTheory.DerivedCategory.IsMPseudoCoherent

variable {R : Type u} [Ring R]

/-- Shifting by `n` translates the pseudo-coherence bound by `n`. -/
theorem shift {K : DerivedCategory (ModuleCat R)} {m : ℤ}
    (hK : K.IsMPseudoCoherent m) (n : ℤ) :
    (K⟦n⟧).IsMPseudoCoherent (m - n) := sorry

/-- Pseudo-coherence after a shift is equivalent to pseudo-coherence with the translated bound. -/
@[stacks 064R "shifted pseudo-coherence"]
theorem shift_iff (K : DerivedCategory (ModuleCat R)) (n m : ℤ) :
    (K⟦n⟧).IsMPseudoCoherent (m - n) ↔ K.IsMPseudoCoherent m := by
  constructor
  · intro hK
    have hK' := shift hK (-n)
    let e := shiftFunctorCompIsoId (DerivedCategory (ModuleCat R)) n (-n)
      (add_neg_cancel n)
    exact IsMPseudoCoherent.ofIso (e.app K) (by simpa using hK')
  · intro hK
    exact shift hK n

/-- Lemma 15.65.2 (2): the middle vertex inherits the common pseudo-coherence bound. -/
@[stacks 064R "(2)"]
theorem obj₂ {m : ℤ} (T : Triangle (DerivedCategory (ModuleCat R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat R)))
    (h₁ : T.obj₁.IsMPseudoCoherent m)
    (h₃ : T.obj₃.IsMPseudoCoherent m) :
    T.obj₂.IsMPseudoCoherent m := sorry

/-- Lemma 15.65.2 (1): the third vertex inherits the indicated pseudo-coherence bound. -/
@[stacks 064R "(1)"]
theorem obj₃ {m : ℤ} (T : Triangle (DerivedCategory (ModuleCat R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat R)))
    (h₁ : T.obj₁.IsMPseudoCoherent (m + 1))
    (h₂ : T.obj₂.IsMPseudoCoherent m) :
    T.obj₃.IsMPseudoCoherent m := by
  apply obj₂ T.rotate (rot_of_distTriang T hT) h₂
  simpa using shift h₁ 1

/-- Lemma 15.65.2 (3): the first vertex inherits the shifted pseudo-coherence bound. -/
@[stacks 064R "(3)"]
theorem obj₁ {m : ℤ} (T : Triangle (DerivedCategory (ModuleCat R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat R)))
    (h₂ : T.obj₂.IsMPseudoCoherent (m + 1))
    (h₃ : T.obj₃.IsMPseudoCoherent m) :
    T.obj₁.IsMPseudoCoherent (m + 1) := by
  apply obj₂ T.invRotate (inv_rot_of_distTriang T hT)
  · simpa using shift h₃ (-1)
  · simpa using h₂

/-- For fixed `m`, `m`-pseudo-coherent objects satisfy the two-out-of-three property for
distinguished triangles. -/
@[stacks 064R "m-pseudo-coherent objects satisfy two-out-of-three"]
instance isTriangulatedClosed₂ (m : ℤ) :
    IsTriangulatedClosed₂
      (fun K : DerivedCategory (ModuleCat R) ↦ K.IsMPseudoCoherent m) :=
  .mk' (fun T hT h₁ h₃ ↦ obj₂ T hT h₁ h₃)

end CategoryTheory.DerivedCategory.IsMPseudoCoherent

namespace CategoryTheory.DerivedCategory.IsPseudoCoherent

variable {R : Type u} [Ring R]

/-- Lemma 15.65.6: pseudo-coherence is equivalent to `m`-pseudo-coherence in every degree. -/
@[stacks 064V "pseudo-coherence detected degreewise"]
theorem iff_forall_isMPseudoCoherent
    (K : DerivedCategory (ModuleCat R)) :
    K.IsPseudoCoherent ↔ ∀ m : ℤ, K.IsMPseudoCoherent m := sorry

/-- Pseudo-coherent derived module objects form a triangulated object property. -/
@[stacks 064V "triangulated pseudo-coherent objects"]
instance isTriangulated :
    ObjectProperty.IsTriangulated
      (fun K : DerivedCategory (ModuleCat R) ↦ K.IsPseudoCoherent) where
  exists_zero := by
    refine ⟨0, Limits.isZero_zero _, ?_⟩
    rw [iff_forall_isMPseudoCoherent]
    intro m
    let E : CochainComplex (ModuleCat R) ℤ := HomologicalComplex.zero
    have hE : E.IsTermwiseFiniteFree := by
      refine ⟨fun i ↦ ?_⟩
      change Module.Free R (0 : ModuleCat R) ∧ Module.Finite R (0 : ModuleCat R)
      haveI := ModuleCat.subsingleton_of_isZero
        (Limits.isZero_zero (ModuleCat R))
      constructor
      · exact Module.Free.of_subsingleton R _
      · exact Module.Finite.of_finite
    let e : DerivedCategory.Q.obj E ≅ (0 : DerivedCategory (ModuleCat R)) :=
      (DerivedCategory.Q.map_isZero HomologicalComplex.isZero_zero).iso
        (Limits.isZero_zero _)
    refine ⟨E, ⟨0, 0, ?_, ?_⟩, hE, e.hom, ?_, ?_⟩
    · exact (E.isStrictlyGE_iff 0).2 (fun i hi ↦ Limits.isZero_zero _)
    · exact (E.isStrictlyLE_iff 0).2 (fun i hi ↦ Limits.isZero_zero _)
    · intro i hi
      infer_instance
    · infer_instance
  isStableUnderShiftBy n := ⟨by
    intro K hK
    change IsPseudoCoherent (K⟦n⟧)
    rw [iff_forall_isMPseudoCoherent] at hK ⊢
    intro m
    simpa using (IsMPseudoCoherent.shift_iff K n (m + n)).2 (hK (m + n))⟩
  ext₂' T hT h₁ h₃ :=
    ObjectProperty.le_isoClosure _ _
      ((iff_forall_isMPseudoCoherent _).2
        (fun m ↦ IsMPseudoCoherent.obj₂ T hT
          ((iff_forall_isMPseudoCoherent _).mp h₁ m)
          ((iff_forall_isMPseudoCoherent _).mp h₃ m)))

/-- Lemma 15.65.6 (1): the third vertex of a distinguished triangle is pseudo-coherent when the
first two vertices are. -/
@[stacks 064V "(1), third vertex"]
theorem obj₃
    (T : Triangle (DerivedCategory (ModuleCat R))) (hT : T ∈ distTriang _)
    (h₁ : T.obj₁.IsPseudoCoherent) (h₂ : T.obj₂.IsPseudoCoherent) :
    T.obj₃.IsPseudoCoherent := by
  rw [iff_forall_isMPseudoCoherent] at h₁ h₂ ⊢
  intro m
  exact IsMPseudoCoherent.obj₃ T hT (h₁ (m + 1)) (h₂ m)

/-- Lemma 15.65.6 (2): the middle vertex of a distinguished triangle is pseudo-coherent when the
first and third vertices are. -/
@[stacks 064V "(2), middle vertex"]
theorem obj₂
    (T : Triangle (DerivedCategory (ModuleCat R))) (hT : T ∈ distTriang _)
    (h₁ : T.obj₁.IsPseudoCoherent) (h₃ : T.obj₃.IsPseudoCoherent) :
    T.obj₂.IsPseudoCoherent := by
  rw [iff_forall_isMPseudoCoherent] at h₁ h₃ ⊢
  intro m
  exact IsMPseudoCoherent.obj₂ T hT (h₁ m) (h₃ m)

/-- Lemma 15.65.6 (3): the first vertex of a distinguished triangle is pseudo-coherent when the
middle and third vertices are. -/
@[stacks 064V "(3), first vertex"]
theorem obj₁
    (T : Triangle (DerivedCategory (ModuleCat R))) (hT : T ∈ distTriang _)
    (h₂ : T.obj₂.IsPseudoCoherent) (h₃ : T.obj₃.IsPseudoCoherent) :
    T.obj₁.IsPseudoCoherent := by
  rw [iff_forall_isMPseudoCoherent] at h₂ h₃ ⊢
  intro m
  simpa using IsMPseudoCoherent.obj₁ (m := m - 1) T hT
    (by simpa using h₂ m) (h₃ (m - 1))

end CategoryTheory.DerivedCategory.IsPseudoCoherent

namespace CategoryTheory.CochainComplex

open HomologicalComplex Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [Ring R]

/-- A morphism with K-projective source has an actual chain-map representative.
The representative is used only inside existence proofs, via the proved bijection on
homotopy classes. -/
theorem exists_hom_of_isKProjective (K L : CochainComplex (ModuleCat R) ℤ)
    [K.IsKProjective] (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let e := DerivedCategory.quotientCompQhIso (ModuleCat R)
  obtain ⟨g, hg⟩ := (_root_.CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective
      (e.hom.app K ≫ f ≫ e.inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  apply (cancel_epi (e.hom.app K)).mp
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality, hg]
  simp [e]

/-- Above a surjective comparison bound, the actual mapping cone is acyclic. -/
theorem mappingCone_isZero_homology {F M : CochainComplex (ModuleCat R) ℤ}
    (α : F ⟶ M) (n : ℤ)
    (hiso : ∀ i : ℤ, n < i → QuasiIsoAt α i)
    (hepi : Epi (homologyMap α n)) (i : ℤ) (hi : n ≤ i) :
    IsZero ((_root_.CochainComplex.mappingCone α).homology i) := by
  let T := _root_.CochainComplex.mappingCone.triangle α
  have hT := DerivedCategory.mappingCone_triangle_distinguished α
  haveI : Epi (homologyMap α i) := by
    by_cases h : i = n
    · subst i
      exact hepi
    · letI := hiso i (by omega)
      infer_instance
  letI := hiso (i + 1) (by omega)
  have hf := ( _root_.CochainComplex.homologyMap_exact₂_of_distTriang T hT i).epi_f_iff.mp
    (inferInstance : Epi (homologyMap α i))
  have hg := (_root_.CochainComplex.homologyMap_exact₁_of_distTriang T hT i (i + 1)).mono_g_iff.mp
    (inferInstance : Mono (homologyMap α (i + 1)))
  exact (_root_.CochainComplex.homologyMap_exact₃_of_distTriang T hT i (i + 1)).isZero_X₂ hf hg

namespace IsPseudoCoherent

/-- The cone of a map from a bounded-above finite-free complex to a pseudo-coherent
complex is pseudo-coherent.  All model choices come from the supplied pseudo-coherence
witness and the proved K-projective lifting property. -/
theorem mappingCone_of_boundedAbove_finiteFree
    {F M : CochainComplex (ModuleCat R) ℤ} (α : F ⟶ M)
    (b : ℤ) [F.IsStrictlyLE b] (hF : F.IsTermwiseFiniteFree)
    (hM : M.IsPseudoCoherent) :
    (_root_.CochainComplex.mappingCone α).IsPseudoCoherent := by
  letI := hF
  letI : ∀ i : ℤ, Projective (F.X i) := fun i => hF.projective i
  letI := _root_.CochainComplex.isKProjective_of_projective F b
  obtain ⟨E, ⟨c, hc⟩, hE, e, he⟩ := hM
  letI := hc
  letI := hE
  letI : ∀ i : ℤ, Projective (E.X i) := fun i => hE.projective i
  letI := _root_.CochainComplex.isKProjective_of_projective E c
  obtain ⟨q, hq⟩ := exists_hom_of_isKProjective E M e
  haveI : IsIso (DerivedCategory.Q.map q) := hq.symm ▸ he
  obtain ⟨g, hg⟩ := exists_hom_of_isKProjective F E
    (DerivedCategory.Q.map α ≫ inv (DerivedCategory.Q.map q))
  have heq : DerivedCategory.Q.map (g ≫ q) = DerivedCategory.Q.map (𝟙 F ≫ α) := by
    simp [Functor.map_comp, hg]
  have heqh : (HomotopyCategory.quotient _ _).map (g ≫ q) =
      (HomotopyCategory.quotient _ _).map (𝟙 F ≫ α) := by
    apply (_root_.CochainComplex.IsKProjective.Qh_map_bijective F
      ((HomotopyCategory.quotient _ _).obj M)).injective
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat R)).hom.app M)).mp
    rw [DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality, heq]
  let H := HomotopyCategory.homotopyOfEq (g ≫ q) (𝟙 F ≫ α) heqh
  let t := DerivedCategory.Qh.mapTriangle.map
    (_root_.CochainComplex.mappingCone.trianglehMapOfHomotopy H)
  haveI : IsIso t.hom₁ := by dsimp [t]; infer_instance
  haveI : IsIso t.hom₂ := by
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R)) q).mpr
      inferInstance
  haveI : IsIso t.hom₃ := isIso₃_of_isIso₁₂ t
    (Functor.map_distinguished _ _ (HomotopyCategory.mappingCone_triangleh_distinguished g))
    (Functor.map_distinguished _ _ (HomotopyCategory.mappingCone_triangleh_distinguished α))
    inferInstance inferInstance
  haveI : IsIso (DerivedCategory.Q.map (_root_.CochainComplex.mappingCone.mapOfHomotopy H)) := by
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R)) _).mp
      (inferInstance : IsIso t.hom₃)
  refine ⟨_root_.CochainComplex.mappingCone g, ⟨max b c, ?_⟩, ?_,
    DerivedCategory.Q.map (_root_.CochainComplex.mappingCone.mapOfHomotopy H), inferInstance⟩
  · rw [_root_.CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact (_root_.CochainComplex.mappingCone.isZero_X_iff g i).mpr
      ⟨F.isZero_of_isStrictlyLE b (i + 1) (by omega),
        E.isZero_of_isStrictlyLE c i (by omega)⟩
  · refine ⟨fun i => ?_⟩
    let e := (homotopyCofiber.XIsoBiprod g i (i + 1) rfl ≪≫
      ModuleCat.biprodIsoProd (F.X (i + 1)) (E.X i)).toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end IsPseudoCoherent

end CategoryTheory.CochainComplex
