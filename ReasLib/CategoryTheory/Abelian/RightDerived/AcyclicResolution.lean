module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactPrecomposition
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

@[expose] public section

/-!
# Comparison of acyclic augmented resolutions

A left exact additive functor identifies degree-zero cohomology of an exact
augmented nonnegative complex with the value on the augmented object. Thus a
comparison extending the identity induces an isomorphism in degree zero.
The degree-zero argument needs neither injective terms nor vanishing of higher
derived functors. For positive degrees we certify the existing explicit horseshoe,
use its homology sequence to propagate acyclicity through cycle sequences, and
apply this result to the mapping cone of a comparison. Consequently a left exact
functor preserves quasi-isomorphisms between bounded below complexes of acyclic
objects.
-/

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe vC vD uC uD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D]

/-- A comparison of exact augmented complexes extending the identity is an
isomorphism on degree-zero cohomology after any left exact additive functor. -/
theorem isIso_homologyMap_zero_of_exact_augmentations
    (S : C ⥤ D) [S.Additive] [PreservesFiniteLimits S]
    {M : C} {K L : CochainComplex C ℕ}
    (ιK : M ⟶ K.X 0) (ιL : M ⟶ L.X 0) [Mono ιK] [Mono ιL]
    (hK : ιK ≫ K.d 0 1 = 0) (hL : ιL ≫ L.d 0 1 = 0)
    (eK : (ShortComplex.mk ιK (K.d 0 1) hK).Exact)
    (eL : (ShortComplex.mk ιL (L.d 0 1) hL).Exact)
    (φ : K ⟶ L) (hφ : ιK ≫ φ.f 0 = ιL) :
    IsIso ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0).map
      ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) := by
  let K' := (S.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let L' := (S.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
  let φ' : K' ⟶ L' := (S.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hK' : S.map ιK ≫ K'.d 0 1 = 0 := by
    change S.map ιK ≫ S.map (K.d 0 1) = 0
    rw [← S.map_comp, hK, S.map_zero]
  have hL' : S.map ιL ≫ L'.d 0 1 = 0 := by
    change S.map ιL ≫ S.map (L.d 0 1) = 0
    rw [← S.map_comp, hL, S.map_zero]
  let a := K'.liftCycles (S.map ιK) 1 (by simp) hK'
  let b := L'.liftCycles (S.map ιL) 1 (by simp) hL'
  haveI : IsIso a := by
    dsimp [a]
    rw [CochainComplex.isIso_liftCycles_iff,
      ShortComplex.exact_and_mono_f_iff_f_is_kernel]
    exact ⟨KernelFork.mapIsLimit _ eK.fIsKernel S⟩
  haveI : IsIso b := by
    dsimp [b]
    rw [CochainComplex.isIso_liftCycles_iff,
      ShortComplex.exact_and_mono_f_iff_f_is_kernel]
    exact ⟨KernelFork.mapIsLimit _ eL.fIsKernel S⟩
  have hab : a ≫ HomologicalComplex.cyclesMap φ' 0 = b := by
    apply (cancel_mono (L'.iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    change a ≫ K'.iCycles 0 ≫ S.map (φ.f 0) = b ≫ L'.iCycles 0
    simp only [a, b, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i]
    exact (S.map_comp ιK (φ.f 0)).symm.trans (congrArg S.map hφ)
  haveI : IsIso (a ≫ HomologicalComplex.cyclesMap φ' 0) := by rw [hab]; infer_instance
  haveI : IsIso (HomologicalComplex.cyclesMap φ' 0) :=
    IsIso.of_isIso_comp_left a _
  haveI : IsIso (K'.homologyπ 0 ≫ HomologicalComplex.homologyMap φ' 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  change IsIso (HomologicalComplex.homologyMap φ' 0)
  exact IsIso.of_isIso_comp_left (K'.homologyπ 0) _

/-- A comparison of resolutions is a quasi-isomorphism as soon as its degree-zero
homology map is invertible. Positive degrees use only exactness of both complexes. -/
theorem quasiIso_of_exactAt_succ_of_isIso_homologyMap_zero
    {K L : CochainComplex C ℕ} (φ : K ⟶ L)
    (eK : ∀ n : ℕ, K.ExactAt (n + 1))
    (eL : ∀ n : ℕ, L.ExactAt (n + 1))
    (h₀ : IsIso (HomologicalComplex.homologyMap φ 0)) :
    QuasiIso φ := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => exact (quasiIsoAt_iff_isIso_homologyMap φ 0).2 h₀
  | succ n => exact (quasiIsoAt_iff_exactAt φ (n + 1) (eK n)).2 (eL n)

end CategoryTheory.Functor


namespace CategoryTheory.Functor.RightDerived.ResolutionConnecting

variable {C : Type*} [Category* C] [Abelian C]

/-- The initial part of the homology sequence is short exact when the first
complex has vanishing first cohomology. There is no incoming differential at zero. -/
theorem shortExact_homology_zero {T : ShortComplex (CochainComplex C ℕ)}
    (hT : T.ShortExact) (h₁ : IsZero (T.X₁.homology 1)) :
    (T.map (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0)).ShortExact := by
  haveI := hT.mono_f
  refine { exact := hT.homology_exact₂ 0, mono_f := ?_, epi_g := ?_ }
  · exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel T.f 0 (by simp)
  · exact (ShortComplex.exact_iff_epi _ (h₁.eq_of_tgt _ _)).1
      (hT.homology_exact₃ 0 1 rfl)

variable [HasInjectiveResolutions C] {T : ShortComplex C} (hT : T.ShortExact)

/-- The explicit horseshoe sequence is short exact before applying a functor. -/
theorem sequence_shortExact : (sequence hT).ShortExact := by
  exact mapped_shortExact hT (𝟭 C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual horseshoe augmentation is a quasi-isomorphism. Its zeroth
cohomology is identified by the short five lemma, and its positive degrees are
exact by the homology sequence of the degreewise split horseshoe. -/
theorem augmentationMap_quasiIso_proof : QuasiIso (augmentationMap hT) := by
  let U := T.map (CochainComplex.single₀ C)
  have hU : U.ShortExact := hT.map_of_exact _
  let α : U ⟶ sequence hT :=
    { τ₁ := (leftResolution (S := T)).ι
      τ₂ := augmentationMap hT
      τ₃ := (rightResolution (S := T)).ι
      comm₁₂ := by
        apply HomologicalComplex.from_single_hom_ext
        simpa [U, sequence, inclusion, augmentationMap] using (augmentation_left hT).symm
      comm₂₃ := by
        apply HomologicalComplex.from_single_hom_ext
        simpa [U, sequence, projection, augmentationMap] using augmentation_right hT }
  have h₀ : IsIso (HomologicalComplex.homologyMap (augmentationMap hT) 0) := by
    haveI : QuasiIso α.τ₁ := (leftResolution (S := T)).quasiIso
    haveI : QuasiIso α.τ₃ := (rightResolution (S := T)).quasiIso
    refine ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0).mapShortComplex.map α)
      (shortExact_homology_zero hU
        ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
          (CochainComplex.exactAt_succ_single_obj _ 0)))
      (shortExact_homology_zero (sequence_shortExact hT)
        ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
          ((leftResolution (S := T)).cocomplex_exactAt_succ 0))) ?_ ?_
    · change IsIso (HomologicalComplex.homologyMap (leftResolution (S := T)).ι 0)
      infer_instance
    · change IsIso (HomologicalComplex.homologyMap (rightResolution (S := T)).ι 0)
      infer_instance
  apply CategoryTheory.Functor.quasiIso_of_exactAt_succ_of_isIso_homologyMap_zero
  · intro n
    exact CochainComplex.exactAt_succ_single_obj _ n
  · intro n
    exact (sequence_shortExact hT).exactAt_X₂ (n + 1)
      ((leftResolution (S := T)).cocomplex_exactAt_succ n)
      ((rightResolution (S := T)).cocomplex_exactAt_succ n)
  · exact h₀

/-- The existing horseshoe data, now certified as an injective resolution.
No data are selected using the quasi-isomorphism certificate. -/
noncomputable def middleResolution : InjectiveResolution T.X₂ where
  cocomplex := middle hT
  injective := middle_injective hT
  ι := augmentationMap hT
  quasiIso := augmentationMap_quasiIso_proof hT

end CategoryTheory.Functor.RightDerived.ResolutionConnecting

namespace CategoryTheory.Functor

open RightDerived.ResolutionConnecting

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
  {T : ShortComplex C} (hT : T.ShortExact)

include hT

/-- In a short exact sequence, acyclicity passes from the first two objects to
the quotient. This uses the actual split horseshoe and its homology sequence. -/
theorem isZero_rightDerived_quotient
    (h₁ : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj T.X₁))
    (h₂ : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj T.X₂)) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj T.X₃) := by
  have hleft (q : ℕ) : IsZero
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (leftResolution (S := T)).cocomplex).homology (q + 1)) :=
    (h₁ q).of_iso ((leftResolution (S := T)).isoRightDerivedObj F (q + 1)).symm
  have hmiddle (q : ℕ) : IsZero
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (middle hT)).homology (q + 1)) :=
    (h₂ q).of_iso ((middleResolution hT).isoRightDerivedObj F (q + 1)).symm
  have hiso (q : ℕ) : IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (inclusion hT)) (q + 1)) :=
    (hleft q).isIso (hmiddle q) _
  have he : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (rightResolution (S := T)).cocomplex).ExactAt (n + 1) := by
    refine (mapped_shortExact hT F).exactAt_X₃ (n + 1) ?_ ?_
    · change Epi (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (inclusion hT)) (n + 1))
      haveI := hiso n
      infer_instance
    · intro j hj
      obtain rfl := (ComplexShape.up ℕ).next_eq' hj
      rw [CochainComplex.next]
      change Mono (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (inclusion hT)) (n + 1 + 1))
      haveI := hiso (n + 1)
      infer_instance
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 he).of_iso
    ((rightResolution (S := T)).isoRightDerivedObj F (n + 1))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A left exact functor preserves a short exact sequence as soon as the first
right derived object of its kernel vanishes. The comparison with the horseshoe
is the canonical degree-zero comparison, including both structure maps. -/
theorem shortExact_map_of_isZero_rightDerived_one [PreservesFiniteLimits F]
    (h₁ : IsZero ((F.rightDerived 1).obj T.X₁)) : (T.map F).ShortExact := by
  let A := leftResolution (S := T)
  let B := middleResolution hT
  let E := rightResolution (S := T)
  have hAB : A.ι.f 0 ≫ (inclusion hT).f 0 = T.f ≫ B.ι.f 0 := by
    simpa [A, B, middleResolution, augmentationMap, inclusion] using (augmentation_left hT).symm
  have hBE : B.ι.f 0 ≫ (projection hT).f 0 = T.g ≫ E.ι.f 0 := by
    simpa [B, E, middleResolution, augmentationMap, projection] using augmentation_right hT
  let V := (sequence hT).map (F.mapHomologicalComplex (ComplexShape.up ℕ))
  let H := V.map (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) 0)
  have hH : H.ShortExact := shortExact_homology_zero (mapped_shortExact hT F)
    (h₁.of_iso (A.isoRightDerivedObj F 1).symm)
  let a : F.obj T.X₁ ≅ H.X₁ :=
    asIso (F.toRightDerivedZero.app T.X₁) ≪≫ A.isoRightDerivedObj F 0
  let b : F.obj T.X₂ ≅ H.X₂ :=
    asIso (F.toRightDerivedZero.app T.X₂) ≪≫ B.isoRightDerivedObj F 0
  let e : F.obj T.X₃ ≅ H.X₃ :=
    asIso (F.toRightDerivedZero.app T.X₃) ≪≫ E.isoRightDerivedObj F 0
  let α : T.map F ≅ H := ShortComplex.isoMk a b e (by
      symm
      change F.map T.f ≫ (F.toRightDerivedZero.app T.X₂ ≫
          (B.isoRightDerivedObj F 0).hom) =
        (F.toRightDerivedZero.app T.X₁ ≫ (A.isoRightDerivedObj F 0).hom) ≫ _
      rw [← Category.assoc, F.toRightDerivedZero.naturality, Category.assoc,
        InjectiveResolution.isoRightDerivedObj_hom_naturality
          T.f A B (inclusion hT) hAB F 0]
      simp only [Category.assoc]
      rfl) (by
      symm
      change F.map T.g ≫ (F.toRightDerivedZero.app T.X₃ ≫
          (E.isoRightDerivedObj F 0).hom) =
        (F.toRightDerivedZero.app T.X₂ ≫ (B.isoRightDerivedObj F 0).hom) ≫ _
      rw [← Category.assoc, F.toRightDerivedZero.naturality, Category.assoc,
        InjectiveResolution.isoRightDerivedObj_hom_naturality
          T.g B E (projection hT) hBE F 0]
      simp only [Category.assoc]
      rfl)
  exact ShortComplex.shortExact_of_iso α.symm hH

end CategoryTheory.Functor



namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cycle sequence at adjacent indices is short exact when the
complex is exact at the latter index. -/
theorem shortExact_cycles_of_exactAt (K : HomologicalComplex C c)
    (i j : ι) (hij : c.Rel i j) (hK : K.ExactAt j) :
    (ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
      apply (cancel_mono (K.iCycles j)).1
      simp)).ShortExact := by
  haveI : Epi (K.toCycles i j) := by
    rw [Preadditive.epi_iff_cancel_zero]
    intro A g hg
    obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc'
      (K.homologyIsCokernel i j (c.prev_eq' hij)) g hg
    rw [← hk, hK.isZero_homology.eq_of_src k 0, comp_zero]
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  let α : ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
      apply (cancel_mono (K.iCycles j)).1
      simp) ⟶ ShortComplex.mk (K.iCycles i) (K.d i j) (by simp) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles j,
      comm₂₃ := by simp }
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i j (c.next_eq' hij))

end HomologicalComplex

namespace CategoryTheory.Functor

open RightDerived.ResolutionConnecting

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
  {T : ShortComplex C} (hT : T.ShortExact)

include hT

/-- Acyclic objects are closed under extensions. -/
theorem isZero_rightDerived_extension
    (h₁ : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj T.X₁))
    (h₃ : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj T.X₃)) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj T.X₂) := by
  have he := (mapped_shortExact hT F).exactAt_X₂ (n + 1)
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((h₁ n).of_iso ((leftResolution (S := T)).isoRightDerivedObj F (n + 1)).symm))
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((h₃ n).of_iso ((rightResolution (S := T)).isoRightDerivedObj F (n + 1)).symm))
  exact he.isZero_homology.of_iso ((middleResolution hT).isoRightDerivedObj F (n + 1))

omit hT

/-- A finite binary sum of acyclic objects is acyclic. -/
theorem isZero_rightDerived_biprod (A B : C)
    (hA : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj A))
    (hB : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj B)) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj (A ⊞ B)) := by
  let T := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd (by simp)
  have hT : T.ShortExact := ShortComplex.Splitting.shortExact
    { r := biprod.fst, s := biprod.inr, f_r := by simp [T], s_g := by simp [T],
      id := biprod.total }
  exact F.isZero_rightDerived_extension hT hA hB n

variable [PreservesFiniteLimits F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left exact functors preserve acyclicity of bounded below, termwise acyclic
integer-indexed complexes. The proof inducts through their cycle sequences. -/
theorem acyclic_map_of_boundedBelow_termwise_acyclic (K : CochainComplex C ℤ)
    (a : ℤ) [K.IsStrictlyGE a] (hK : K.Acyclic)
    (hacyclic : ∀ q : ℤ, ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (K.X q))) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have hcycles (i : ℤ) (n : ℕ) :
      IsZero ((F.rightDerived (n + 1)).obj (K.cycles i)) := by
    have hz (j : ℤ) (hj : j < a) : IsZero (K.cycles j) :=
      IsZero.of_mono (K.iCycles j) (K.isZero_of_isStrictlyGE a j hj)
    by_cases hi : i < a - 1
    · haveI := (hz i (by omega)).injective
      exact F.isZero_rightDerived_obj_injective_succ n _
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - (a - 1) by omega)
      have hiq : i = a - 1 + (q : ℤ) := by omega
      rw [hiq]
      clear hiq hq hi i
      induction q generalizing n with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        haveI := (hz (a - 1) (by omega)).injective
        exact F.isZero_rightDerived_obj_injective_succ n _
      | succ q ih =>
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, ← add_assoc] using
          F.isZero_rightDerived_quotient
            (K.shortExact_cycles_of_exactAt (a - 1 + (q : ℤ))
              (a - 1 + (q : ℤ) + 1) rfl (hK _)) ih (hacyclic _) n
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  intro i
  let U := ShortComplex.mk (K.iCycles i) (K.d i (i + 1)) (by simp)
  have hU : U.Exact := ShortComplex.exact_of_f_is_kernel _
    (K.cyclesIsKernel i (i + 1) (by simp))
  have hFU : (U.map F).Exact := hU.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have he : Epi (F.map (K.toCycles (i - 1) i)) :=
    (F.shortExact_map_of_isZero_rightDerived_one
      (K.shortExact_cycles_of_exactAt (i - 1) i (by dsimp; omega) (hK i))
      (hcycles (i - 1) 0)).epi_g
  rw [HomologicalComplex.exactAt_iff' L (i - 1) i (i + 1) (by simp) (by simp)]
  let α : L.sc' (i - 1) i (i + 1) ⟶ U.map F :=
    { τ₁ := F.map (K.toCycles (i - 1) i)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        symm
        change F.map (K.d (i - 1) i) ≫ 𝟙 _ =
          F.map (K.toCycles (i - 1) i) ≫ F.map (K.iCycles i)
        rw [← F.map_comp, K.toCycles_i, Category.comp_id] }
  haveI := he
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 hFU

end CategoryTheory.Functor

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

set_option backward.defeqAttrib.useBackward true in
/-- A cochain comparison is a quasi-isomorphism precisely when its cone is acyclic. -/
theorem acyclic_mappingCone_iff_quasiIso {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (mappingCone φ).Acyclic ↔ QuasiIso φ := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  change HomotopyCategory.subcategoryAcyclic C (mappingCone.triangleh φ).obj₃ ↔ QuasiIso φ
  rw [← (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)]
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).trans
    (HomologicalComplex.mem_quasiIso_iff φ)

end CochainComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An additive left exact functor preserves comparisons between bounded below
complexes of acyclic objects. No preservation of finite colimits is assumed. -/
theorem quasiIso_map_of_boundedBelow_termwise_acyclic
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (a : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE a] [QuasiIso φ]
    (hK : ∀ q : ℤ, ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (K.X q)))
    (hL : ∀ q : ℤ, ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (L.X q))) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let E := CochainComplex.mappingCone φ
  haveI : E.IsStrictlyGE (a - 1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    apply (CochainComplex.mappingCone.isZero_X_iff φ i).2
    exact ⟨K.isZero_of_isStrictlyGE a (i + 1) (by omega),
      L.isZero_of_isStrictlyGE a i (by omega)⟩
  have hE : E.Acyclic := (CochainComplex.acyclic_mappingCone_iff_quasiIso φ).2 inferInstance
  have hAE (q : ℤ) (n : ℕ) : IsZero ((F.rightDerived (n + 1)).obj (E.X q)) := by
    exact (F.isZero_rightDerived_biprod (K.X (q + 1)) (L.X q) (hK _) (hL _) n).of_iso
      ((F.rightDerived (n + 1)).mapIso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod φ q (q + 1) rfl))
  apply (CochainComplex.acyclic_mappingCone_iff_quasiIso _).1
  intro i
  exact (F.acyclic_map_of_boundedBelow_termwise_acyclic E (a - 1) hE hAE i).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open ComplexShape

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- Component of the canonical comparison between mapping and extension by zero.
Nonnegative degrees use the existing extension identifications; negative degrees
use the unique isomorphism between zero objects. -/
noncomputable def mapExtendUpNatIsoX (K : CochainComplex C ℕ) (i : ℤ) :
    ((F.mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat)).X i ≅
      (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat).X i :=
  if hi : 0 ≤ i then
    F.mapIso (K.extendXIso embeddingUpNat (Int.toNat_of_nonneg hi)) ≪≫
      (((F.mapHomologicalComplex (up ℕ)).obj K).extendXIso embeddingUpNat
        (Int.toNat_of_nonneg hi)).symm
  else
    (F.map_isZero (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 i (by omega))).iso
      (CochainComplex.isZero_of_isStrictlyGE
        (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat) 0 i (by omega))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Mapping a nonnegative complex commutes canonically with extension by zero. -/
noncomputable def mapExtendUpNatIso (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (up ℤ)).obj (K.extend embeddingUpNat) ≅
      ((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (F.mapExtendUpNatIsoX K) (by
    rintro i j rfl
    by_cases hi : 0 ≤ i
    · have hj : 0 ≤ i + 1 := by omega
      simp only [mapExtendUpNatIsoX, dif_pos hi, dif_pos hj, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom, Functor.mapHomologicalComplex_obj_d]
      rw [K.extend_d_eq embeddingUpNat (Int.toNat_of_nonneg hi) (Int.toNat_of_nonneg hj),
        HomologicalComplex.extend_d_eq _ embeddingUpNat
          (Int.toNat_of_nonneg hi) (Int.toNat_of_nonneg hj)]
      simp [Functor.map_comp, Category.assoc]
    · exact (F.map_isZero
        (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 i (by omega))).eq_of_src _ _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality anchors the extension comparison to the specified cochain map. -/
@[reassoc]
theorem mapExtendUpNatIso_naturality {K L : CochainComplex C ℕ} (φ : K ⟶ L) :
    (F.mapHomologicalComplex (up ℤ)).map (HomologicalComplex.extendMap φ embeddingUpNat) ≫
        (F.mapExtendUpNatIso L).hom =
      (F.mapExtendUpNatIso K).hom ≫ HomologicalComplex.extendMap
        ((F.mapHomologicalComplex (up ℕ)).map φ) embeddingUpNat := by
  ext i
  by_cases hi : 0 ≤ i
  · simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      mapExtendUpNatIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      mapExtendUpNatIsoX, dif_pos hi, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [HomologicalComplex.extendMap_f φ embeddingUpNat (Int.toNat_of_nonneg hi),
      HomologicalComplex.extendMap_f _ embeddingUpNat (Int.toNat_of_nonneg hi)]
    simp [Functor.map_comp, Category.assoc]
  · exact (F.map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 i (by omega))).eq_of_src _ _

variable [HasInjectiveResolutions C] [PreservesFiniteLimits F]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A left exact functor preserves a quasi-isomorphism of nonnegative complexes
whose terms have vanishing positive right derived functors. -/
theorem quasiIso_map_of_termwise_acyclic {K L : CochainComplex C ℕ}
    (φ : K ⟶ L) [QuasiIso φ]
    (hK : ∀ q n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (K.X q)))
    (hL : ∀ q n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (L.X q))) :
    QuasiIso ((F.mapHomologicalComplex (up ℕ)).map φ) := by
  have hExt (E : CochainComplex C ℕ)
      (hE : ∀ q n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (E.X q)))
      (i : ℤ) (n : ℕ) :
      IsZero ((F.rightDerived (n + 1)).obj ((E.extend embeddingUpNat).X i)) := by
    by_cases hi : 0 ≤ i
    · exact (hE i.toNat n).of_iso ((F.rightDerived (n + 1)).mapIso
        (E.extendXIso embeddingUpNat (Int.toNat_of_nonneg hi)))
    · haveI := (CochainComplex.isZero_of_isStrictlyGE (E.extend embeddingUpNat) 0 i (by omega)).injective
      exact F.isZero_rightDerived_obj_injective_succ n _
  haveI := F.quasiIso_map_of_boundedBelow_termwise_acyclic
    (HomologicalComplex.extendMap φ embeddingUpNat) 0 (hExt K hK) (hExt L hL)
  have ht : QuasiIso (HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (up ℕ)).map φ) embeddingUpNat) :=
    quasiIso_of_arrow_mk_iso
      ((F.mapHomologicalComplex (up ℤ)).map (HomologicalComplex.extendMap φ embeddingUpNat))
      (HomologicalComplex.extendMap ((F.mapHomologicalComplex (up ℕ)).map φ) embeddingUpNat)
      (Arrow.isoMk (F.mapExtendUpNatIso K) (F.mapExtendUpNatIso L)
        (F.mapExtendUpNatIso_naturality φ).symm)
  exact (HomologicalComplex.quasiIso_extendMap_iff
    ((F.mapHomologicalComplex (up ℕ)).map φ) embeddingUpNat).1 ht

end CategoryTheory.Functor
