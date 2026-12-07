module

public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

universe u v w

namespace Module

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
variable {N : Type w} [AddCommGroup N] [Module A N]

/-- The support of an element of a module, defined by the zero locus of its annihilator. -/
def elementSupport (A : Type u) [CommRing A] {M : Type v}
    [AddCommGroup M] [Module A M] (m : M) : Set (PrimeSpectrum A) :=
  PrimeSpectrum.zeroLocus ((A ∙ m : Submodule A M).annihilator)

/-- The element support of the zero element is empty. -/
theorem elementSupport_zero : elementSupport A (0 : M) = ∅ := by
  simp [elementSupport, Submodule.annihilator_bot]

/-- The support of a sum is contained in the union of the two element supports. -/
theorem elementSupport_add_subset (m n : M) :
    elementSupport A (m + n) ⊆ elementSupport A m ∪ elementSupport A n := by
  rw [elementSupport, elementSupport, elementSupport, ← PrimeSpectrum.zeroLocus_inf]
  apply PrimeSpectrum.zeroLocus_anti_mono_ideal
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton]
  rcases hr with ⟨hm, hn⟩
  rw [smul_add, (Submodule.mem_annihilator_span_singleton _ _).mp hm,
    (Submodule.mem_annihilator_span_singleton _ _).mp hn, add_zero]

/-- Scalar multiplication cannot enlarge element support. -/
theorem elementSupport_smul_subset (a : A) (m : M) :
    elementSupport A (a • m) ⊆ elementSupport A m := by
  apply PrimeSpectrum.zeroLocus_anti_mono_ideal
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
  rw [smul_comm, hr, smul_zero]

/-- Element support agrees with the module support of the cyclic submodule. -/
theorem elementSupport_eq_support_span (m : M) :
    elementSupport A m = support A (A ∙ m : Submodule A M) := by
  letI := Module.Finite.span_of_finite (R := A) (Set.finite_singleton m)
  exact (support_eq_zeroLocus (R := A) (M := (A ∙ m : Submodule A M))).symm

/-- The support of a module is the union of the supports of all its elements. -/
theorem support_eq_iUnion_elementSupport :
    support A M = ⋃ m : M, elementSupport A m := by
  ext p
  simp only [Set.mem_iUnion, elementSupport, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe]
  exact mem_support_iff_exists_annihilator (R := A) (M := M) (p := p)

/-- A linear map cannot enlarge the support of an element. -/
theorem elementSupport_map_subset (f : M →ₗ[A] N) (m : M) :
    elementSupport A (f m) ⊆ elementSupport A m := by
  apply PrimeSpectrum.zeroLocus_anti_mono_ideal
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
  rw [← f.map_smul, hr, f.map_zero]

/-- The support of each element is contained in the support of its module. -/
theorem elementSupport_subset_support (m : M) : elementSupport A m ⊆ support A M := by
  intro p hp
  exact mem_support_iff_exists_annihilator.mpr ⟨m, hp⟩

/-- An injective linear map preserves the support of each element. -/
theorem elementSupport_map_eq_of_injective (f : M →ₗ[A] N) (hf : Function.Injective f)
    (m : M) : elementSupport A (f m) = elementSupport A m := by
  apply Set.Subset.antisymm (elementSupport_map_subset f m)
  apply PrimeSpectrum.zeroLocus_anti_mono_ideal
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
  apply hf
  simpa only [f.map_smul, f.map_zero] using hr

/-- Zero has element support contained in every prescribed subset. -/
theorem sectionsWithSupport_zero_mem (T : Set (PrimeSpectrum A)) :
    elementSupport A (0 : M) ⊆ T := by
  rw [elementSupport_zero]
  exact Set.empty_subset T

/-- The sum of two elements supported in `T` is supported in `T`. -/
theorem sectionsWithSupport_add_mem (T : Set (PrimeSpectrum A)) {m n : M}
    (hm : elementSupport A m ⊆ T) (hn : elementSupport A n ⊆ T) :
    elementSupport A (m + n) ⊆ T :=
  (elementSupport_add_subset m n).trans (Set.union_subset hm hn)

/-- A scalar multiple of an element supported in `T` is supported in `T`. -/
theorem sectionsWithSupport_smul_mem (T : Set (PrimeSpectrum A))
    (a : A) {m : M} (hm : elementSupport A m ⊆ T) :
    elementSupport A (a • m) ⊆ T :=
  (elementSupport_smul_subset a m).trans hm

/-- The submodule of elements whose support is contained in `T`. -/
def sectionsWithSupport (T : Set (PrimeSpectrum A)) (M : Type v)
    [AddCommGroup M] [Module A M] : Submodule A M where
  carrier := {m | elementSupport A m ⊆ T}
  zero_mem' := sectionsWithSupport_zero_mem T
  add_mem' := sectionsWithSupport_add_mem T
  smul_mem' := sectionsWithSupport_smul_mem T

/-- Membership in `sectionsWithSupport T M` is the elementwise support condition. -/
theorem mem_sectionsWithSupport_iff (T : Set (PrimeSpectrum A)) (m : M) :
    m ∈ sectionsWithSupport T M ↔ elementSupport A m ⊆ T := Iff.rfl

/-- For a Noetherian ring and specialization-stable `T`, all sections are supported in `T`
if and only if the module support is contained in `T`. -/
theorem sectionsWithSupport_eq_top_iff_support_subset [IsNoetherianRing A]
    (T : Set (PrimeSpectrum A)) (hT : StableUnderSpecialization T)
    (M : Type v) [AddCommGroup M] [Module A M] :
    sectionsWithSupport T M = ⊤ ↔ support A M ⊆ T := by
  constructor
  · intro h
    rw [support_eq_iUnion_elementSupport]
    apply Set.iUnion_subset
    intro m
    exact (mem_sectionsWithSupport_iff T m).mp (h ▸ Submodule.mem_top)
  · intro h
    apply top_unique
    intro m _
    exact (elementSupport_subset_support m).trans h

/-- A linear map carries sections supported in `T` to sections supported in `T`. -/
theorem sectionsWithSupport_map_le (T : Set (PrimeSpectrum A)) (f : M →ₗ[A] N) :
    Submodule.map f (sectionsWithSupport T M) ≤ sectionsWithSupport T N := by
  rintro _ ⟨m, hm, rfl⟩
  exact (elementSupport_map_subset f m).trans hm

/-- The supported-section submodule has support contained in the prescribed set. -/
theorem support_sectionsWithSupport_subset (T : Set (PrimeSpectrum A))
    (M : Type v) [AddCommGroup M] [Module A M] :
    support A (sectionsWithSupport T M) ⊆ T := by
  rw [support_eq_iUnion_elementSupport]
  apply Set.iUnion_subset
  intro m
  rw [← elementSupport_map_eq_of_injective (sectionsWithSupport T M).subtype
    Subtype.val_injective m]
  exact m.property

/-- Only the intersection of a prescribed support with the module support affects its
supported sections. -/
theorem sectionsWithSupport_eq_of_inter_support_eq (T T' : Set (PrimeSpectrum A))
    (h : T ∩ support A M = T' ∩ support A M) :
    sectionsWithSupport T M = sectionsWithSupport T' M := by
  ext m
  change (elementSupport A m ⊆ T) ↔ (elementSupport A m ⊆ T')
  constructor
  · intro hm p hp
    have hmem : p ∈ T ∩ support A M := ⟨hm hp, elementSupport_subset_support m hp⟩
    rw [h] at hmem
    exact hmem.1
  · intro hm p hp
    have hmem : p ∈ T' ∩ support A M := ⟨hm hp, elementSupport_subset_support m hp⟩
    rw [← h] at hmem
    exact hmem.1

/-- The comparison between supported sections for supports agreeing on the module support
is the identity on underlying elements in both directions. -/
def sectionsWithSupportInterSupportEquiv (T T' : Set (PrimeSpectrum A))
    (h : T ∩ support A M = T' ∩ support A M) :
    sectionsWithSupport T M ≃ₗ[A] sectionsWithSupport T' M where
  toFun m := ⟨m, by
    rw [← sectionsWithSupport_eq_of_inter_support_eq T T' h]
    exact m.property⟩
  invFun m := ⟨m, by
    rw [sectionsWithSupport_eq_of_inter_support_eq T T' h]
    exact m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sectionsWithSupportInterSupportEquiv_apply_coe (T T' : Set (PrimeSpectrum A))
    (h : T ∩ support A M = T' ∩ support A M) (m : sectionsWithSupport T M) :
    (sectionsWithSupportInterSupportEquiv T T' h m : M) = m := rfl

@[simp]
theorem sectionsWithSupportInterSupportEquiv_symm_apply_coe (T T' : Set (PrimeSpectrum A))
    (h : T ∩ support A M = T' ∩ support A M) (m : sectionsWithSupport T' M) :
    ((sectionsWithSupportInterSupportEquiv T T' h).symm m : M) = m := rfl

/-- The support of a direct sum is the union of the supports of its summands. -/
theorem support_directSum {I : Type w} (F : I → Type v)
    [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)] :
    support A (DirectSum I F) = ⋃ i, support A (F i) := by
  classical
  apply Set.Subset.antisymm
  · rw [support_eq_iUnion_elementSupport]
    apply Set.iUnion_subset
    intro z
    induction z using DirectSum.induction_on with
    | zero =>
        rw [elementSupport_zero]
        exact Set.empty_subset _
    | of i m =>
        exact (elementSupport_map_subset (DirectSum.lof A I F i) m).trans
          ((elementSupport_subset_support m).trans
            (Set.subset_iUnion (fun j => support A (F j)) i))
    | add x y hx hy =>
        exact (elementSupport_add_subset x y).trans (Set.union_subset hx hy)
  · apply Set.iUnion_subset
    intro i
    exact support_subset_of_injective (DirectSum.lof A I F i)
      (DirectSum.of_injective (β := F) i)

end Module
