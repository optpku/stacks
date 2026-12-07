module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Integral
public import ReasLib.RingTheory.KrullDimension.QuasiFinite
public import ReasLib.RingTheory.KrullDimension.Relative.Transport

@[expose] public section

/-!
# Relative dimension and quasi-finite polynomial charts

This leaf records the reusable bridge from relative dimension to quasi-finite
polynomial presentations. It also exposes the pointwise and whole-fiber
dimension bounds supplied by a quasi-finite polynomial algebra structure.

@stack 00QE
@stack 00QG
-/

noncomputable section

universe u v

namespace Algebra.QuasiFinite

variable {R : Type u} [CommRing R]

private theorem strictMono_comap
    {A : Type v} [CommRing A] [Algebra R A] [Algebra.QuasiFinite R A] :
    StrictMono (PrimeSpectrum.comap (algebraMap R A)) := by
  intro a b hab
  refine lt_of_le_of_ne (Ideal.comap_mono hab.le) ?_
  intro heq
  have hEq := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R)
    a.asIdeal b.asIdeal hab.le (congrArg PrimeSpectrum.asIdeal heq)
  exact hab.ne (PrimeSpectrum.ext hEq)

/-- A quasi-finite algebra over an `m`-variable polynomial algebra over `R` has fibers over `R`
of Krull dimension at most `m`. -/
@[stacks 00QG "fiber dimension bound for a quasi-finite polynomial algebra"]
theorem fiberKrullDim_le_of_mvPolynomial
    {A : Type v} [CommRing A] [Algebra R A] {m : ℕ}
    [Algebra (MvPolynomial (Fin m) R) A]
    [IsScalarTower R (MvPolynomial (Fin m) R) A]
    [Algebra.FiniteType R A] [Algebra.QuasiFinite (MvPolynomial (Fin m) R) A]
    (p : PrimeSpectrum R) :
    ringKrullDim (p.asIdeal.Fiber A) ≤ (m : WithBot ℕ∞) := by
  let P := MvPolynomial (Fin m) R
  have hcomm (q : PrimeSpectrum A) :
      PrimeSpectrum.comap (algebraMap R P) (PrimeSpectrum.comap (algebraMap P A) q) =
        PrimeSpectrum.comap (algebraMap R A) q := by
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq R P A]
  let F : (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p}) →
      (PrimeSpectrum.comap (algebraMap R P) ⁻¹' {p}) :=
    fun q ↦ ⟨PrimeSpectrum.comap (algebraMap P A) q.val, (hcomm q.val).trans q.property⟩
  have hstrict : StrictMono F := fun _ _ h ↦ strictMono_comap h
  have hdim := Order.krullDim_le_of_strictMono F hstrict
  rw [Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R A p),
    Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R P p)] at hdim
  calc
    ringKrullDim (p.asIdeal.Fiber A) ≤ ringKrullDim (p.asIdeal.Fiber P) := hdim
    _ = ringKrullDim (MvPolynomial (Fin m) p.asIdeal.ResidueField) :=
      ringKrullDim_eq_of_ringEquiv
        (MvPolynomial.algebraTensorAlgEquiv R p.asIdeal.ResidueField).toRingEquiv
    _ = (m : WithBot ℕ∞) := by simp

/-- A quasi-finite algebra over an `m`-variable polynomial algebra over `R` has relative
dimension at most `m` at every target prime. -/
@[stacks 00QG "relative dimension bound for a quasi-finite polynomial algebra"]
theorem relativeDimensionAt_le_of_mvPolynomial
    {A : Type v} [CommRing A] [Algebra R A] {m : ℕ}
    [Algebra (MvPolynomial (Fin m) R) A]
    [IsScalarTower R (MvPolynomial (Fin m) R) A]
    [Algebra.FiniteType R A] [Algebra.QuasiFinite (MvPolynomial (Fin m) R) A]
    (q : PrimeSpectrum A) :
    relativeDimensionAt R A q ≤ (m : WithBot ℕ∞) := by
  apply le_trans (b := ringKrullDim ((q.asIdeal.under R).Fiber A))
  · unfold relativeDimensionAt relativeDimensionAtWith topologicalKrullDimAt
    refine (iInf_le _ (⊤ : TopologicalSpace.OpenNhdsOf (fiberPrimeAt R A q))).trans ?_
    exact (topologicalKrullDim_subspace_le _ _).trans_eq
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  · exact fiberKrullDim_le_of_mvPolynomial (PrimeSpectrum.comap (algebraMap R A) q)

/-- A finite-type algebra over a field which is quasi-finite over an `m`-variable polynomial
algebra has Krull dimension at most `m`. -/
@[stacks 00QG "global dimension bound over a field"]
theorem ringKrullDim_le_of_mvPolynomial
    {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {m : ℕ}
    [Algebra (MvPolynomial (Fin m) k) A]
    [IsScalarTower k (MvPolynomial (Fin m) k) A]
    [Algebra.FiniteType k A] [Algebra.QuasiFinite (MvPolynomial (Fin m) k) A] :
    ringKrullDim A ≤ (m : WithBot ℕ∞) := by
  calc
    ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin m) k) :=
      Order.krullDim_le_of_strictMono _ strictMono_comap
    _ = (m : WithBot ℕ∞) := by simp

end Algebra.QuasiFinite

namespace RelativeDimensionAt

open TensorProduct

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- A finite local relative dimension is realized as an upper bound on the whole selected
fiber after a principal localization. The principal-open element is obtained from an actual
open neighborhood in the residue-field fiber; no polynomial chart is assumed. -/
theorem exists_principal_fiberKrullDim_le
    (n : ℕ) (q : PrimeSpectrum S)
    (hq : relativeDimensionAt R S q = (n : WithBot ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      ringKrullDim ((q.asIdeal.under R).Fiber (Localization.Away g)) ≤
        (n : WithBot ℕ∞) := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let x : PrimeSpectrum (p.asIdeal.Fiber S) := fiberPrimeAt R S q
  obtain ⟨U, hU⟩ := exists_openNhdsOf_topologicalKrullDimAt_eq x
  have hdim : topologicalKrullDim U = (n : WithBot ℕ∞) := hU.symm.trans hq
  let e := PrimeSpectrum.preimageHomeomorphFiber R S p
  let j : PrimeSpectrum (p.asIdeal.Fiber S) → PrimeSpectrum S :=
    PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S).toRingHom
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  obtain ⟨V, hV, hVU⟩ := hj.isInducing.isOpen_iff.mp U.isOpen
  have hqV : q ∈ V := by
    rw [← PrimeSpectrum.fiberPrimeAt_comap_eq R S q]
    change x ∈ j ⁻¹' V
    rw [hVU]
    exact U.mem
  obtain ⟨_, ⟨g, rfl⟩, hg, hgV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqV hV
  refine ⟨g, hg, ?_⟩
  let ψ : p.asIdeal.Fiber S →ₐ[p.asIdeal.ResidueField]
      p.asIdeal.Fiber (Localization.Away g) :=
    Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom R S _)
  let eg := PrimeSpectrum.preimageHomeomorphFiber R (Localization.Away g) p
  let jg : PrimeSpectrum (p.asIdeal.Fiber (Localization.Away g)) →
      PrimeSpectrum (Localization.Away g) :=
    PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : Localization.Away g →ₐ[R]
        p.asIdeal.Fiber (Localization.Away g)).toRingHom
  have hjg : Topology.IsEmbedding jg :=
    Topology.IsEmbedding.subtypeVal.comp eg.symm.isEmbedding
  let l := PrimeSpectrum.comap (algebraMap S (Localization.Away g))
  have hl : Topology.IsOpenEmbedding l :=
    PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away g) g
  have hψ : ψ.toRingHom.comp
      (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S).toRingHom =
      (Algebra.TensorProduct.includeRight : Localization.Away g →ₐ[R]
        p.asIdeal.Fiber (Localization.Away g)).toRingHom.comp
        (algebraMap S (Localization.Away g)) := by
    ext s
    simp [ψ]
  have hcomm (y : PrimeSpectrum (p.asIdeal.Fiber (Localization.Away g))) :
      j (PrimeSpectrum.comap ψ.toRingHom y) = l (jg y) := by
    change PrimeSpectrum.comap _ (PrimeSpectrum.comap _ y) =
      PrimeSpectrum.comap _ (PrimeSpectrum.comap _ y)
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun h : S →+* p.asIdeal.Fiber (Localization.Away g) ↦
      PrimeSpectrum.comap h y) hψ
  have hcomp : j ∘ PrimeSpectrum.comap ψ.toRingHom = l ∘ jg := funext hcomm
  have hemb : Topology.IsEmbedding (PrimeSpectrum.comap ψ.toRingHom) :=
    .of_comp (PrimeSpectrum.continuous_comap _) hj.continuous
      (hcomp ▸ hl.isEmbedding.comp hjg)
  have hmem (y : PrimeSpectrum (p.asIdeal.Fiber (Localization.Away g))) :
      PrimeSpectrum.comap ψ.toRingHom y ∈ U := by
    change PrimeSpectrum.comap ψ.toRingHom y ∈
      (U : Set (PrimeSpectrum (p.asIdeal.Fiber S)))
    rw [← hVU]
    change j (PrimeSpectrum.comap ψ.toRingHom y) ∈ V
    rw [hcomm]
    apply hgV
    change l (jg y) ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
    exact Set.mem_range_self (jg y)
  let F : PrimeSpectrum (p.asIdeal.Fiber (Localization.Away g)) → U :=
    fun y ↦ ⟨PrimeSpectrum.comap ψ.toRingHom y, hmem y⟩
  have hF : Topology.IsEmbedding F :=
    .of_comp ((PrimeSpectrum.continuous_comap _).subtype_mk _) continuous_subtype_val hemb
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hF.isInducing.topologicalKrullDim_le.trans_eq hdim


/-- A finite injective polynomial map to a residue-field fiber can be given coordinates lifted from the
original algebra. Each coordinate is rescaled by a nonzero element of the residue field; the
diagonal rescaling has an explicit inverse, so finiteness is preserved. -/
theorem exists_finite_fiber_coordinates
    (p : PrimeSpectrum R) {m : ℕ}
    (φ : MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
      p.asIdeal.Fiber S) (hφinj : Function.Injective φ) (hφ : φ.Finite) :
    ∃ y : Fin m → S,
      Function.Injective (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S) ∧
      (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S).Finite := by
  classical
  choose r hr y hy using fun i : Fin m ↦
    Ideal.Fiber.exists_smul_eq_one_tmul p.asIdeal (φ (MvPolynomial.X i))
  let a (i : Fin m) := algebraMap R p.asIdeal.ResidueField (r i)
  have ha (i : Fin m) : a i ≠ 0 :=
    fun h ↦ hr i (Ideal.algebraMap_residueField_eq_zero.mp h)
  let δ : MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
      MvPolynomial (Fin m) p.asIdeal.ResidueField :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (a i) * MvPolynomial.X i
  let δ' : MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
      MvPolynomial (Fin m) p.asIdeal.ResidueField :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C ((a i)⁻¹) * MvPolynomial.X i
  have hδ : δ.comp δ' = AlgHom.id _ _ := by
    ext i
    simp [δ, δ', ha]
  have hδ' : δ'.comp δ = AlgHom.id _ _ := by
    ext i
    simp [δ, δ', ha]
  have hδinj : Function.Injective δ := by
    intro f g h
    have h' := congrArg δ' h
    simpa only [← AlgHom.comp_apply, hδ', AlgHom.id_apply] using h'
  have hδsurj : Function.Surjective δ := by
    intro f
    exact ⟨δ' f, DFunLike.congr_fun hδ f⟩
  have hmap :
      (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S) = φ.comp δ := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, δ, map_mul]
    simpa [a, Algebra.smul_def, IsScalarTower.algebraMap_apply] using (hy i).symm
  refine ⟨y, ?_⟩
  rw [hmap]
  exact ⟨hφinj.comp hδinj, hφ.comp (AlgHom.Finite.of_surjective δ hδsurj)⟩

/-- Noether normalization of a nonzero residue-field fiber can be chosen with every coordinate
lifted from the original algebra. The number of coordinates is retained, together with the
injectivity and finiteness needed to compute it from the dimension of the fiber. -/
theorem exists_injective_finite_fiber_coordinates
    [Algebra.FiniteType R S] (p : PrimeSpectrum R) [Nontrivial (p.asIdeal.Fiber S)] :
    ∃ m : ℕ, ∃ y : Fin m → S,
      Function.Injective (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S) ∧
      (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S).Finite := by
  obtain ⟨m, φ, hinj, hfinite⟩ :=
    exists_finite_inj_algHom_of_fg p.asIdeal.ResidueField (p.asIdeal.Fiber S)
  obtain ⟨y, hy⟩ := exists_finite_fiber_coordinates p φ hinj hfinite
  exact ⟨m, y, hy⟩

/-- Normalization supplies exactly as many lifted coordinates as the dimension of a
nonzero fiber. The coordinate count follows from the injective integral dimension theorem. -/
theorem exists_finite_fiber_coordinates_of_ringKrullDim
    [Algebra.FiniteType R S] (p : PrimeSpectrum R) [Nontrivial (p.asIdeal.Fiber S)]
    (n : ℕ) (hdim : ringKrullDim (p.asIdeal.Fiber S) = (n : WithBot ℕ∞)) :
    ∃ y : Fin n → S,
      (MvPolynomial.aeval (fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)) :
          MvPolynomial (Fin n) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
            p.asIdeal.Fiber S).Finite := by
  obtain ⟨m, y, hinj, hfinite⟩ := exists_injective_finite_fiber_coordinates (S := S) p
  let φ : MvPolynomial (Fin m) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
      p.asIdeal.Fiber S := MvPolynomial.aeval fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)
  have hm : ringKrullDim (p.asIdeal.Fiber S) = (m : WithBot ℕ∞) := by
    calc
      _ = ringKrullDim (MvPolynomial (Fin m) p.asIdeal.ResidueField) :=
        (RingHom.IsIntegral.ringKrullDim_eq_of_injective
          (f := φ.toRingHom) (RingHom.Finite.to_isIntegral hfinite) hinj).symm
      _ = (m : WithBot ℕ∞) := by simp
  have hmn : m = n := by exact_mod_cast hm.symm.trans hdim
  subst m
  exact ⟨y, hfinite⟩

/-- Zariski's main theorem supplies a quasi-finite principal neighborhood at a quasi-finite
point of a finite-type algebra. The finite algebra and localization map are the actual
subalgebra and away map supplied by mathlib's proved Zariski main theorem. -/
theorem exists_quasiFinite_localizationAway_of_quasiFiniteAt
    [Algebra.FiniteType R S] (q : PrimeSpectrum S) [Algebra.QuasiFiniteAt R q.asIdeal] :
    ∃ g : S, g ∉ q.asIdeal ∧ Algebra.QuasiFinite R (Localization.Away g) := by
  obtain ⟨A, hA, r, hr, hmap⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective
      (R := R) q.asIdeal
  letI : Module.Finite R A := ⟨(Submodule.fg_top _).mpr hA⟩
  letI : Algebra.QuasiFinite R (Localization.Away r) :=
    Algebra.QuasiFinite.trans R A _
  exact ⟨r.val, hr,
    Algebra.QuasiFinite.of_surjective_algHom (Localization.awayMapₐ A.val r) hmap.2⟩

/-- Quasi-finiteness of the whole fiber of a tower over `p` implies quasi-finiteness
at every point of the upper algebra over `p`. The proof embeds the smaller raw
fiber into the discrete fiber of the base-changed map. -/
private theorem quasiFiniteAt_of_quasiFinite_fiber
    {P : Type*} [CommRing P] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [Algebra.FiniteType P S] (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p)
    (hfinite : RingHom.QuasiFinite
      (Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom R P S) :
        p.asIdeal.Fiber P →ₐ[p.asIdeal.ResidueField] p.asIdeal.Fiber S).toRingHom) :
    Algebra.QuasiFiniteAt P q.asIdeal := by
  let A := p.asIdeal.Fiber P
  let B := p.asIdeal.Fiber S
  let ψ : A →ₐ[p.asIdeal.ResidueField] B :=
    Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom R P S)
  letI : Algebra A B := ψ.toAlgebra
  letI : Algebra.QuasiFinite A B := hfinite
  let eP := PrimeSpectrum.preimageHomeomorphFiber R P p
  let eS := PrimeSpectrum.preimageHomeomorphFiber R S p
  let jP : PrimeSpectrum A → PrimeSpectrum P :=
    PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : P →ₐ[R] A).toRingHom
  let jS : PrimeSpectrum B → PrimeSpectrum S :=
    PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] B).toRingHom
  have hjP : Topology.IsEmbedding jP :=
    Topology.IsEmbedding.subtypeVal.comp eP.symm.isEmbedding
  have hjS : Topology.IsEmbedding jS :=
    Topology.IsEmbedding.subtypeVal.comp eS.symm.isEmbedding
  let Z := PrimeSpectrum.comap (algebraMap P S) ⁻¹'
    {PrimeSpectrum.comap (algebraMap P S) q}
  have hcomm (z : PrimeSpectrum S) :
      PrimeSpectrum.comap (algebraMap R P) (PrimeSpectrum.comap (algebraMap P S) z) =
        PrimeSpectrum.comap (algebraMap R S) z := by
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq R P S]
  have hp (z : Z) : PrimeSpectrum.comap (algebraMap R S) z.val = p := by
    rw [← hcomm, z.property, hcomm, hq]
  let F : Z → PrimeSpectrum B := fun z ↦ eS ⟨z.val, hp z⟩
  have hFval (z : Z) : jS (F z) = z.val :=
    congrArg Subtype.val (eS.symm_apply_apply ⟨z.val, hp z⟩)
  have hFcont : Continuous F :=
    eS.continuous.comp (continuous_subtype_val.subtype_mk hp)
  have hFemb : Topology.IsEmbedding F :=
    .of_comp hFcont hjS.continuous (by
      rw [show jS ∘ F = Subtype.val from funext hFval]
      exact .subtypeVal)
  have hψ (z : PrimeSpectrum B) :
      jP (PrimeSpectrum.comap ψ.toRingHom z) =
        PrimeSpectrum.comap (algebraMap P S) (jS z) := by
    change PrimeSpectrum.comap _ (PrimeSpectrum.comap _ z) =
      PrimeSpectrum.comap _ (PrimeSpectrum.comap _ z)
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    congr 1
  let xq := F (⟨q, rfl⟩ : Z)
  let W := PrimeSpectrum.comap ψ.toRingHom ⁻¹' {PrimeSpectrum.comap ψ.toRingHom xq}
  have hFW (z : Z) : F z ∈ W := by
    apply hjP.injective
    rw [hψ, hψ, hFval, hFval]
    exact z.property
  let F' : Z → W := fun z ↦ ⟨F z, hFW z⟩
  have hF' : Topology.IsEmbedding F' :=
    .of_comp (hFcont.subtype_mk hFW) continuous_subtype_val hFemb
  letI : DiscreteTopology W :=
    (Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton
      (R := A) (S := B) (PrimeSpectrum.comap ψ.toRingHom xq)).1
  letI : DiscreteTopology Z := hF'.discreteTopology
  exact Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q (isOpen_discrete _)

/-- A finite fiber normalization lifted to the original algebra gives a quasi-finite
polynomial principal chart around every point of that fiber. -/
private theorem exists_quasiFinite_polynomial_localizationAway_of_fiber_dimension
    [Algebra.FiniteType R S] (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p) (n : ℕ)
    (hdim : ringKrullDim (p.asIdeal.Fiber S) = (n : WithBot ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      ∃ φ : MvPolynomial (Fin n) R →ₐ[R] Localization.Away g,
        RingHom.QuasiFinite φ.toRingHom := by
  let x := PrimeSpectrum.fiberPrime p q hq
  letI : Nontrivial (p.asIdeal.Fiber S) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  obtain ⟨y, hy⟩ := exists_finite_fiber_coordinates_of_ringKrullDim p n hdim
  let P := MvPolynomial (Fin n) R
  let φ : P →ₐ[R] S := MvPolynomial.aeval y
  letI : Algebra P S := φ.toAlgebra
  letI : IsScalarTower R P S := IsScalarTower.of_algHom φ
  letI : Algebra.FiniteType P S := Algebra.FiniteType.of_restrictScalars_finiteType R P S
  let e := MvPolynomial.algebraTensorAlgEquiv R p.asIdeal.ResidueField (σ := Fin n)
  let φk : MvPolynomial (Fin n) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField]
      p.asIdeal.Fiber S := MvPolynomial.aeval fun i ↦
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S) (y i)
  let ψ : p.asIdeal.Fiber P →ₐ[p.asIdeal.ResidueField] p.asIdeal.Fiber S :=
    Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom R P S)
  have hψ : ψ = φk.comp e.toAlgHom := by
    have H : ψ.comp e.symm.toAlgHom = φk := by
      ext i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [show e.symm (MvPolynomial.X i) = 1 ⊗ₜ[R] (MvPolynomial.X i) from
        MvPolynomial.algebraTensorAlgEquiv_symm_X R p.asIdeal.ResidueField i]
      simp only [ψ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, φk,
        MvPolynomial.aeval_X]
      change (1 : p.asIdeal.ResidueField) ⊗ₜ[R] (φ (MvPolynomial.X i)) =
        (1 : p.asIdeal.ResidueField) ⊗ₜ[R] y i
      rw [MvPolynomial.aeval_X]
    apply DFunLike.ext
    intro z
    have Hz := DFunLike.congr_fun H (e z)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using Hz
  have hψfinite : ψ.Finite := by
    rw [hψ]
    exact hy.comp (AlgHom.Finite.of_surjective e.toAlgHom e.surjective)
  letI : Algebra.QuasiFiniteAt P q.asIdeal :=
    quasiFiniteAt_of_quasiFinite_fiber p q hq (.of_finite hψfinite)
  obtain ⟨g, hg, hgf⟩ :=
    exists_quasiFinite_localizationAway_of_quasiFiniteAt (R := P) q
  letI : Algebra.QuasiFinite P (Localization.Away g) := hgf
  exact ⟨g, hg, IsScalarTower.toAlgHom R P (Localization.Away g),
    RingHom.quasiFinite_algebraMap.mpr hgf⟩

private theorem relativeDimensionAt_le_named_fiber
    (p : PrimeSpectrum R) (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p) :
    relativeDimensionAt R S q ≤ ringKrullDim (p.asIdeal.Fiber S) := by
  subst p
  unfold relativeDimensionAt relativeDimensionAtWith topologicalKrullDimAt
  refine (iInf_le _ (⊤ : TopologicalSpace.OpenNhdsOf (fiberPrimeAt R S q))).trans ?_
  exact (topologicalKrullDim_subspace_le _ _).trans_eq
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- At a point where the relative dimension is `n`, a finite-type `R`-algebra admits a
principal localization which is quasi-finite over an `n`-variable polynomial algebra over
`R`. -/
@[stacks 00QE "quasi-finite polynomial localization from relative dimension"]
theorem exists_quasiFinite_polynomial_localizationAway
    [Algebra.FiniteType R S] (n : ℕ) (q : PrimeSpectrum S)
    (hq : relativeDimensionAt R S q = (n : WithBot ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      ∃ φ : MvPolynomial (Fin n) R →ₐ[R] Localization.Away g,
        RingHom.QuasiFinite φ.toRingHom := by
  classical
  obtain ⟨g, hg, hdim⟩ := exists_localizationAway_fiberKrullDim_le n q hq
  let A := Localization.Away g
  obtain ⟨qg, hqg⟩ : ∃ qg : PrimeSpectrum A,
      PrimeSpectrum.comap (algebraMap S A) qg = q := by
    apply Set.mem_range.mp
    rw [PrimeSpectrum.localization_away_comap_range A g]
    exact hg
  let p := PrimeSpectrum.comap (algebraMap R S) q
  have hqgp : PrimeSpectrum.comap (algebraMap R A) qg = p := by
    rw [IsScalarTower.algebraMap_eq R S A, PrimeSpectrum.comap_comp_apply, hqg]
  have hrel : relativeDimensionAt R A qg = (n : WithBot ℕ∞) := by
    rw [relativeDimensionAt_localizationAway_comap g qg, hqg, hq]
  have hlower : (n : WithBot ℕ∞) ≤ ringKrullDim (p.asIdeal.Fiber A) := by
    have h := relativeDimensionAt_le_named_fiber p qg hqgp
    rwa [hrel] at h
  have hdim' : ringKrullDim (p.asIdeal.Fiber A) = (n : WithBot ℕ∞) :=
    le_antisymm hdim hlower
  obtain ⟨h, hh, φ, hφ⟩ :=
    exists_quasiFinite_polynomial_localizationAway_of_fiber_dimension p qg hqgp n hdim'
  let b := (IsLocalization.Away.sec g h).1
  have hassoc : Associated (algebraMap S A b) h :=
    IsLocalization.Away.associated_sec_fst g h
  have hb : b ∉ q.asIdeal := by
    intro hb
    apply hh
    apply (qg.asIdeal.mem_iff_of_associated hassoc).mp
    change b ∈ (PrimeSpectrum.comap (algebraMap S A) qg).asIdeal
    rwa [hqg]
  let B := Localization.Away h
  letI : IsLocalization.Away (g * b) B :=
    IsLocalization.Away.mul_of_associated g b h hassoc
  let e : B ≃ₐ[S] Localization.Away (g * b) :=
    IsLocalization.algEquiv (Submonoid.powers (g * b)) B (Localization.Away (g * b))
  refine ⟨g * b, q.isPrime.mul_notMem hg hb, (e.restrictScalars R).toAlgHom.comp φ, ?_⟩
  exact (RingHom.QuasiFinite.of_finite
    (AlgHom.Finite.of_surjective (e.restrictScalars R).toAlgHom e.surjective)).comp hφ

end RelativeDimensionAt
