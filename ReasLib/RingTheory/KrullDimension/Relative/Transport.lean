module

public import Mathlib.Topology.Constructions
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import ReasLib.RingTheory.KrullDimension.Relative

@[expose] public section

/-!
# Transport for relative dimension

This leaf compares relative dimension with raw fibers of prime spectra and transports it under
open spectral embeddings, algebra equivalences, and localizations away from one element.
-/

noncomputable section

universe u v w

/- The local-dimension API is kept in the topology owner.  The two arguments below
are proved here directly so the fiber-localization bridge does not assume its
unproved transport and local-to-global lemmas. -/
private theorem localDimension_eq_of_openEmbedding
    {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) (x : X) :
    topologicalKrullDimAt (f x) = topologicalKrullDimAt x := by
  apply le_antisymm
  · change (⨅ V : TopologicalSpace.OpenNhdsOf (f x), topologicalKrullDim V) ≤
      ⨅ U : TopologicalSpace.OpenNhdsOf x, topologicalKrullDim U
    refine le_iInf fun U ↦ ?_
    let V : TopologicalSpace.OpenNhdsOf (f x) :=
      ⟨⟨f '' (U : Set X), hf.isOpenMap _ U.isOpen⟩, ⟨x, U.mem, rfl⟩⟩
    have heq := IsHomeomorph.topologicalKrullDim_eq
      (hf.isEmbedding.homeomorphImage (U : Set X))
      (hf.isEmbedding.homeomorphImage (U : Set X)).isHomeomorph
    exact (iInf_le _ V).trans_eq heq.symm
  · change (⨅ U : TopologicalSpace.OpenNhdsOf x, topologicalKrullDim U) ≤
      ⨅ V : TopologicalSpace.OpenNhdsOf (f x), topologicalKrullDim V
    refine le_iInf fun V ↦ ?_
    let U : TopologicalSpace.OpenNhdsOf x :=
      ⟨⟨f ⁻¹' (V : Set Y), V.isOpen.preimage hf.continuous⟩, V.mem⟩
    exact (iInf_le _ U).trans
      (hf.restrictPreimage (V : Set Y)).isEmbedding.isInducing.topologicalKrullDim_le

private theorem dimension_le_of_localDimension_le
    {X : Type*} [TopologicalSpace X] (d : WithBot ℕ∞)
    (h : ∀ x : X, topologicalKrullDimAt x ≤ d) : topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z ↦ ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  apply le_trans (b := topologicalKrullDimAt x) ?_ (h x)
  change (Order.coheight Z : WithBot ℕ∞) ≤
    ⨅ U : TopologicalSpace.OpenNhdsOf x, topologicalKrullDim U
  refine le_iInf fun U ↦ ?_
  let j : U → X := Subtype.val
  have hj : Topology.IsOpenEmbedding j := U.isOpen.isOpenEmbedding_subtypeVal
  let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding j hj
  let Z' := e.symm ⟨Z, ⟨⟨x, U.mem⟩, hx⟩⟩
  have hmap : TopologicalSpace.IrreducibleCloseds.map j hj.continuous Z' = Z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z, ⟨⟨x, U.mem⟩, hx⟩⟩)
  rw [← hmap, hj.coheight_map]
  exact Order.coheight_le_krullDim Z'

section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

/-- Relative dimension at `q` is the local topological Krull dimension at the corresponding
point of the set-theoretic fiber over the contraction of `q`. -/
@[stacks 00QD "relative dimension as raw-fiber local dimension"]
theorem relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint (q : PrimeSpectrum S) :
    relativeDimensionAt R S q =
      topologicalKrullDimAt
        (⟨q, rfl⟩ : (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
          {PrimeSpectrum.comap (algebraMap R S) q} : Set (PrimeSpectrum S))) := by
  exact localDimension_eq_of_openEmbedding
    (PrimeSpectrum.preimageHomeomorphFiber R S
      (PrimeSpectrum.comap (algebraMap R S) q)).isOpenEmbedding ⟨q, rfl⟩

/-- Relative dimension at `q` can be viewed in the raw fiber over any explicitly named
contraction point equal to the contraction of `q`. -/
@[stacks 00QD "relative dimension in a named raw fiber"]
theorem relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint_of_comap_eq
    {p : PrimeSpectrum R} (q : PrimeSpectrum S)
    (hq : PrimeSpectrum.comap (algebraMap R S) q = p) :
    relativeDimensionAt R S q =
      topologicalKrullDimAt
        (⟨q, hq⟩ : (PrimeSpectrum.comap (algebraMap R S) ⁻¹'
          {p} : Set (PrimeSpectrum S))) := by
  subst p
  exact relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint q

/-- An open embedding induced by an `R`-algebra map preserves relative dimension after
contraction. The algebra-map compatibility is carried by `f`, rather than exposed as a separate
proof parameter. -/
@[stacks 00QD "relative dimension under open spectral embeddings"]
theorem relativeDimensionAt_comap_eq_of_isOpenEmbedding
    {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Topology.IsOpenEmbedding (PrimeSpectrum.comap f.toRingHom))
    (q : PrimeSpectrum B) :
    relativeDimensionAt R A (PrimeSpectrum.comap f.toRingHom q) = relativeDimensionAt R B q := by
  let p := PrimeSpectrum.comap (algebraMap R B) q
  have hcomm (x : PrimeSpectrum B) :
      PrimeSpectrum.comap (algebraMap R A) (PrimeSpectrum.comap f.toRingHom x) =
        PrimeSpectrum.comap (algebraMap R B) x := by
    rw [← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun h : R →+* B ↦ PrimeSpectrum.comap h x) f.comp_algebraMap
  let F : (PrimeSpectrum.comap (algebraMap R B) ⁻¹' {p}) →
      (PrimeSpectrum.comap (algebraMap R A) ⁻¹' {p}) :=
    fun x ↦ ⟨PrimeSpectrum.comap f.toRingHom x.val, (hcomm x.val).trans x.property⟩
  have hcont : Continuous F :=
    ((PrimeSpectrum.continuous_comap f.toRingHom).comp continuous_subtype_val).subtype_mk _
  have hemb : Topology.IsEmbedding F :=
    .of_comp hcont continuous_subtype_val (hf.isEmbedding.comp .subtypeVal)
  have hrange : Set.range F =
      Subtype.val ⁻¹' Set.range (PrimeSpectrum.comap f.toRingHom) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, hy⟩
      have hyp : PrimeSpectrum.comap (algebraMap R B) y = p := by
        rw [← hcomm, hy]
        exact x.property
      exact ⟨⟨y, hyp⟩, Subtype.ext hy⟩
  have hF : Topology.IsOpenEmbedding F := ⟨hemb, by
    rw [hrange]
    exact hf.isOpen_range.preimage continuous_subtype_val⟩
  rw [relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint_of_comap_eq
    (PrimeSpectrum.comap f.toRingHom q) (hcomm q),
    relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint q]
  exact localDimension_eq_of_openEmbedding hF ⟨q, rfl⟩

/-- Relative dimension is invariant under an algebra equivalence of the target. -/
@[stacks 00QD "relative dimension under algebra equivalence"]
theorem relativeDimensionAt_eq_of_algEquiv
    {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (q : PrimeSpectrum B) :
    relativeDimensionAt R A (PrimeSpectrum.comap e.toRingHom q) = relativeDimensionAt R B q := by
  exact relativeDimensionAt_comap_eq_of_isOpenEmbedding e.toAlgHom
    (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).symm.isOpenEmbedding q

/-- Localizing the target away from one element preserves relative dimension at corresponding
primes. -/
@[stacks 00QD "relative dimension under localization away"]
theorem relativeDimensionAt_localizationAway_comap (g : S)
    (qg : PrimeSpectrum (Localization.Away g)) :
    relativeDimensionAt R (Localization.Away g) qg =
      relativeDimensionAt R S
        (PrimeSpectrum.comap (algebraMap S (Localization.Away g)) qg) := by
  exact (relativeDimensionAt_comap_eq_of_isOpenEmbedding
    (IsScalarTower.toAlgHom R S (Localization.Away g))
    (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away g) g) qg).symm

/-- Pointwise relative-dimension bounds over a fixed base prime bound the Krull dimension of
the entire residue-field fiber over that prime. -/
@[stacks 00QD "fiber dimension from pointwise relative-dimension bounds"]
theorem ringKrullDim_fiber_le_of_forall_relativeDimensionAt_le
    (p : PrimeSpectrum R) (d : WithBot ℕ∞)
    (h : ∀ q : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap R S) q = p →
      relativeDimensionAt R S q ≤ d) :
    ringKrullDim (p.asIdeal.Fiber S) ≤ d := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply dimension_le_of_localDimension_le
  intro x
  let e := PrimeSpectrum.preimageHomeomorphFiber R S p
  let q := e.symm x
  have hq := h q.val q.property
  rw [relativeDimensionAt_eq_topologicalKrullDimAt_fiberPoint_of_comap_eq
    q.val q.property] at hq
  have hx := localDimension_eq_of_openEmbedding e.isOpenEmbedding q
  dsimp only [q] at hx
  rw [e.apply_symm_apply] at hx
  exact hx.le.trans hq

namespace RelativeDimensionAt

/-- A finite local relative dimension is realized as an upper bound on the whole selected
fiber after a principal localization. The principal-open element is obtained from an actual
open neighborhood in the residue-field fiber; no polynomial chart is assumed. -/
theorem exists_localizationAway_fiberKrullDim_le
    (n : ℕ) (q : PrimeSpectrum S)
    (hq : relativeDimensionAt R S q = (n : WithBot ℕ∞)) :
    ∃ g : S, g ∉ q.asIdeal ∧
      ringKrullDim ((q.asIdeal.under R).Fiber (Localization.Away g)) ≤
        (n : WithBot ℕ∞) := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let x : PrimeSpectrum (p.asIdeal.Fiber S) := fiberPrimeAt R S q
  obtain ⟨U, hU⟩ := ciInf_mem
    (fun U : TopologicalSpace.OpenNhdsOf x ↦ topologicalKrullDim U)
  have hdim : topologicalKrullDim U = (n : WithBot ℕ∞) := hU.trans hq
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

end RelativeDimensionAt

namespace RelativeDimensionAtLELocus

/-- If the principal open `D(g)` lies in the locus where relative dimension is at most `d`, then
every residue-field fiber of `R → S_g` has Krull dimension at most `d`.

This is the localization bridge from pointwise relative-dimension bounds to whole-fiber bounds;
it has no finite-type or presentation hypothesis. -/
@[stacks 00QD "fiber dimension bound on a relative-dimension chart"]
theorem fiberKrullDim_localizationAway_le
    {A : Type v} [CommRing A] [Algebra R A] {d : ℕ} (g : A)
    (hbasic : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) ⊆
      relativeDimensionAtLELocus R A d)
    (p : PrimeSpectrum R) :
    ringKrullDim (p.asIdeal.Fiber (Localization.Away g)) ≤ (d : WithBot ℕ∞) := by
  apply ringKrullDim_fiber_le_of_forall_relativeDimensionAt_le p
  intro q _
  rw [relativeDimensionAt_localizationAway_comap g q]
  apply hbasic
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
  exact Set.mem_range_self q

end RelativeDimensionAtLELocus

end
