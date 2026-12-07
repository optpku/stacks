module

public import ReasLib.CategoryTheory.Comma.Over.Mono
public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.Subfamily
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphisms into coproducts of spectra of fields
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Coproduct.FieldSpectra

/-- The coproduct of spectra associated to a family of fields. -/
@[stacks 03DP "coproduct field-spectrum family"]
noncomputable abbrev family {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] : Scheme.{v} :=
  ∐ fun i ↦ Spec (CommRingCat.of (k i))

/-- The coproduct of field spectra over the indices in `J`. -/
@[stacks 03DP "coproduct field-spectrum subfamily"]
noncomputable abbrev subfamily {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) : Scheme.{v} :=
  Coproduct.subfamily (fun i ↦ Spec (CommRingCat.of (k i))) J

/-- The canonical inclusion of a subfamily of field spectra. -/
@[stacks 03DP "coproduct field-spectrum inclusion"]
noncomputable abbrev inclusion {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    subfamily k J ⟶ family k :=
  Coproduct.inclusion (fun i ↦ Spec (CommRingCat.of (k i))) J

/-- The field-spectrum summands met by a morphism into their coproduct. -/
@[stacks 03DP "support in a coproduct of field spectra"]
def support {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) : Set ι :=
  Coproduct.support (fun i ↦ Spec (CommRingCat.of (k i))) f

/-- Membership in field-spectrum support means that the image meets the corresponding
coproduct summand. -/
@[stacks 03DP "coproduct field-spectrum support membership"]
theorem mem_support_iff {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) (i : ι) :
    i ∈ support k f ↔
      ∃ y : Y, f.base y ∈
        (Sigma.ι (fun j ↦ Spec (CommRingCat.of (k j))) i).opensRange := by
  rfl

/-- The support of a subfamily inclusion is exactly its indexing subset. -/
@[simp, stacks 03DP "coproduct field-spectrum inclusion support"]
theorem support_inclusion {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    support k (inclusion k J) = J := by
  let X := fun i ↦ Spec (CommRingCat.of (k i))
  have hι (j : J) :
      Sigma.ι (fun j : J ↦ X j) j ≫ inclusion k J = Sigma.ι X j.1 := by
    simp only [X, inclusion, Coproduct.inclusion, Sigma.ι_comp_map', Category.id_comp]
  ext i
  constructor
  · rintro ⟨y, z, hz⟩
    obtain ⟨j, x, hx⟩ := (sigmaOpenCover (fun j : J ↦ X j)).exists_eq y
    change J at j
    change X j at x
    change Sigma.ι (fun j : J ↦ X j) j x = y at hx
    have heq : Sigma.ι X i z = Sigma.ι X j.1 x := by
      calc
        Sigma.ι X i z = inclusion k J y := hz
        _ = (Sigma.ι (fun j : J ↦ X j) j ≫ inclusion k J) x := by
          rw [Scheme.Hom.comp_apply, hx]
        _ = Sigma.ι X j.1 x := by rw [hι]
    have hij : i = j.1 := congrArg Sigma.fst ((sigmaι_eq_iff X i j.1 z x).mp heq)
    simpa only [hij] using j.2
  · intro hi
    let x : X i := IsLocalRing.closedPoint (k i)
    refine ⟨Sigma.ι (fun j : J ↦ X j) ⟨i, hi⟩ x, x, ?_⟩
    change Sigma.ι X i x = (Sigma.ι (fun j : J ↦ X j) ⟨i, hi⟩ ≫ inclusion k J) x
    rw [hι]

/-- Support is unchanged under an isomorphic change of source over the ambient coproduct. -/
@[stacks 03DP "coproduct field-spectrum support invariance"]
theorem support_congr {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X Y : Scheme.{v}}
    (f : X ⟶ family k) (g : Y ⟶ family k)
    (e : X ≅ Y) (h : e.hom ≫ g = f) :
    support k f = support k g := by
  subst f
  ext i
  change (∃ x : X, (e.hom ≫ g) x ∈
      Set.range (Sigma.ι (fun j ↦ Spec (CommRingCat.of (k j))) i).base) ↔
    ∃ y : Y, g y ∈
      Set.range (Sigma.ι (fun j ↦ Spec (CommRingCat.of (k j))) i).base
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.hom x, hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.hom.homeomorph.surjective y
    exact ⟨x, hy⟩

/-- The subobject represented by the inclusion of the summands indexed by `J`. -/
@[stacks 03DP "field-spectrum coproduct subobject on a subset"]
noncomputable def subsetSubobject {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    Subobject (family k) :=
  Subobject.mk (inclusion k J)

/-- The support of a coproduct subobject, independent of a chosen monomorphism representing it. -/
@[stacks 03DP "support of a field-spectrum coproduct subobject"]
def subobjectSupport {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] :
    Subobject (family k) → Set ι :=
  Subobject.lift (fun _ f _ => support k f)
    (fun {A B} (f : A ⟶ family k) (g : B ⟶ family k)
      [h_f : Mono f] [h_g : Mono g] (i : A ≅ B) (h : i.hom ≫ g = f) =>
      support_congr k f g i h)

/-- Computing subobject support on a representative recovers the support of that
representative. -/
@[simp, stacks 03DP]
theorem subobjectSupport_mk {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{v}} (f : X ⟶ family k) [Mono f] :
    subobjectSupport k (Subobject.mk f) = support k f := by
  rfl

/-- The support of the subobject attached to `J` is exactly `J`. -/
@[simp, stacks 03DP]
theorem subobjectSupport_subsetSubobject {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    subobjectSupport k (subsetSubobject k J) = J := by
  exact (subobjectSupport_mk k (inclusion k J)).trans (support_inclusion k J)

/-- A monomorphism into a coproduct of field spectra is canonically classified by the
summands met by its image. -/
@[stacks 03DP]
theorem support_isoOver_of_mono {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) [Mono f] :
    Nonempty (Over.mk f ≅ Over.mk (inclusion k (support k f))) := by
  have hfield (K : Type v) [Field K] {T : Scheme.{v}}
      (g : T ⟶ Spec (CommRingCat.of K)) [Mono g] : IsOpenImmersion g := by
    haveI : Subsingleton T := ⟨fun x y ↦ g.injective (Subsingleton.elim _ _)⟩
    cases isEmpty_or_nonempty T with
    | inl h => infer_instance
    | inr h =>
      haveI : IsAffine T := inferInstance
      haveI : Flat g := inferInstance
      haveI : QuasiCompact g := inferInstance
      haveI : Surjective g := ⟨fun x ↦ ⟨h.some, Subsingleton.elim _ _⟩⟩
      haveI : IsIso g := Flat.isIso_of_surjective_of_mono g
      infer_instance
  haveI hf : IsOpenImmersion f := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsOpenImmersion)
      (sigmaOpenCover (fun i ↦ Spec (CommRingCat.of (k i))))
    intro i
    change ι at i
    change IsOpenImmersion (pullback.snd f (Sigma.ι (fun i ↦ Spec (CommRingCat.of (k i))) i))
    exact hfield (k i) _
  let X := fun i ↦ Spec (CommRingCat.of (k i))
  let J := support k f
  have hι (j : J) :
      Sigma.ι (fun j : J ↦ X j) j ≫ inclusion k J = Sigma.ι X j.1 := by
    simp only [X, inclusion, Coproduct.inclusion, Sigma.ι_comp_map', Category.id_comp]
  have hrange : Set.range f = Set.range (inclusion k J) := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, x, hx⟩ := (sigmaOpenCover X).exists_eq (f y)
      change ι at i
      change X i at x
      change Sigma.ι X i x = f y at hx
      have hi : i ∈ J := ⟨y, x, hx⟩
      refine ⟨Sigma.ι (fun j : J ↦ X j) ⟨i, hi⟩ x, ?_⟩
      rw [← Scheme.Hom.comp_apply, hι]
      exact hx
    · rintro ⟨y, rfl⟩
      obtain ⟨j, x, hx⟩ := (sigmaOpenCover (fun j : J ↦ X j)).exists_eq y
      change J at j
      change X j at x
      change Sigma.ι (fun j : J ↦ X j) j x = y at hx
      obtain ⟨z, w, hw⟩ := j.2
      refine ⟨z, ?_⟩
      calc
        f z = Sigma.ι X j.1 w := hw.symm
        _ = Sigma.ι X j.1 x := congrArg (Sigma.ι X j.1) (Subsingleton.elim _ _)
        _ = inclusion k J y := by rw [← hι j, Scheme.Hom.comp_apply, hx]
  letI hιOpen : ∀ i, IsOpenImmersion (Sigma.ι X i) := fun i ↦ (sigmaOpenCover X).map_prop i
  have hdesc : IsOpenImmersion (Sigma.desc fun j : J ↦ Sigma.ι X j.1) := by
    apply isOpenImmersion_sigmaDesc
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    apply hij
    apply Subtype.ext
    exact congrArg Sigma.fst ((sigmaι_eq_iff X i.1 j.1 x y).mp (hx.trans hy.symm))
  haveI hJ : IsOpenImmersion (inclusion k J) := by
    convert hdesc using 1
    simp only [X, inclusion, Coproduct.inclusion, Sigma.map', Category.id_comp]
  exact ⟨Over.isoMk
    (@IsOpenImmersion.isoOfRangeEq _ _ _ f (inclusion k J) hf hJ hrange)
    (@IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ f (inclusion k J) hf hJ hrange)⟩

/-- A monomorphism is explicitly isomorphic to its support subfamily, with the isomorphism
commuting with the maps to the ambient coproduct. -/
@[stacks 03DP "explicit support classification"]
theorem exists_iso_support {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) [Mono f] :
    ∃ e : Y ≅ subfamily k (support k f),
      e.hom ≫ inclusion k (support k f) = f := by
  obtain ⟨e⟩ := support_isoOver_of_mono k f
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

/-- Any subcoproduct model of a monomorphism uses exactly its support. -/
@[stacks 03DP]
theorem support_eq_of_isoOver {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) (J : Set ι)
    (h : Nonempty (Over.mk f ≅ Over.mk (inclusion k J))) :
    support k f = J := by
  obtain ⟨e⟩ := h
  exact (support_congr k f (inclusion k J) ((Over.forget _).mapIso e)
    (Over.w e.hom)).trans (support_inclusion k J)

/-- A monomorphism into a coproduct of field spectra represents exactly the subobject indexed by
its support. -/
@[stacks 03DP "field-spectrum coproduct subobject classified by support"]
theorem subobject_eq_support {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) [Mono f] :
    Subobject.mk f = subsetSubobject k (support k f) := by
  obtain ⟨e, he⟩ := exists_iso_support k f
  exact Subobject.mk_eq_mk_of_comm f (inclusion k (support k f)) e he

/-- Reconstructing a coproduct subobject from its support gives the original subobject. -/
@[simp, stacks 03DP]
theorem subsetSubobject_subobjectSupport {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    (P : Subobject (family k)) :
    subsetSubobject k (subobjectSupport k P) = P := by
  induction P using Subobject.ind with
  | _ f =>
    rw [subobjectSupport_mk]
    exact (subobject_eq_support k f).symm

/-- Inclusion of supports exactly detects the order on subobjects of a coproduct of field
spectra. -/
@[stacks 03DP]
theorem subobjectSupport_subset_iff {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    (P Q : Subobject (family k)) :
    subobjectSupport k P ⊆ subobjectSupport k Q ↔ P ≤ Q := by
  constructor
  · intro h
    rw [← subsetSubobject_subobjectSupport k P, ← subsetSubobject_subobjectSupport k Q]
    let t : subfamily k (subobjectSupport k P) ⟶ subfamily k (subobjectSupport k Q) :=
      Sigma.map' (fun i ↦ ⟨i.1, h i.2⟩) (fun i ↦ 𝟙 (Spec (CommRingCat.of (k i.1))))
    apply Subobject.mk_le_mk_of_comm t
    apply Sigma.hom_ext
    intro i
    simp [t, inclusion, Coproduct.inclusion]
  · intro h i hi
    rw [← Subobject.mk_arrow P, subobjectSupport_mk] at hi
    rw [← Subobject.mk_arrow Q, subobjectSupport_mk]
    obtain ⟨x, hx⟩ := hi
    refine ⟨(Subobject.ofLE P Q h) x, ?_⟩
    change Q.arrow ((Subobject.ofLE P Q h) x) ∈ _
    rw [← Scheme.Hom.comp_apply, Subobject.ofLE_arrow]
    exact hx

/-- Subobjects of a coproduct of field spectra are canonically classified by subsets of the
indexing type. -/
@[stacks 03DP "subobjects of a coproduct of field spectra"]
noncomputable def subobjectEquivSet {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] :
    Subobject (family k) ≃o Set ι where
  toFun := subobjectSupport k
  invFun := subsetSubobject k
  left_inv := subsetSubobject_subobjectSupport k
  right_inv := subobjectSupport_subsetSubobject k
  map_rel_iff' := fun {P Q} => subobjectSupport_subset_iff k P Q

/-- The inverse of the coproduct-subobject classification sends a subset to its canonical
inclusion subobject. -/
@[simp, stacks 03DP]
theorem subobjectEquivSet_symm_apply {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    (subobjectEquivSet k).symm J = subsetSubobject k J := by
  rfl

/-- Lemma 26.23.11 (2): a monomorphism into a coproduct of field spectra is the inclusion of a
subfamily up to isomorphism over the target. -/
@[stacks 03DP]
theorem exists_subset_isoOver_of_mono {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) [Mono f] :
    ∃ J : Set ι, Nonempty (Over.mk f ≅ Over.mk (inclusion k J)) := by
  exact ⟨support k f, support_isoOver_of_mono k f⟩

/- The target-free companion is kept separate from the over-category statement so downstream
arguments can consume an ordinary scheme isomorphism without unpacking its map to `family k`. -/
/-- Forgetting the target map, a monomorphism into a coproduct of field spectra has source scheme
isomorphic to the coproduct indexed by a subfamily. -/
@[stacks 03DP "field-spectrum source isomorphism"]
theorem exists_subset_iso_of_mono {ι : Type u} [Small.{v} ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {Y : Scheme.{v}} (f : Y ⟶ family k) [Mono f] :
    ∃ J : Set ι, IsIsomorphic Y (subfamily k J) := by
  obtain ⟨e, _⟩ := exists_iso_support k f
  exact ⟨support k f, ⟨e⟩⟩

end AlgebraicGeometry.Scheme.Coproduct.FieldSpectra
