module

public import ReasLib.CategoryTheory.Comma.Over.Mono
public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum
import ReasLib.AlgebraicGeometry.Scheme.Coproduct.FieldSpectra
import Mathlib.Algebra.Field.ULift
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphisms into spectra of finite products of fields
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra

/-- The spectrum of the product of a family of fields. -/
@[stacks 03DP "product field-spectrum family"]
noncomputable abbrev family {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)] :
    Scheme.{max u v} :=
  ProductSpectrum.family (fun i ↦ CommRingCat.of (k i))

/-- The spectrum of the product of the fields whose indices lie in `J`. -/
@[stacks 03DP "product field-spectrum subfamily"]
noncomputable abbrev subfamily {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    (J : Set ι) : Scheme.{max u v} :=
  ProductSpectrum.subfamily (fun i ↦ CommRingCat.of (k i)) J

/-- The canonical inclusion of a subproduct of fields into the full product spectrum. -/
@[stacks 03DP "product field-spectrum inclusion"]
noncomputable abbrev inclusion {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    (J : Set ι) : subfamily k J ⟶ family k :=
  ProductSpectrum.inclusion (fun i ↦ CommRingCat.of (k i)) J

/-- The factors met by a morphism into the spectrum of a product of fields. -/
@[stacks 03DP "support in a product of field spectra"]
def support {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) : Set ι :=
  ProductSpectrum.support (fun i ↦ CommRingCat.of (k i)) f

/-- Membership in field-product support means that the image meets the corresponding singleton
subproduct. -/
@[stacks 03DP "product field-spectrum support membership"]
theorem mem_support_iff {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) (i : ι) :
    i ∈ support k f ↔ ∃ x : X, ∃ y : subfamily k ({i} : Set ι),
      f.base x = (inclusion k ({i} : Set ι)).base y := by
  rfl

/-- The support of a subproduct inclusion is exactly its indexing subset. -/
@[simp, stacks 03DP "product field-spectrum inclusion support"]
theorem support_inclusion {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    support k (inclusion k J) = J := by
  classical
  ext i
  constructor
  · rintro ⟨x, y, hxy⟩
    by_contra hi
    let a : (j : ι) → k j := fun j => if j ∈ J then 0 else 1
    have haJ : ProductSpectrum.restriction (fun j ↦ CommRingCat.of (k j)) J a = 0 := by
      funext j
      simp [ProductSpectrum.restriction, a, j.property]
    have hai : ProductSpectrum.restriction (fun j ↦ CommRingCat.of (k j))
        ({i} : Set ι) a = 1 := by
      funext j
      have hj : j.1 = i := j.2
      simp [ProductSpectrum.restriction, a, hj, hi]
    have hx : a ∈ ((inclusion k J).base x).asIdeal := by
      change ProductSpectrum.restriction (fun j ↦ CommRingCat.of (k j)) J a ∈ x.asIdeal
      rw [haJ]
      exact x.asIdeal.zero_mem
    rw [hxy] at hx
    change ProductSpectrum.restriction (fun j ↦ CommRingCat.of (k j))
      ({i} : Set ι) a ∈ y.asIdeal at hx
    rw [hai] at hx
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx isUnit_one)
  · intro hi
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun j : J => k j) ⟨i, hi⟩)
      (⊥ : PrimeSpectrum (k i)),
      PrimeSpectrum.comap (Pi.evalRingHom (fun j : ({i} : Set ι) => k j)
        ⟨i, Set.mem_singleton i⟩) (⊥ : PrimeSpectrum (k i)), ?_⟩
    change PrimeSpectrum.comap _ _ = PrimeSpectrum.comap _ _
    apply PrimeSpectrum.ext
    ext a
    rfl

/-- Support is unchanged under an isomorphic change of source over the ambient product. -/
@[stacks 03DP "product field-spectrum support invariance"]
theorem support_congr {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)]
    {X Y : Scheme.{max u v}}
    (f : X ⟶ family k) (g : Y ⟶ family k)
    (e : X ≅ Y) (h : e.hom ≫ g = f) :
    support k f = support k g := by
  subst f
  ext i
  constructor
  · rintro ⟨x, y, hxy⟩
    exact ⟨e.hom.base x, y, hxy⟩
  · rintro ⟨y, z, hyz⟩
    refine ⟨e.inv.base y, z, ?_⟩
    change (e.inv ≫ e.hom ≫ g).base y = _
    simpa using hyz

/-- The subobject represented by the inclusion of the factors indexed by `J`. -/
@[stacks 03DP "field-spectrum subobject on a subset"]
noncomputable def subsetSubobject {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    Subobject (family k) :=
  Subobject.mk (inclusion k J)

/-- The support of a subobject, defined independently of a chosen monomorphism representing it. -/
@[stacks 03DP "support of a field-product-spectrum subobject"]
def subobjectSupport {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)] :
    Subobject (family k) → Set ι :=
  Subobject.lift (fun _ f _ => support k f)
    (fun {A B} (f : A ⟶ family k) (g : B ⟶ family k)
      [h_f : Mono f] [h_g : Mono g] (i : A ≅ B) (h : i.hom ≫ g = f) =>
      support_congr k f g i h)

/-- Computing subobject support on a representative recovers the support of that
representative. -/
@[simp, stacks 03DP]
theorem subobjectSupport_mk {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    subobjectSupport k (Subobject.mk f) = support k f := by
  rfl

/-- The support of the subobject attached to `J` is exactly `J`. -/
@[simp, stacks 03DP]
theorem subobjectSupport_subsetSubobject {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    subobjectSupport k (subsetSubobject k J) = J := by
  exact (subobjectSupport_mk k (inclusion k J)).trans (support_inclusion k J)

/-- A monomorphism into the spectrum of a finite product of fields is canonically classified
by the factors met by its image. -/
@[stacks 03DP]
theorem support_isoOver_of_mono {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    Nonempty (Over.mk f ≅ Over.mk (inclusion k (support k f))) := by
  classical
  -- Lift both the indices and the fields to the ambient scheme universe before using sigmaSpec.
  let I := ULift.{v} ι
  let K : I → Type (max u v) := fun i => ULift.{u} (k i.down)
  let R : I → CommRingCat.{max u v} := fun i => CommRingCat.of (K i)
  let r : ((i : ι) → k i) ≃+* ((i : I) → K i) :=
    { toFun := fun a i => ⟨a i.down⟩
      invFun := fun a i => (a ⟨i⟩).down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eA : Coproduct.FieldSpectra.family K ≅ family k :=
    asIso (sigmaSpec R) ≪≫ asIso (Spec.map r.toCommRingCatIso.hom)
  let g := f ≫ eA.inv
  obtain ⟨e, he⟩ := Coproduct.FieldSpectra.exists_iso_support K g
  let J' := Coproduct.FieldSpectra.support K g
  let J : Set ι := {i | (⟨i⟩ : I) ∈ J'}
  let rJ : ((i : J) → k i) ≃+* ((i : J') → K i) :=
    { toFun := fun a i => ⟨a ⟨i.1.down, i.2⟩⟩
      invFun := fun a i => (a ⟨⟨i.1⟩, i.2⟩).down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eJ : Coproduct.FieldSpectra.subfamily K J' ≅ subfamily k J :=
    asIso (sigmaSpec (fun i : J' => R i)) ≪≫ asIso (Spec.map rJ.toCommRingCatIso.hom)
  have hJ : eJ.hom ≫ inclusion k J = Coproduct.FieldSpectra.inclusion K J' ≫ eA.hom := by
    apply CategoryTheory.Limits.Sigma.hom_ext
    intro i
    simp only [eJ, eA, Iso.trans_hom, asIso_hom, Category.assoc,
      Coproduct.FieldSpectra.inclusion, Coproduct.inclusion,
      CategoryTheory.Limits.Sigma.ι_comp_map'_assoc, Category.id_comp]
    dsimp only [R]
    rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
    change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i : J' => K i) i)) ≫
        Spec.map rJ.toCommRingCatIso.hom ≫ inclusion k J =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom K i.1)) ≫ Spec.map r.toCommRingCatIso.hom
    simp only [inclusion, ProductSpectrum.inclusion, ← Spec.map_comp]
    congr 1
  have hcomm : (e ≪≫ eJ).hom ≫ inclusion k J = f := by
    rw [Iso.trans_hom, Category.assoc, hJ, ← Category.assoc, he]
    simp [g]
  have hs : support k f = J :=
    (support_congr k f (inclusion k J) (e ≪≫ eJ) hcomm).trans (support_inclusion k J)
  rw [hs]
  exact ⟨Over.isoMk (e ≪≫ eJ) hcomm⟩

/-- A monomorphism is explicitly isomorphic to its support subproduct, with the isomorphism
commuting with the maps to the ambient product spectrum. -/
@[stacks 03DP "explicit support classification"]
theorem exists_iso_support {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    ∃ e : X ≅ subfamily k (support k f),
      e.hom ≫ inclusion k (support k f) = f := by
  obtain ⟨e⟩ := support_isoOver_of_mono k f
  exact ⟨(Over.forget (family k)).mapIso e, Over.w e.hom⟩

/-- Any subproduct model of a monomorphism uses exactly its support. -/
@[stacks 03DP]
theorem support_eq_of_isoOver {ι : Type u}
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) (J : Set ι)
    (h : Nonempty (Over.mk f ≅ Over.mk (inclusion k J))) :
    support k f = J := by
  obtain ⟨e⟩ := h
  exact (support_congr k f (inclusion k J)
    ((Over.forget (family k)).mapIso e) (Over.w e.hom)).trans (support_inclusion k J)

/-- A monomorphism into a finite product of field spectra represents exactly the subobject
indexed by its support. -/
@[stacks 03DP "field-spectrum subobject classified by support"]
theorem subobject_eq_support {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    Subobject.mk f = subsetSubobject k (support k f) := by
  obtain ⟨e, he⟩ := exists_iso_support k f
  exact Subobject.mk_eq_mk_of_comm f (inclusion k (support k f)) e he

/-- Reconstructing a subobject from its support gives the original subobject. -/
@[simp, stacks 03DP]
theorem subsetSubobject_subobjectSupport {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    (P : Subobject (family k)) :
    subsetSubobject k (subobjectSupport k P) = P := by
  induction P using Subobject.ind with
  | _ f =>
    rw [subobjectSupport_mk]
    exact (subobject_eq_support k f).symm

/-- Inclusion of supports exactly detects the order on subobjects of a finite product of field
spectra. -/
@[stacks 03DP]
theorem subobjectSupport_subset_iff {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    (P Q : Subobject (family k)) :
    subobjectSupport k P ⊆ subobjectSupport k Q ↔ P ≤ Q := by
  constructor
  · intro h
    let r : ((j : subobjectSupport k Q) → k j) →+*
        ((i : subobjectSupport k P) → k i) :=
      RingHom.pi fun i => Pi.evalRingHom (fun j : subobjectSupport k Q => k j)
        ⟨i.1, h i.2⟩
    rw [← subsetSubobject_subobjectSupport k P,
      ← subsetSubobject_subobjectSupport k Q]
    apply Subobject.mk_le_mk_of_comm (Spec.map (CommRingCat.ofHom r))
    change Spec.map (CommRingCat.ofHom r) ≫
      Spec.map (CommRingCat.ofHom (ProductSpectrum.restriction
        (fun i ↦ CommRingCat.of (k i)) (subobjectSupport k Q))) = _
    rw [← Spec.map_comp]
    congr 1
  · intro h
    have hP : subobjectSupport k P = support k P.arrow := by
      rw [← subobjectSupport_mk, Subobject.mk_arrow]
    have hQ : subobjectSupport k Q = support k Q.arrow := by
      rw [← subobjectSupport_mk, Subobject.mk_arrow]
    rw [hP, hQ]
    rintro i ⟨x, y, hxy⟩
    refine ⟨(Subobject.ofLE P Q h).base x, y, ?_⟩
    change (Subobject.ofLE P Q h ≫ Q.arrow).base x = _
    rw [Subobject.ofLE_arrow]
    exact hxy

/-- Subobjects of a finite product of field spectra are canonically classified by subsets of the
indexing type. -/
@[stacks 03DP "subobjects of a finite product of field spectra"]
noncomputable def subobjectEquivSet {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)] :
    Subobject (family k) ≃o Set ι where
  toFun := subobjectSupport k
  invFun := subsetSubobject k
  left_inv := subsetSubobject_subobjectSupport k
  right_inv := subobjectSupport_subsetSubobject k
  map_rel_iff' := fun {P Q} => subobjectSupport_subset_iff k P Q

/-- The inverse of the subobject classification sends a subset to its canonical inclusion
subobject. -/
@[simp, stacks 03DP]
theorem subobjectEquivSet_symm_apply {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)] (J : Set ι) :
    (subobjectEquivSet k).symm J = subsetSubobject k J := by
  rfl

/-- Lemma 26.23.11 (1): a monomorphism into the spectrum of a finite product of fields is the
inclusion of a subproduct up to isomorphism over the target. -/
@[stacks 03DP]
theorem exists_subset_isoOver_of_mono {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    ∃ J : Set ι, Nonempty (Over.mk f ≅ Over.mk (inclusion k J)) := by
  exact ⟨support k f, support_isoOver_of_mono k f⟩

/- The target-free companion is kept separate from the over-category statement so downstream
arguments can consume an ordinary scheme isomorphism without unpacking its map to `family k`. -/
/-- Forgetting the target map, a monomorphism into a finite product spectrum of fields has source
scheme isomorphic to the spectrum of the corresponding subproduct. -/
@[stacks 03DP "field-spectrum source isomorphism"]
theorem exists_subset_iso_of_mono {ι : Type u} [Finite ι]
    (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) [Mono f] :
    ∃ J : Set ι, IsIsomorphic X (subfamily k J) := by
  obtain ⟨e, _⟩ := exists_iso_support k f
  exact ⟨support k f, ⟨e⟩⟩

end AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra
