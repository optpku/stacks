module

public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.Field
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OverField.DimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeConditions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Representable

/-!
# Fibre conditions and quasi-finiteness

For locally finite-type morphisms of algebraic spaces, discreteness and dimension
at most zero of field-valued fibres characterize pointwise quasi-finiteness;
the topological dimension criterion also requires T0.
Decency relates these conditions to the topology and finiteness of set-theoretic fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The canonical forward map to the set-theoretic fibre is a homeomorphism
when the field-valued representative is a quasi-compact monomorphism. -/
theorem fieldFiberToFiberOver_isHomeomorph {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (p : FieldValuedPoint Y)
    (y : Points Y) (hy : Points.mk p = y)
    [QuasiCompact p.hom] [Mono p.hom] :
    IsHomeomorph (fun t : Points (fieldFiber f p) =>
      (⟨Points.map (fieldFiberι f p) t,
        ((mem_fiberOver_iff f).mp
          (mapsTo_fieldFiberι_fiberOver f p (Set.mem_univ t))).trans hy⟩ :
          fiberOver f y)) := by
  subst y
  apply isHomeomorph_iff_isEmbedding_surjective.mpr
  constructor
  · exact Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (fieldFiberι_isEmbedding f p)
  · intro x
    obtain ⟨t, _, ht⟩ := surjOn_pointsMap_fieldFiberι f p x.property
    exact ⟨t, Subtype.ext ht⟩

private theorem discreteTopology_iff_of_isHomeomorph
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : IsHomeomorph g) : DiscreteTopology A ↔ DiscreteTopology B := by
  constructor
  · intro h
    letI := h
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro b
    obtain ⟨a, rfl⟩ := hg.surjective b
    simpa only [Set.image_singleton] using hg.isOpenMap {a} (isOpen_discrete _)
  · intro h
    letI := h
    exact hg.isEmbedding.discreteTopology

private theorem singleton_conditions_iff_of_isHomeomorph
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : IsHomeomorph g) (a : A) :
    (IsClosed ({g a} : Set B) ∧ ∀ b : B, Specializes b (g a) → b = g a) ↔
      (IsClosed ({a} : Set A) ∧ ∀ a' : A, Specializes a' a → a' = a) := by
  have hpre : g ⁻¹' {g a} = {a} := by
    ext a'
    exact hg.injective.eq_iff
  rw [← hg.isQuotientMap.isClosed_preimage, hpre]
  apply and_congr_right
  intro _
  constructor
  · intro h a' ha'
    exact hg.injective (h (g a') (ha'.map hg.continuous))
  · intro h b hb
    obtain ⟨a', rfl⟩ := hg.surjective b
    exact congrArg g (h a' (hg.isInducing.specializes_iff.mp hb))

/-- For a locally finite-type morphism, discreteness of a field-valued fibre,
the conjunction of T0 and topological dimension at most zero, étale-local
dimension at most zero, and
quasi-finiteness at every point over its represented point are equivalent. -/
theorem tfae_fieldFiber_discrete_dimension_quasiFiniteAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) :
    List.TFAE
      [ DiscreteTopology (Points (fieldFiber f p))
      , T0Space (Points (fieldFiber f p)) ∧ topologicalKrullDim (Points (fieldFiber f p)) ≤ 0
      , dimension (fieldFiber f p) ≤ 0
      , ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x ] := by
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  have hpoint (t : Points (fieldFiber f p)) :
      dimensionAt t = (0 : WithBot ℕ∞) ↔
        QuasiFiniteAt f (Points.map (fieldFiberι f p) t) :=
    (dimensionAt_eq_zero_iff_quasiFiniteAt (fieldFiberToSpec f p) t).trans
      (quasiFiniteAt_iff_of_isPullback (fieldFiberι f p) (fieldFiberToSpec f p)
        f p.hom (fieldFiber_isPullback f p) t)
  have hdim : dimension (fieldFiber f p) ≤ 0 ↔
      ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x := by
    constructor
    · intro hd x hx
      obtain ⟨t, _, ht⟩ :=
        (surjOn_pointsMap_fieldFiberι f p) ((mem_fiberOver_iff f).mpr hx)
      have hle : dimensionAt t ≤ 0 := (le_iSup (dimensionAt) t).trans hd
      obtain ⟨U, a, ha, u, hu⟩ := dimensionAt.exists_etale t
      have hnonneg : (0 : WithBot ℕ∞) ≤ dimensionAt t := by
        rw [dimensionAt_eq_topologicalKrullDimAt a ha u hu]
        exact topologicalKrullDimAt_nonneg u
      exact ht ▸ (hpoint t).mp (le_antisymm hle hnonneg)
    · intro hq
      apply iSup_le
      intro t
      have ht := mapsTo_fieldFiberι_fiberOver f p (Set.mem_univ t)
      exact ((hpoint t).mpr
        (hq _ ((mem_fiberOver_iff f).mp ht))).le
  have h := tfae_discrete_dimension_locallyQuasiFinite (fieldFiberToSpec f p)
  apply List.tfae_of_forall (dimension (fieldFiber f p) ≤ 0)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact h.out 0 2
  · exact h.out 1 2
  · exact Iff.rfl
  · exact hdim.symm

/-- A finite field-valued fibre has a finite set-theoretic fibre over its
represented point, for any morphism of algebraic spaces. -/
theorem finite_fiberOver_of_finite_fieldFiber {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (p : FieldValuedPoint Y) (hXk : Finite (Points (fieldFiber f p))) :
    (fiberOver f (Points.mk p)).Finite := by
  letI := hXk
  exact Set.Finite.of_surjOn (Points.map (fieldFiberι f p))
    (surjOn_pointsMap_fieldFiberι f p) (Set.toFinite Set.univ)

/-- A finite field-valued fibre of a decent, locally finite-type morphism
has discrete topology. -/
instance discreteTopology_fieldFiber_of_decent_finite {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [Decent f]
    (p : FieldValuedPoint Y) [Finite (Points (fieldFiber f p))] :
    DiscreteTopology (Points (fieldFiber f p)) := by
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  letI : IsDecent (fieldFiber f p) := Decent.spec (fieldFiber_isPullback f p).flip
  letI : LocallyQuasiFinite (fieldFiberToSpec f p) :=
    locallyQuasiFinite_of_isDecent_finite (fieldFiberToSpec f p)
  exact ((tfae_discrete_dimension_locallyQuasiFinite (fieldFiberToSpec f p)).out 3 0).mp
    (inferInstance : LocallyQuasiFinite (fieldFiberToSpec f p))

/-- For a locally finite-type morphism with decent target, discreteness and
the conjunction of T0 and topological dimension at most zero of the
set-theoretic fibre are equivalent to discreteness, the conjunction of T0 and
topological dimension at most zero, and étale-local dimension at most zero of a
field-valued fibre, and to quasi-finiteness above its represented point. -/
theorem tfae_fiberOver_of_isDecent {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent Y] (p : FieldValuedPoint Y) :
    List.TFAE
      [ DiscreteTopology (fiberOver f (Points.mk p))
      , T0Space (fiberOver f (Points.mk p)) ∧ topologicalKrullDim (fiberOver f (Points.mk p)) ≤ 0
      , DiscreteTopology (Points (fieldFiber f p))
      , T0Space (Points (fieldFiber f p)) ∧ topologicalKrullDim (Points (fieldFiber f p)) ≤ 0
      , dimension (fieldFiber f p) ≤ 0
      , ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x ] := by
  obtain ⟨q, hqc, hm, hq⟩ := IsDecent.spec Y (Points.mk p)
  letI := hqc
  letI := hm
  have he := fieldFiberToFiberOver_isHomeomorph f q (Points.mk p) hq
  have h := tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p
  have hq' := tfae_fieldFiber_discrete_dimension_quasiFiniteAt f q
  have hd : DiscreteTopology (fiberOver f (Points.mk p)) ↔
      ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x := by
    have hh := (discreteTopology_iff_of_isHomeomorph he).symm.trans (hq'.out 0 3)
    exact hh.trans ⟨fun h x hx => h x (hx.trans hq.symm),
      fun h x hx => h x (hx.trans hq)⟩
  have ht : (T0Space (fiberOver f (Points.mk p)) ∧
      topologicalKrullDim (fiberOver f (Points.mk p)) ≤ 0) ↔
      DiscreteTopology (fiberOver f (Points.mk p)) := by
    constructor
    · intro ht
      letI := ht.1
      have hzero : T0Space (Points (fieldFiber f q)) ∧
          topologicalKrullDim (Points (fieldFiber f q)) ≤ 0 :=
        ⟨he.isEmbedding.t0Space, he.topologicalKrullDim_eq.trans_le ht.2⟩
      exact (discreteTopology_iff_of_isHomeomorph he).mp ((hq'.out 1 0).mp hzero)
    · intro hd
      letI := hd
      exact ⟨inferInstance, topologicalKrullDim_zero_of_discreteTopology _⟩
  apply List.tfae_of_forall
    (∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hd
  · exact ht.trans hd
  · exact h.out 0 3
  · exact h.out 1 3
  · exact h.out 2 3
  · exact Iff.rfl

/-- A locally finite-type morphism between decent algebraic spaces is
quasi-finite at every point of a finite set-theoretic fibre. -/
theorem quasiFiniteAt_fiberOver_of_isDecent_finite {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent X]
    [IsDecent Y] (p : FieldValuedPoint Y)
    (hF : (fiberOver f (Points.mk p)).Finite) :
    ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x := by
  obtain ⟨q, hqc, hm, hq⟩ := IsDecent.spec Y (Points.mk p)
  letI := hqc
  letI := hm
  let g := fun t : Points (fieldFiber f q) =>
    (⟨Points.map (fieldFiberι f q) t,
      ((mem_fiberOver_iff f).mp
        (mapsTo_fieldFiberι_fiberOver f q (Set.mem_univ t))).trans hq⟩ :
          fiberOver f (Points.mk p))
  have he : IsHomeomorph g := fieldFiberToFiberOver_isHomeomorph f q (Points.mk p) hq
  letI := hF.to_subtype
  letI : Finite (Points (fieldFiber f q)) := Finite.of_injective g he.injective
  have hd : DiscreteTopology (Points (fieldFiber f q)) :=
    discreteTopology_fieldFiber_of_decent_finite f q
  have hqf := ((tfae_fieldFiber_discrete_dimension_quasiFiniteAt f q).out 0 3).mp hd
  intro x hx
  exact hqf x (hx.trans hq.symm)

/-- For a locally finite-type morphism between decent algebraic spaces, a
finite set-theoretic fibre gives a finite field-valued fibre over any representative. -/
instance finite_fieldFiber_of_isDecent_finite {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent X]
    [IsDecent Y] (p : FieldValuedPoint Y)
    [Finite (fiberOver f (Points.mk p))] :
    Finite (Points (fieldFiber f p)) := by
  obtain ⟨q, hqc, hm, hq⟩ := IsDecent.spec Y (Points.mk p)
  letI := hqc
  letI := hm
  let g := fun t : Points (fieldFiber f q) =>
    (⟨Points.map (fieldFiberι f q) t,
      ((mem_fiberOver_iff f).mp
        (mapsTo_fieldFiberι_fiberOver f q (Set.mem_univ t))).trans hq⟩ :
          fiberOver f (Points.mk p))
  have he : IsHomeomorph g := fieldFiberToFiberOver_isHomeomorph f q (Points.mk p) hq
  letI : Finite (Points (fieldFiber f q)) := Finite.of_injective g he.injective
  letI : IsQuasiCompact (fieldFiber f q) :=
    (isQuasiCompact_iff_compactSpace _).mpr inferInstance
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono hm hq.symm).1
  let a : ofOver p.overObj ⟶ ofOver q.overObj :=
    ofOverHomMk φ.schemeHom φ.fac_structure
  have ha : a ≫ q.hom = p.hom := φ.fac_hom
  letI : IsAffine q.overObj.left := by
    change IsAffine (Spec (.of q.K))
    infer_instance
  letI : AlgebraicGeometry.QuasiCompact φ.schemeHom :=
    HasAffineProperty.iff_of_isAffine.mpr
      (inferInstance : CompactSpace (Spec (.of p.K)))
  letI : QuasiCompact a := by
    apply (quasiCompact_ofOverMap_iff
      (Over.homMk φ.schemeHom φ.fac_structure : p.overObj ⟶ q.overObj)).mpr
    change AlgebraicGeometry.QuasiCompact φ.schemeHom
    infer_instance
  have hp : IsPullback (fieldFiberι f p) (fieldFiberToSpec f p) f (a ≫ q.hom) := by
    rw [ha]
    exact fieldFiber_isPullback f p
  have hs := hp.of_right' (fieldFiber_isPullback f q)
  letI : IsQuasiCompact (fieldFiber f p) := QuasiCompact.spec hs
  letI : CompactSpace (Points (fieldFiber f p)) :=
    (isQuasiCompact_iff_compactSpace _).mp inferInstance
  letI : DiscreteTopology (Points (fieldFiber f p)) :=
    ((tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p).out 0 3).mpr
      (quasiFiniteAt_fiberOver_of_isDecent_finite f p (Set.toFinite _))
  exact finite_of_compact_of_discrete

/-- For a locally finite-type morphism with T0 field-valued fibre, it has discrete
points if and only if its topological Krull dimension is at most zero. -/
theorem discreteTopology_fieldFiber_iff_topologicalKrullDim_le_zero
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (p : FieldValuedPoint Y) [T0Space (Points (fieldFiber f p))] :
    DiscreteTopology (Points (fieldFiber f p)) ↔
      topologicalKrullDim (Points (fieldFiber f p)) ≤ 0 := by
  have h := (tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p).out 0 1
  exact h.trans ⟨fun hdim => hdim.2, fun hdim => ⟨inferInstance, hdim⟩⟩

/-- For a locally finite-type morphism with T0 field-valued fibre, it has topological
Krull dimension at most zero if and only if its étale-local dimension is at most zero. -/
theorem topologicalKrullDim_fieldFiber_le_zero_iff_dimension_le_zero
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (p : FieldValuedPoint Y) [T0Space (Points (fieldFiber f p))] :
    topologicalKrullDim (Points (fieldFiber f p)) ≤ 0 ↔
      dimension (fieldFiber f p) ≤ 0 := by
  have h := (tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p).out 1 2
  exact (show topologicalKrullDim (Points (fieldFiber f p)) ≤ 0 ↔
      T0Space (Points (fieldFiber f p)) ∧
        topologicalKrullDim (Points (fieldFiber f p)) ≤ 0 from
    ⟨fun hdim => ⟨inferInstance, hdim⟩, fun hdim => hdim.2⟩).trans h

/-- A field-valued fibre of a locally finite-type morphism has étale-local
dimension at most zero if and only if the morphism is quasi-finite at every point
over its represented point. -/
theorem dimension_fieldFiber_le_zero_iff_quasiFiniteAt_fiberOver
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (p : FieldValuedPoint Y) :
    dimension (fieldFiber f p) ≤ 0 ↔
      ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x :=
  (tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p).out 2 3

/-- Quasi-finiteness at every point mapping to a represented point is
equivalent to quasi-finiteness at every member of its set-theoretic fibre. -/
theorem quasiFiniteAt_fiberOver_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    (∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x) ↔
      ∀ x ∈ fiberOver f (Points.mk p), QuasiFiniteAt f x :=
  Iff.rfl

/-- The structure morphism of a field-valued fibre of a locally finite-type
morphism is locally quasi-finite if and only if the fibre has discrete points. -/
theorem locallyQuasiFinite_fieldFiberToSpec_iff {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) :
    LocallyQuasiFinite (fieldFiberToSpec f p) ↔
      DiscreteTopology (Points (fieldFiber f p)) := by
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  exact (tfae_discrete_dimension_locallyQuasiFinite (fieldFiberToSpec f p)).out 3 0

/-- The structure morphism of a field-valued fibre of a locally finite-type
morphism is locally quasi-finite if and only if the original morphism is
quasi-finite at every point over its represented point. -/
theorem locallyQuasiFinite_fieldFiberToSpec_iff_quasiFiniteAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) :
    LocallyQuasiFinite (fieldFiberToSpec f p) ↔
      ∀ x : Points X, Points.map f x = Points.mk p → QuasiFiniteAt f x :=
  (locallyQuasiFinite_fieldFiberToSpec_iff f p).trans
    ((tfae_fieldFiber_discrete_dimension_quasiFiniteAt f p).out 0 3)

/-- For a locally finite-type morphism with decent target, the set-theoretic
fibre is discrete if and only if a field-valued fibre over a representative is discrete. -/
theorem discreteTopology_fiberOver_iff_discreteTopology_fieldFiber
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsDecent Y] (p : FieldValuedPoint Y) :
    DiscreteTopology (fiberOver f (Points.mk p)) ↔
      DiscreteTopology (Points (fieldFiber f p)) :=
  (tfae_fiberOver_of_isDecent f p).out 0 2

/-- A finite set-theoretic fibre of a locally finite-type morphism between
decent algebraic spaces has discrete topology. -/
instance discreteTopology_fiberOver_of_isDecent_finite {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent X]
    [IsDecent Y] (p : FieldValuedPoint Y)
    [Finite (fiberOver f (Points.mk p))] :
    DiscreteTopology (fiberOver f (Points.mk p)) := by
  exact ((tfae_fiberOver_of_isDecent f p).out 0 5).mpr
    (quasiFiniteAt_fiberOver_of_isDecent_finite f p (Set.toFinite _))

/-- For a locally finite-type morphism between decent algebraic spaces, a
finite set-theoretic fibre gives discrete points in every field-valued fibre
over a representative. -/
instance discreteTopology_fieldFiber_of_finite_fiberOver {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent X]
    [IsDecent Y] (p : FieldValuedPoint Y)
    [Finite (fiberOver f (Points.mk p))] :
    DiscreteTopology (Points (fieldFiber f p)) := by
  exact ((tfae_fiberOver_of_isDecent f p).out 2 5).mpr
    (quasiFiniteAt_fiberOver_of_isDecent_finite f p (Set.toFinite _))

/-- For a locally finite-type morphism of algebraic spaces and a compatible
point of a field-valued fibre, isolation, closedness with no nontrivial incoming
specialization, vanishing étale-local dimension, and quasi-finiteness at the
image point are equivalent. -/
theorem tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) (x : Points X) (xtilde : Points (fieldFiber f p))
    (hxtilde : Points.map (fieldFiberι f p) xtilde = x) :
    List.TFAE
      [ IsOpen ({xtilde} : Set (Points (fieldFiber f p)))
      , (IsClosed ({xtilde} : Set (Points (fieldFiber f p))) ∧
          (∀ xtilde' : Points (fieldFiber f p),
            Specializes xtilde' xtilde → xtilde' = xtilde))
      , dimensionAt xtilde = (0 : WithBot ℕ∞)
      , QuasiFiniteAt f x ] := by
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  have h := tfae_isClosed_specializes_isOpen_dimensionAt_quasiFiniteAt
    (fieldFiberToSpec f p) xtilde
  have hbase : QuasiFiniteAt (fieldFiberToSpec f p) xtilde ↔ QuasiFiniteAt f x := by
    simpa only [hxtilde] using
      quasiFiniteAt_iff_of_isPullback (fieldFiberι f p) (fieldFiberToSpec f p)
        f p.hom (fieldFiber_isPullback f p) xtilde
  apply List.tfae_of_forall (QuasiFiniteAt f x)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact (h.out 1 3).trans hbase
  · exact (h.out 0 3).trans hbase
  · exact (h.out 2 3).trans hbase
  · exact Iff.rfl

/-- For a decent, locally finite-type morphism of algebraic spaces, a point
of a field-valued fibre with local topological Krull dimension zero is isolated. -/
theorem isOpen_fieldFiber_of_topologicalKrullDimAt_eq_zero {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [Decent f]
    (p : FieldValuedPoint Y) (xtilde : Points (fieldFiber f p))
    (hdim : topologicalKrullDimAt xtilde = (0 : WithBot ℕ∞)) :
    IsOpen ({xtilde} : Set (Points (fieldFiber f p))) := by
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  letI : IsDecent (fieldFiber f p) := Decent.spec (fieldFiber_isPullback f p).flip
  exact ((tfae_topologicalKrullDimAt_isClosed_isOpen_dimensionAt_quasiFiniteAt
    (fieldFiberToSpec f p) xtilde).out 0 2).mp hdim

/-- For a locally finite-type morphism with decent target, isolation and
closedness with no nontrivial incoming specialization in the set-theoretic fibre
are equivalent to the corresponding conditions at any compatible point of a
field-valued fibre, to vanishing étale-local dimension there, and to
quasi-finiteness at the image point. -/
theorem tfae_fiberOver_isOpen_of_isDecent {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent Y]
    (p : FieldValuedPoint Y) (x : Points X) (xtilde : Points (fieldFiber f p))
    (hx : Points.map f x = Points.mk p)
    (hxtilde : Points.map (fieldFiberι f p) xtilde = x) :
    List.TFAE
      [ IsOpen ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p)))
      , (IsClosed ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ∧
          (∀ x' : fiberOver f (Points.mk p),
            Specializes x' ⟨x, hx⟩ → x' = ⟨x, hx⟩))
      , IsOpen ({xtilde} : Set (Points (fieldFiber f p)))
      , (IsClosed ({xtilde} : Set (Points (fieldFiber f p))) ∧
          (∀ xtilde' : Points (fieldFiber f p),
            Specializes xtilde' xtilde → xtilde' = xtilde))
      , dimensionAt xtilde = (0 : WithBot ℕ∞)
      , QuasiFiniteAt f x ] := by
  obtain ⟨q, hqc, hm, hq⟩ := IsDecent.spec Y (Points.mk p)
  letI := hqc
  letI := hm
  have hxq : x ∈ fiberOver f (Points.mk q) :=
    (mem_fiberOver_iff f).mpr (hx.trans hq.symm)
  obtain ⟨t, _, ht⟩ := surjOn_pointsMap_fieldFiberι f q hxq
  let g := fun t : Points (fieldFiber f q) =>
    (⟨Points.map (fieldFiberι f q) t,
      ((mem_fiberOver_iff f).mp
        (mapsTo_fieldFiberι_fiberOver f q (Set.mem_univ t))).trans hq⟩ :
          fiberOver f (Points.mk p))
  have he : IsHomeomorph g := fieldFiberToFiberOver_isHomeomorph f q (Points.mk p) hq
  have hpre : g ⁻¹' {g t} = {t} := by
    ext t'
    exact he.injective.eq_iff
  have hq' := tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f q x t ht
  have hp := tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f p x xtilde hxtilde
  have hopen : IsOpen ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ↔
      QuasiFiniteAt f x := by
    have heq : g t = ⟨x, hx⟩ := Subtype.ext ht
    have hh := he.isQuotientMap.isOpen_preimage (s := {g t})
    rw [hpre] at hh
    have hh' := hh.symm.trans (hq'.out 0 3)
    simpa only [heq] using hh'
  have hclosed :
      (IsClosed ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ∧
        ∀ x' : fiberOver f (Points.mk p), Specializes x' ⟨x, hx⟩ → x' = ⟨x, hx⟩) ↔
      QuasiFiniteAt f x := by
    have heq : g t = ⟨x, hx⟩ := Subtype.ext ht
    have hh := (singleton_conditions_iff_of_isHomeomorph he t).trans (hq'.out 1 3)
    simpa only [heq] using hh
  apply List.tfae_of_forall (QuasiFiniteAt f x)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hopen
  · exact hclosed
  · exact hp.out 0 3
  · exact hp.out 1 3
  · exact hp.out 2 3
  · exact Iff.rfl

/-- For a locally finite-type morphism between decent algebraic spaces,
vanishing local topological Krull dimension, isolation, and closedness with no
nontrivial incoming specialization in the set-theoretic fibre and in a
field-valued fibre are equivalent to vanishing étale-local dimension at a
compatible fibre point and to quasi-finiteness at its image. -/
theorem tfae_fiberOver_isOpen_of_isDecent_source_target {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent X]
    [IsDecent Y] (p : FieldValuedPoint Y) (x : Points X)
    (xtilde : Points (fieldFiber f p)) (hx : Points.map f x = Points.mk p)
    (hxtilde : Points.map (fieldFiberι f p) xtilde = x) :
    List.TFAE
      [ topologicalKrullDimAt (⟨x, hx⟩ : fiberOver f (Points.mk p)) =
          (0 : WithBot ℕ∞)
      , IsOpen ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p)))
      , (IsClosed ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ∧
          (∀ x' : fiberOver f (Points.mk p),
            Specializes x' ⟨x, hx⟩ → x' = ⟨x, hx⟩))
      , topologicalKrullDimAt xtilde = (0 : WithBot ℕ∞)
      , IsOpen ({xtilde} : Set (Points (fieldFiber f p)))
      , (IsClosed ({xtilde} : Set (Points (fieldFiber f p))) ∧
          (∀ xtilde' : Points (fieldFiber f p),
            Specializes xtilde' xtilde → xtilde' = xtilde))
      , dimensionAt xtilde = (0 : WithBot ℕ∞)
      , QuasiFiniteAt f x ] := by
  obtain ⟨q, hqc, hm, hq⟩ := IsDecent.spec Y (Points.mk p)
  letI := hqc
  letI := hm
  have hxq : x ∈ fiberOver f (Points.mk q) :=
    (mem_fiberOver_iff f).mpr (hx.trans hq.symm)
  obtain ⟨t, _, ht⟩ := surjOn_pointsMap_fieldFiberι f q hxq
  let g := fun t : Points (fieldFiber f q) =>
    (⟨Points.map (fieldFiberι f q) t,
      ((mem_fiberOver_iff f).mp
        (mapsTo_fieldFiberι_fiberOver f q (Set.mem_univ t))).trans hq⟩ :
          fiberOver f (Points.mk p))
  have he : IsHomeomorph g := fieldFiberToFiberOver_isHomeomorph f q (Points.mk p) hq
  letI : LocallyOfFiniteType (fieldFiberToSpec f q) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f q) inferInstance
  letI : IsDecent (fieldFiber f q) := Decent.spec (fieldFiber_isPullback f q).flip
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  letI : IsDecent (fieldFiber f p) := Decent.spec (fieldFiber_isPullback f p).flip
  have hp := tfae_fiberOver_isOpen_of_isDecent f p x xtilde hx hxtilde
  have hdim : topologicalKrullDimAt (⟨x, hx⟩ : fiberOver f (Points.mk p)) = 0 ↔
      QuasiFiniteAt f x := by
    have heq : g t = ⟨x, hx⟩ := Subtype.ext ht
    have hdim := topologicalKrullDimAt_eq_of_isOpenEmbedding
      (he.isEmbedding.isOpenEmbedding_of_surjective he.surjective) t
    have hqt :=
      ((tfae_topologicalKrullDimAt_isClosed_isOpen_dimensionAt_quasiFiniteAt
        (fieldFiberToSpec f q) t).out 0 3).trans
          ((tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f q x t ht).out 2 3)
    rw [← hdim] at hqt
    simpa only [heq] using hqt
  have hdim' : topologicalKrullDimAt xtilde = 0 ↔ QuasiFiniteAt f x :=
    ((tfae_topologicalKrullDimAt_isClosed_isOpen_dimensionAt_quasiFiniteAt
      (fieldFiberToSpec f p) xtilde).out 0 3).trans (hp.out 4 5)
  apply List.tfae_of_forall (QuasiFiniteAt f x)
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdim
  · exact hp.out 0 5
  · exact hp.out 1 5
  · exact hdim'
  · exact hp.out 2 5
  · exact hp.out 3 5
  · exact hp.out 4 5
  · exact Iff.rfl

/-- For a locally finite-type morphism of algebraic spaces, a point of a
field-valued fibre is isolated if and only if it is closed and has no nontrivial
incoming specialization. -/
theorem isOpen_singleton_fieldFiber_iff_isClosed_specializes {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) (xtilde : Points (fieldFiber f p)) :
    IsOpen ({xtilde} : Set (Points (fieldFiber f p))) ↔
      IsClosed ({xtilde} : Set (Points (fieldFiber f p))) ∧
        ∀ xtilde' : Points (fieldFiber f p),
          Specializes xtilde' xtilde → xtilde' = xtilde :=
  (tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f p
    (Points.map (fieldFiberι f p) xtilde) xtilde rfl).out 0 1

/-- For a locally finite-type morphism of algebraic spaces, a point of a
field-valued fibre is isolated if and only if the étale-local dimension there
vanishes. -/
theorem isOpen_singleton_fieldFiber_iff_dimensionAt_eq_zero {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) (xtilde : Points (fieldFiber f p)) :
    IsOpen ({xtilde} : Set (Points (fieldFiber f p))) ↔
      dimensionAt xtilde = (0 : WithBot ℕ∞) :=
  (tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f p
    (Points.map (fieldFiberι f p) xtilde) xtilde rfl).out 0 2

/-- For a locally finite-type morphism of algebraic spaces, the étale-local
dimension of a field-valued fibre at a lift of `x` vanishes if and only if `f`
is quasi-finite at `x`. -/
theorem dimensionAt_fieldFiber_eq_zero_iff_quasiFiniteAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (p : FieldValuedPoint Y) (x : Points X) (xtilde : Points (fieldFiber f p))
    (hxtilde : Points.map (fieldFiberι f p) xtilde = x) :
    dimensionAt xtilde = (0 : WithBot ℕ∞) ↔ QuasiFiniteAt f x :=
  (tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f p x xtilde hxtilde).out 2 3

/-- If `Y` is decent, a point of the set-theoretic fibre is isolated if and only
if it is closed in that fibre and has no nontrivial incoming specialization. -/
theorem isOpen_singleton_fiberOver_iff_isClosed_specializes {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDecent Y]
    (p : FieldValuedPoint Y) (x : Points X)
    (hx : Points.map f x = Points.mk p) :
    IsOpen ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ↔
      IsClosed ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ∧
        ∀ x' : fiberOver f (Points.mk p),
          Specializes x' ⟨x, hx⟩ → x' = ⟨x, hx⟩ := by
  obtain ⟨xtilde, _, hxtilde⟩ :=
    (surjOn_pointsMap_fieldFiberι f p) ((mem_fiberOver_iff f).mpr hx)
  exact (tfae_fiberOver_isOpen_of_isDecent f p x xtilde hx hxtilde).out 0 1

/-- If `Y` is decent, a point of the set-theoretic fibre is isolated if and only
if the corresponding point of the field-valued fibre is isolated. -/
theorem isOpen_singleton_fiberOver_iff_isOpen_singleton_fieldFiber
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsDecent Y] (p : FieldValuedPoint Y)
    (x : Points X) (xtilde : Points (fieldFiber f p))
    (hx : Points.map f x = Points.mk p)
    (hxtilde : Points.map (fieldFiberι f p) xtilde = x) :
    IsOpen ({⟨x, hx⟩} : Set (fiberOver f (Points.mk p))) ↔
      IsOpen ({xtilde} : Set (Points (fieldFiber f p))) :=
  (tfae_fiberOver_isOpen_of_isDecent f p x xtilde hx hxtilde).out 0 2

/-- If `X` and `Y` are decent, vanishing of the local topological Krull dimension
of the set-theoretic fibre at `x` is equivalent to quasi-finiteness of `f` at
`x`. -/
theorem topologicalKrullDimAt_fiberOver_eq_zero_iff_quasiFiniteAt
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsDecent X] [IsDecent Y]
    (p : FieldValuedPoint Y) (x : Points X)
    (hx : Points.map f x = Points.mk p) :
    topologicalKrullDimAt (⟨x, hx⟩ : fiberOver f (Points.mk p)) =
        (0 : WithBot ℕ∞) ↔
      QuasiFiniteAt f x := by
  obtain ⟨xtilde, _, hxtilde⟩ :=
    (surjOn_pointsMap_fieldFiberι f p) ((mem_fiberOver_iff f).mpr hx)
  exact (tfae_fiberOver_isOpen_of_isDecent_source_target f p x xtilde hx hxtilde).out 0 7

end AlgebraicGeometry.AlgebraicSpace
