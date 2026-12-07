module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.QuasiFinite

/-!
# Quasi-finite locus of a morphism of algebraic spaces

For a locally of finite type morphism of algebraic spaces, the set of points
at which the morphism is quasi-finite is open, and this locus commutes with
base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

private theorem quasiFiniteLocus_finiteType_comp_open {S : Scheme.{u}}
    {X Y U : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (i : U ⟶ X) (hi : IsOpenImmersion i) : LocallyOfFiniteType (i ≫ f) := by
  constructor
  intro V W a b h ha hb hw
  exact LocallyOfFiniteType.of_etale (a ≫ i) b h
    (Etale.chart_comp_openImmersion hi a ha) hb
    (by
      ext T t
      exact congrArg (fun k => k.app T t) hw)

/-- For a locally finite-type morphism, the open-neighbourhood definition of
pointwise quasi-finiteness is equivalent to the zero-dimensional fibre bound. -/
theorem quasiFiniteAt_iff_fiberDimensionAt_le_zero {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : Points X) : QuasiFiniteAt f x ↔ fiberDimensionAt f x ≤ (0 : WithBot ℕ∞) := by
  constructor
  · rintro ⟨Z, i, hi, ⟨z, rfl⟩, hf⟩
    letI : LocallyOfFiniteType (i ≫ f) := quasiFiniteLocus_finiteType_comp_open f i hi
    have hchart : LocallyOfFiniteType (i ≫ f) ∧ LocallyQuasiFinite (i ≫ f) ↔
        LocallyQuasiFinite.existsEtaleSquare (i ≫ f) :=
      (locallyQuasiFinite_tfae.{u, u} (i ≫ f)).out 0 7
    obtain ⟨U, V, a, b, h, ha, hb, hw, hs, ht, hq⟩ :=
      hchart.mp ⟨inferInstance, hf⟩
    obtain ⟨z', hz'⟩ := hs.map_surjective z
    obtain ⟨u, rfl⟩ := (ofOver.pointsEquiv U).surjective z'
    letI : AlgebraicGeometry.LocallyOfFiniteType h.left := ht
    letI : AlgebraicGeometry.LocallyQuasiFinite h.left := hq
    have hw' : (a ≫ i) ≫ f = ofOverMap h ≫ b := by
      simpa only [Category.assoc] using hw
    have hx : Points.mapOfOver (a ≫ i) u = Points.map i z := by
      change Points.map (a ≫ i) (ofOver.pointsEquiv U u) = _
      rw [Points.map_comp, hz']
    rw [fiberDimensionAt_eq f (a ≫ i) b h
      (Etale.chart_comp_openImmersion hi a ha) hb hw' u hx]
    exact le_of_eq ((Scheme.Hom.quasiFiniteAt_iff_fiberDimensionAt_eq_zero h.left u).mp
      (h.left.quasiFiniteAt u))
  · intro hx
    have hopen : IsOpen (fiberDimensionLELocus f 0) :=
      isOpen_fiberDimensionLELocus f 0 (fun U p hp hs =>
        (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap)
    let W : TopologicalSpace.Opens (Points X) := ⟨fiberDimensionLELocus f 0, hopen⟩
    let Z := OpenSubspace.Construction.space X W
    let i : Z ⟶ X := OpenSubspace.Construction.ι X W
    have hi : IsOpenImmersion i := OpenSubspace.Construction.inclusion_isOpenImmersion X W
    have hrange : Set.range (Points.map i) = fiberDimensionLELocus f 0 :=
      OpenSubspace.Construction.inclusion_range X W
    refine ⟨Z, i, hi, hrange.symm ▸ hx, ?_⟩
    constructor
    intro U V a b h ha hb hw
    have hw' : (a ≫ i) ≫ f = ofOverMap h ≫ b := by
      ext T t
      exact congrArg (fun k => k.app T t) hw
    letI : AlgebraicGeometry.LocallyOfFiniteType h.left :=
      LocallyOfFiniteType.of_etale (a ≫ i) b h
        (Etale.chart_comp_openImmersion hi a ha) hb
        (by
          ext T t
          exact congrArg (fun k => k.app T t) hw')
    refine ((Scheme.Hom.FiniteType.locallyQuasiFinite_iff_forall_quasiFiniteAt h.left).mpr
      ?_).2
    intro u
    refine ⟨(Scheme.Hom.locallyOfFiniteType_iff_forall_finiteTypeAt h.left).mp
      inferInstance u, ?_⟩
    apply (Scheme.Hom.quasiFiniteAt_iff_fiberDimensionAt_eq_zero h.left u).mpr
    apply le_antisymm
    · have hu : Points.mapOfOver (a ≫ i) u ∈ fiberDimensionLELocus f 0 := by
        rw [← hrange]
        exact ⟨Points.mapOfOver a u, by
          change Points.map i (Points.map a (ofOver.pointsEquiv U u)) =
            Points.map (a ≫ i) (ofOver.pointsEquiv U u)
          rw [Points.map_comp]⟩
      change fiberDimensionAt f (Points.mapOfOver (a ≫ i) u) ≤ (0 : WithBot ℕ∞) at hu
      rwa [fiberDimensionAt_eq f (a ≫ i) b h
        (Etale.chart_comp_openImmersion hi a ha) hb hw' u rfl] at hu
    · exact topologicalKrullDimAt_nonneg (h.left.asFiber u)

/-- The set of points at which a locally of finite type morphism of algebraic
spaces is quasi-finite is open. -/
theorem isOpen_quasiFiniteAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] : IsOpen (setOf (QuasiFiniteAt f)) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  obtain ⟨U, i, hi, hx, hf⟩ := hx
  let W : OpenSubspace X := ⟨U, i, hi⟩
  exact Filter.mem_of_superset ((OpenSubspace.isOpen_pointsSet W).mem_nhds hx)
    (fun y hy => ⟨U, i, hi, hy, hf⟩)

/-- In a cartesian square, the quasi-finite locus of the base-changed morphism
is the preimage of the original quasi-finite locus. -/
theorem quasiFiniteAt_locus_eq_preimage_of_isPullback {S : Scheme.{u}}
    {X Y X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) [LocallyOfFiniteType f] :
    setOf (QuasiFiniteAt f') = Points.map g' ⁻¹' setOf (QuasiFiniteAt f) := by
  letI : LocallyOfFiniteType f' := LocallyOfFiniteType.of_isPullback hpb inferInstance
  apply Set.ext
  intro x'
  change QuasiFiniteAt f' x' ↔ QuasiFiniteAt f (Points.map g' x')
  rw [quasiFiniteAt_iff_fiberDimensionAt_le_zero,
    quasiFiniteAt_iff_fiberDimensionAt_le_zero,
    fiberDimensionAt_eq_of_isPullback f g g' f' hpb x']

/-- The quasi-finite locus of `pullback.snd f g` is the preimage of the
quasi-finite locus of `f` along `pullback.fst f g`. -/
theorem quasiFiniteAt_locus_pullback_snd {S : Scheme.{u}}
    {X Y Y' : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (g : Y' ⟶ Y) [HasPullback f g] :
    setOf (QuasiFiniteAt (pullback.snd f g)) =
      Points.map (pullback.fst f g) ⁻¹' setOf (QuasiFiniteAt f) := by
  exact quasiFiniteAt_locus_eq_preimage_of_isPullback
    (pullback.fst f g) (pullback.snd f g) f g (IsPullback.of_hasPullback f g)

/-- The open subspace of points at which a locally finite-type morphism is quasi-finite. -/
noncomputable abbrev quasiFiniteLocus {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] : OpenSubspace X :=
  let W : TopologicalSpace.Opens (Points X) :=
    ⟨setOf (QuasiFiniteAt f), isOpen_quasiFiniteAt f⟩
  { X := OpenSubspace.Construction.space X W
    ι := OpenSubspace.Construction.ι X W
    isOpenImmersion := OpenSubspace.Construction.inclusion_isOpenImmersion X W }

/-- A point lies in the quasi-finite locus if and only if it lies in the
relative-dimension-zero locus. -/
theorem mem_quasiFiniteLocus {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : Points X) :
    x ∈ Set.range (Points.map (quasiFiniteLocus f).ι) ↔ x ∈ fiberDimensionLELocus f 0 := by
  change x ∈ Set.range (Points.map (OpenSubspace.Construction.ι X
    ⟨setOf (QuasiFiniteAt f), isOpen_quasiFiniteAt f⟩)) ↔ _
  rw [OpenSubspace.Construction.inclusion_range]
  exact quasiFiniteAt_iff_fiberDimensionAt_le_zero f x

/-- A point lies in the quasi-finite locus if and only if the morphism has
relative dimension at most zero there. -/
theorem mem_quasiFiniteLocus_iff_relativeDimensionLEAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : Points X) :
    x ∈ Set.range (Points.map (quasiFiniteLocus f).ι) ↔ RelativeDimensionLEAt f 0 x := by
  exact (mem_quasiFiniteLocus f x).trans
    (mem_fiberDimensionLELocus_iff_relativeDimensionLEAt f 0 x)

/-- A point lies in the quasi-finite locus if and only if the morphism is
quasi-finite at that point. -/
theorem mem_quasiFiniteLocus_iff_quasiFiniteAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : Points X) :
    x ∈ Set.range (Points.map (quasiFiniteLocus f).ι) ↔ QuasiFiniteAt f x := by
  change x ∈ Set.range (Points.map (OpenSubspace.Construction.ι X
    ⟨setOf (QuasiFiniteAt f), isOpen_quasiFiniteAt f⟩)) ↔ _
  rw [OpenSubspace.Construction.inclusion_range]
  rfl

/-- In a cartesian square, a locally of finite type morphism is quasi-finite at
the image of a point if and only if the base-changed morphism is quasi-finite
at that point. -/
theorem quasiFiniteAt_iff_of_isPullback {S : Scheme.{u}}
    {X Y X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) [LocallyOfFiniteType f]
    (x' : Points X') :
    QuasiFiniteAt f' x' ↔ QuasiFiniteAt f (Points.map g' x') :=
  by
    letI : LocallyOfFiniteType f' :=
      LocallyOfFiniteType.of_isPullback hpb inferInstance
    have criterion (A B : AlgebraicSpace S) (h : A ⟶ B)
        [LocallyOfFiniteType h] (a : Points A) :
        QuasiFiniteAt h a ↔ fiberDimensionAt h a ≤ (0 : WithBot ℕ∞) := by
      exact (mem_quasiFiniteLocus_iff_quasiFiniteAt h a).symm.trans
        (mem_quasiFiniteLocus h a)
    rw [criterion, criterion, fiberDimensionAt_eq_of_isPullback f g g' f' hpb x']

/-- Any open immersion along which a morphism is locally quasi-finite has
point image contained in its quasi-finite locus. -/
theorem quasiFiniteLocus_maximal {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {U : AlgebraicSpace S} (i : U ⟶ X)
    [IsOpenImmersion i] (hf : LocallyQuasiFinite (i ≫ f)) :
    Set.range (Points.map i) ⊆ Set.range (Points.map (quasiFiniteLocus f).ι) := by
  intro x hx
  exact (mem_quasiFiniteLocus_iff_quasiFiniteAt f x).mpr
    ⟨U, i, inferInstance, hx, hf⟩

/-- The quasi-finite locus of a locally quasi-finite morphism contains every point. -/
theorem quasiFiniteLocus_pointsSet_eq_univ {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] :
    Set.range (Points.map (quasiFiniteLocus f).ι) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply (mem_quasiFiniteLocus_iff_quasiFiniteAt f x).mpr
  refine ⟨X, 𝟙 X, inferInstance, ⟨x, ?_⟩, ?_⟩
  · simp only [Points.map_id]
  · simpa only [Category.id_comp] using (inferInstance : LocallyQuasiFinite f)

/-- The quasi-finite locus of a canonical pullback projection is the preimage
of the quasi-finite locus along the other projection. -/
theorem quasiFiniteLocus_pullback_snd {S : Scheme.{u}}
    {X Y Y' : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (g : Y' ⟶ Y) [HasPullback f g] :
    Set.range (Points.map (quasiFiniteLocus (pullback.snd f g)).ι) =
      Points.map (pullback.fst f g) ⁻¹'
        Set.range (Points.map (quasiFiniteLocus f).ι) := by
  apply Set.ext
  intro x
  exact (mem_quasiFiniteLocus_iff_quasiFiniteAt (pullback.snd f g) x).trans
    ((quasiFiniteAt_iff_of_isPullback (pullback.fst f g) (pullback.snd f g)
      f g (IsPullback.of_hasPullback f g) x).trans
      (mem_quasiFiniteLocus_iff_quasiFiniteAt f _).symm)

/-- Restriction to the quasi-finite locus is locally quasi-finite, and the
relative dimension at every point outside that locus is at least one. -/
theorem locallyQuasiFinite_quasiFiniteLocus {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] :
    LocallyQuasiFinite ((quasiFiniteLocus f).ι ≫ f) ∧
      ∀ x : Points X, x ∉ Set.range (Points.map (quasiFiniteLocus f).ι) →
        (1 : WithBot ℕ∞) ≤ fiberDimensionAt f x := by
  have finiteType_open {A B C : AlgebraicSpace S} (h : A ⟶ B)
      [LocallyOfFiniteType h] (i : C ⟶ A) (hi : IsOpenImmersion i) :
      LocallyOfFiniteType (i ≫ h) := by
    constructor
    intro U V a b k ha hb hw
    exact LocallyOfFiniteType.of_etale (a ≫ i) b k
      (Etale.chart_comp_openImmersion hi a ha) hb
      (by
        ext T t
        exact congrArg (fun k => k.app T t) hw)
  let W := quasiFiniteLocus f
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  letI : LocallyOfFiniteType (W.ι ≫ f) := finiteType_open f W.ι inferInstance
  constructor
  · have ht := (locallyQuasiFinite_tfae.{u, u} (W.ι ≫ f)).out 0 1
    refine (ht.mpr ?_).2
    intro z
    obtain ⟨U, i, hi, ⟨x, hx⟩, hf⟩ :=
      (mem_quasiFiniteLocus_iff_quasiFiniteAt f (Points.map W.ι z)).mp ⟨z, rfl⟩
    letI : IsOpenImmersion i := hi
    let a := pullback.fst i W.ι
    let j := pullback.snd i W.ι
    have sq : IsPullback a j i W.ι := IsPullback.of_hasPullback i W.ι
    obtain ⟨z', _, hz'⟩ := Points.exists_of_map_eq sq x z hx
    have hj : IsOpenImmersion j := MorphismProperty.of_isPullback sq hi
    have ha : IsOpenImmersion a :=
      MorphismProperty.of_isPullback sq.flip W.isOpenImmersion
    letI : Etale a := ⟨fun b hb => Etale.chart_comp_openImmersion ha b hb⟩
    refine ⟨pullback i W.ι, j, hj, ⟨z', hz'⟩,
      finiteType_open (W.ι ≫ f) j hj, ?_⟩
    have hq := LocallyQuasiFinite.precomp_etale hf a
    have hw : j ≫ (W.ι ≫ f) = a ≫ (i ≫ f) := by
      rw [← Category.assoc, ← sq.w, Category.assoc]
    exact hw.symm ▸ hq
  · intro x hx
    have hdim : ¬ fiberDimensionAt f x ≤ (0 : WithBot ℕ∞) := by
      intro h
      exact hx ((mem_quasiFiniteLocus f x).mpr h)
    simpa only [Nat.cast_zero, zero_add] using
      (ENat.WithBot.add_one_le_iff (n := 0)).mpr (lt_of_not_ge hdim)

/-- In any cartesian square, the quasi-finite locus of the base-changed
morphism is the preimage of the original quasi-finite locus. -/
theorem quasiFiniteLocus_pointsSet_eq_preimage_of_isPullback {S : Scheme.{u}}
    {X Y X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) [LocallyOfFiniteType f]
    [LocallyOfFiniteType f'] :
    Set.range (Points.map (quasiFiniteLocus f').ι) =
      Points.map g' ⁻¹' Set.range (Points.map (quasiFiniteLocus f).ι) := by
  apply Set.ext
  intro x
  exact (mem_quasiFiniteLocus_iff_quasiFiniteAt f' x).trans
    ((quasiFiniteAt_iff_of_isPullback g' f' f g hpb x).trans
      (mem_quasiFiniteLocus_iff_quasiFiniteAt f _).symm)

end AlgebraicGeometry.AlgebraicSpace
