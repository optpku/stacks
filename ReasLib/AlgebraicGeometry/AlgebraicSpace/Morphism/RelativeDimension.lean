module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberStalkDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ResidueFieldTrdeg
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.FiniteType

/-!
# Relative dimension of morphisms of algebraic spaces

A morphism of algebraic spaces has relative dimension at most `d`, or equal to
`d`, when the local topological Krull dimension of an étale-local
scheme-theoretic fibre is bounded by, or equal to, `d` at every point of the
source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces has relative dimension at most
`d` at a point `x` of `X` if some étale scheme square over `f` has
scheme-theoretic fibre of local topological Krull dimension at most `d` at a
point of `U` mapping to `x`. -/
def RelativeDimensionLEAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) (x : Points X) : Prop :=
  ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (u : U.left),
    (over (@AlgebraicGeometry.Etale)).presheaf a ∧
      (over (@AlgebraicGeometry.Etale)).presheaf b ∧
        a ≫ f = ofOverMap h ≫ b ∧
          Points.map a (ofOver.pointsEquiv U u) = x ∧
            topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞)

/-- Relative dimension at most `d` at a point is the existence of an étale
scheme presentation whose scheme-theoretic fibre has local topological Krull
dimension at most `d` at a germ mapping to that point. -/
theorem relativeDimensionLEAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) (x : Points X) :
    RelativeDimensionLEAt f d x ↔
      ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
        (u : U.left),
        (over (@AlgebraicGeometry.Etale)).presheaf a ∧
          (over (@AlgebraicGeometry.Etale)).presheaf b ∧
            a ≫ f = ofOverMap h ≫ b ∧
              Points.map a (ofOver.pointsEquiv U u) = x ∧
                topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞) :=
  Iff.rfl

namespace RelativeDimensionLEAt

/-- An étale scheme square over `f` whose scheme-theoretic fibre has local
topological Krull dimension at most `d` at a germ mapping to `x` witnesses the
pointwise bound at `x`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ}
    {x : Points X} {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y}
    {h : U ⟶ V} {u : U.left}
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x)
    (hu : topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞)) :
    RelativeDimensionLEAt f d x :=
  ⟨U, V, a, b, h, u, ha, hb, w, hx, hu⟩

end RelativeDimensionLEAt

/-- A morphism `f : X ⟶ Y` of algebraic spaces has relative dimension `d` at a
point `x` of `X` if some étale scheme square over `f` has scheme-theoretic fibre
of local topological Krull dimension exactly `d` at a point of `U` mapping to
`x`. -/
def RelativeDimensionEqAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ∞) (x : Points X) : Prop :=
  ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (u : U.left),
    (over (@AlgebraicGeometry.Etale)).presheaf a ∧
      (over (@AlgebraicGeometry.Etale)).presheaf b ∧
        a ≫ f = ofOverMap h ≫ b ∧
          Points.map a (ofOver.pointsEquiv U u) = x ∧
            topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞)

/-- Relative dimension `d` at a point is the existence of an étale scheme
presentation whose scheme-theoretic fibre has local topological Krull dimension
`d` at a germ mapping to that point. -/
theorem relativeDimensionEqAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ∞) (x : Points X) :
    RelativeDimensionEqAt f d x ↔
      ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
        (u : U.left),
        (over (@AlgebraicGeometry.Etale)).presheaf a ∧
          (over (@AlgebraicGeometry.Etale)).presheaf b ∧
            a ≫ f = ofOverMap h ≫ b ∧
              Points.map a (ofOver.pointsEquiv U u) = x ∧
                topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  Iff.rfl

/-- Relative dimension `d` at `x` holds if and only if every étale scheme square
through `x` has `dim_u(U_v) = d`. -/
theorem relativeDimensionEqAt_iff_forall {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ∞) (x : Points X) :
    RelativeDimensionEqAt f d x ↔
      ∀ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
        (u : U.left),
        (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a →
          (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b →
            a ≫ f = ofOverMap h ≫ b →
              Points.mapOfOver a u = x →
                topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  sorry

namespace RelativeDimensionEqAt

/-- An étale scheme square over `f` whose scheme-theoretic fibre has local
topological Krull dimension `d` at a germ mapping to `x` witnesses exact
relative dimension `d` at `x`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ∞}
    {x : Points X} {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y}
    {h : U ⟶ V} {u : U.left}
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x)
    (hu : topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞)) :
    RelativeDimensionEqAt f d x :=
  ⟨U, V, a, b, h, u, ha, hb, w, hx, hu⟩

/-- If `f` has relative dimension `d` at `x`, then any étale scheme square
through `x` has `dim_u(U_v) = d`. -/
theorem apply {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ∞}
    {x : Points X} (hf : RelativeDimensionEqAt f d x) {U V : Over S}
    (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V) (u : U.left)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (hx : Points.mapOfOver a u = x) :
    topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  (relativeDimensionEqAt_iff_forall f d x).mp hf U V a b h u ha hb w hx

end RelativeDimensionEqAt

/-- Given one étale scheme square over `f` with a germ mapping to `x`, exact
relative dimension `d` at `x` is equivalent to the local topological Krull
dimension of the scheme-theoretic fibre being `d` at that germ. -/
theorem relativeDimensionEqAt_iff_of_etale {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ∞} {x : Points X}
    {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y} {h : U ⟶ V}
    {u : U.left} (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x) :
    RelativeDimensionEqAt f d x ↔
      topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) := by
  constructor
  · intro hf
    exact hf.apply a b h u ha hb w hx
  · intro hu
    exact RelativeDimensionEqAt.of ha hb w hx hu

/-- Given one étale scheme square over `f` with a germ mapping to `x`, the
pointwise bound at `x` is equivalent to the local topological Krull dimension
of the scheme-theoretic fibre being at most `d` at that germ. -/
theorem relativeDimensionLEAt_iff_of_etale {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ} {x : Points X}
    {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y} {h : U ⟶ V}
    {u : U.left} (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x) :
    RelativeDimensionLEAt f d x ↔
      topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞) := by
  constructor
  · rintro ⟨U', V', a', b', h', u', ha', hb', w', hx', hu'⟩
    have hn : topologicalKrullDimAt (h'.left.asFiber u') ≠ ⊥ :=
      topologicalKrullDimAt_ne_bot _
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hn
    have hdim : RelativeDimensionEqAt f e x :=
      RelativeDimensionEqAt.of ha' hb' w' hx' he.symm
    have heq := (relativeDimensionEqAt_iff_of_etale ha hb w hx).mp hdim
    exact heq.le.trans (he.symm ▸ hu')
  · exact fun hu ↦ RelativeDimensionLEAt.of ha hb w hx hu

/-- On a morphism of schemes over `S`, viewed as a morphism of algebraic spaces,
the relative dimension at the image of `u` is `d` if and only if
`dim_u(U_v) = d`. -/
theorem relativeDimensionEqAt_ofOverMap_iff {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (d : ℕ∞) (u : U.left) :
    RelativeDimensionEqAt (ofOverMap h) d (ofOver.pointsEquiv U u) ↔
      topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  relativeDimensionEqAt_iff_of_etale
    (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V)
    (by
      change (𝟙 (yoneda.obj U)) ≫ yoneda.map h = yoneda.map h ≫ 𝟙 (yoneda.obj V)
      simp) (Points.map_id _)

/-- A morphism has finite relative dimension `d` at `x` when its local
fibre dimension is `d`. This is the specialization of `RelativeDimensionEqAt`
to the natural number `d`, regarded as an extended natural number. -/
def RelativeDimensionAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) (x : Points X) : Prop :=
  RelativeDimensionEqAt f (d : ℕ∞) x

/-- Relative dimension `d` at a point is the existence of an étale scheme
presentation whose scheme-theoretic fibre has local topological Krull dimension
`d` at a germ mapping to that point. -/
theorem relativeDimensionAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) (x : Points X) :
    RelativeDimensionAt f d x ↔
      ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
        (u : U.left),
        (over (@AlgebraicGeometry.Etale)).presheaf a ∧
          (over (@AlgebraicGeometry.Etale)).presheaf b ∧
            a ≫ f = ofOverMap h ≫ b ∧
              Points.map a (ofOver.pointsEquiv U u) = x ∧
                topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  relativeDimensionEqAt_iff f (d : ℕ∞) x

namespace RelativeDimensionAt

/-- An étale scheme square over `f` whose scheme-theoretic fibre has local
topological Krull dimension `d` at a germ mapping to `x` witnesses exact
relative dimension `d` at `x`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ}
    {x : Points X} {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y}
    {h : U ⟶ V} {u : U.left}
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x)
    (hu : topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞)) :
    RelativeDimensionAt f d x :=
  RelativeDimensionEqAt.of ha hb w hx hu

end RelativeDimensionAt

/-- Given one étale scheme square over `f` with a germ mapping to `x`, exact
relative dimension `d` at `x` is equivalent to the local topological Krull
dimension of the scheme-theoretic fibre being `d` at that germ. -/
theorem relativeDimensionAt_iff_of_etale {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ} {x : Points X}
    {U V : Over S} {a : ofOver U ⟶ X} {b : ofOver V ⟶ Y} {h : U ⟶ V}
    {u : U.left} (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b)
    (hx : Points.map a (ofOver.pointsEquiv U u) = x) :
    RelativeDimensionAt f d x ↔
      topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  relativeDimensionEqAt_iff_of_etale ha hb w hx

/-- Exact relative dimension `d` at a point implies the corresponding upper
bound. -/
theorem relativeDimensionLEAt_of_relativeDimensionAt {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} {d : ℕ} {x : Points X}
    (h : RelativeDimensionAt f d x) : RelativeDimensionLEAt f d x := by
  rcases h with ⟨U, V, a, b, h, u, ha, hb, w, hx, hu⟩
  exact ⟨U, V, a, b, h, u, ha, hb, w, hx, hu.le⟩

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` has relative dimension
at most `d` if it has relative dimension at most `d` at every point of `X`. -/
@[mk_iff]
class RelativeDimensionLE {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) : Prop where
  /-- The pointwise relative-dimension bound. -/
  relativeDimensionLEAt : ∀ x : Points X, RelativeDimensionLEAt f d x

private theorem topologicalKrullDimAt_id_asFiber_eq_zero (U : Scheme.{u}) (u : U) :
    topologicalKrullDimAt (Scheme.Hom.asFiber (𝟙 U) u) = 0 := by
  let e := Scheme.Hom.fiberHomeo (𝟙 U) ((𝟙 U) u)
  haveI : Subsingleton ((𝟙 U) ⁻¹' {((𝟙 U) u)}) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    exact a.property.trans b.property.symm
  letI := e.injective.subsingleton
  exact le_antisymm
    ((topologicalKrullDimAt_le_topologicalKrullDim _).trans
      (topologicalKrullDim_zero_of_discreteTopology _))
    (topologicalKrullDimAt_nonneg _)

namespace RelativeDimensionLE

/-- A morphism of relative dimension at most `d` has the bound at a chosen
source point. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (d : ℕ)
    [RelativeDimensionLE f d] (x : Points X) : RelativeDimensionLEAt f d x :=
  RelativeDimensionLE.relativeDimensionLEAt x

/-- An étale scheme square over a morphism of relative dimension at most `d`
has scheme-theoretic fibre of local topological Krull dimension at most `d` at
every source scheme point. -/
theorem of_etale {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (d : ℕ)
    [RelativeDimensionLE f d] {U V : Over S} {a : ofOver U ⟶ X}
    {b : ofOver V ⟶ Y} {h : U ⟶ V}
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (u : U.left) :
    topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞) :=
  (relativeDimensionLEAt_iff_of_etale ha hb w rfl).mp
    (spec f d (Points.map a (ofOver.pointsEquiv U u)))

/-- The identity morphism of an algebraic space has relative dimension at most
`0`. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    RelativeDimensionLE (𝟙 X) 0 := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, a, ha, has⟩ := X.atlas
  obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver a ha has).surjective x
  exact RelativeDimensionLEAt.of (h := 𝟙 U) ha ha (by
      change a ≫ 𝟙 X.functorOfPoints = yoneda.map (𝟙 U) ≫ a
      simp) hu
    (by simpa using (topologicalKrullDimAt_id_asFiber_eq_zero U.left u).le)

end RelativeDimensionLE

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` has relative dimension
`d` if it has relative dimension `d` at every point of `X`. -/
@[mk_iff]
class RelativeDimension {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (d : ℕ) : Prop where
  /-- The pointwise exact relative dimension. -/
  relativeDimensionAt : ∀ x : Points X, RelativeDimensionAt f d x

namespace RelativeDimension

/-- A morphism of relative dimension `d` has exact relative dimension `d` at a
chosen source point. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (d : ℕ)
    [RelativeDimension f d] (x : Points X) : RelativeDimensionAt f d x :=
  RelativeDimension.relativeDimensionAt x

/-- An étale scheme square over a morphism of relative dimension `d` has
scheme-theoretic fibre of local topological Krull dimension `d` at every source
scheme point. -/
theorem of_etale {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (d : ℕ)
    [RelativeDimension f d] {U V : Over S} {a : ofOver U ⟶ X}
    {b : ofOver V ⟶ Y} {h : U ⟶ V}
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (u : U.left) :
    topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) :=
  (relativeDimensionAt_iff_of_etale ha hb w rfl).mp
    (spec f d (Points.map a (ofOver.pointsEquiv U u)))

/-- The identity morphism of an algebraic space has relative dimension `0`. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : RelativeDimension (𝟙 X) 0 := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, a, ha, has⟩ := X.atlas
  obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver a ha has).surjective x
  exact RelativeDimensionAt.of (h := 𝟙 U) ha ha (by
      change a ≫ 𝟙 X.functorOfPoints = yoneda.map (𝟙 U) ≫ a
      simp) hu
    (by simpa using topologicalKrullDimAt_id_asFiber_eq_zero U.left u)

/-- An isomorphism of algebraic spaces has relative dimension `0`. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIso f] : RelativeDimension f 0 := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, a, ha, has⟩ := X.atlas
  obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver a ha has).surjective x
  exact RelativeDimensionAt.of (h := 𝟙 U) ha (Etale.of_etale (f := f) a ha)
    (by
      change a ≫ f = yoneda.map (𝟙 U) ≫ (a ≫ f)
      simp) hu (by simpa using topologicalKrullDimAt_id_asFiber_eq_zero U.left u)

end RelativeDimension

/-- A morphism of exact relative dimension `d` has relative dimension at most
`d`. -/
instance (priority := 900) instRelativeDimensionLE_of_relativeDimension
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) (d : ℕ)
    [RelativeDimension f d] : RelativeDimensionLE f d :=
  ⟨fun x ↦ relativeDimensionLEAt_of_relativeDimensionAt (RelativeDimension.spec f d x)⟩

/-- A morphism of schemes over `S`, viewed as a morphism of algebraic spaces,
has relative dimension at most `d` if and only if every source point of the
underlying scheme morphism has scheme-theoretic fibre of local topological
Krull dimension at most `d`. -/
theorem relativeDimensionLE_ofOverMap_iff {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (d : ℕ) :
    RelativeDimensionLE (ofOverMap h) d ↔
      ∀ u : U.left, topologicalKrullDimAt (h.left.asFiber u) ≤ (d : WithBot ℕ∞) := by
  constructor
  · intro hf u
    exact RelativeDimensionLE.of_etale (ofOverMap h) d
      (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V) (by
      change (𝟙 (yoneda.obj U)) ≫ yoneda.map h = yoneda.map h ≫ 𝟙 (yoneda.obj V)
      simp) u
  · intro hf
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (ofOver.pointsEquiv U).surjective x
    exact RelativeDimensionLEAt.of (ofOver_id_presheaf_etale U)
      (ofOver_id_presheaf_etale V) (by
      change (𝟙 (yoneda.obj U)) ≫ yoneda.map h = yoneda.map h ≫ 𝟙 (yoneda.obj V)
      simp) (Points.map_id _) (hf u)

/-- A morphism of schemes over `S`, viewed as a morphism of algebraic spaces,
has relative dimension `d` if and only if every source point of the underlying
scheme morphism has scheme-theoretic fibre of local topological Krull dimension
`d`. -/
theorem relativeDimension_ofOverMap_iff {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (d : ℕ) :
    RelativeDimension (ofOverMap h) d ↔
      ∀ u : U.left, topologicalKrullDimAt (h.left.asFiber u) = (d : WithBot ℕ∞) := by
  constructor
  · intro hf u
    exact RelativeDimension.of_etale (ofOverMap h) d
      (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V) (by
      change (𝟙 (yoneda.obj U)) ≫ yoneda.map h = yoneda.map h ≫ 𝟙 (yoneda.obj V)
      simp) u
  · intro hf
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (ofOver.pointsEquiv U).surjective x
    exact RelativeDimensionAt.of (ofOver_id_presheaf_etale U)
      (ofOver_id_presheaf_etale V) (by
      change (𝟙 (yoneda.obj U)) ≫ yoneda.map h = yoneda.map h ≫ 𝟙 (yoneda.obj V)
      simp) (Points.map_id _) (hf u)

/-- For a locally finite type morphism of algebraic spaces, fibre-stalk
dimension `d` and residue-field transcendence degree `r` at a point imply
relative dimension `d + r` at that point. -/
theorem relativeDimensionAt_eq_fiberStalkDim_add_trdeg
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {d r : ℕ∞} {x : Points X}
    (hd : FiberStalkDimEqAt f d x) (hr : ResidueFieldTrdegEqAt f r x) :
    RelativeDimensionEqAt f (d + r) x :=
  sorry

/-- If `f` has relative dimension `e` at `x`, fibre-stalk dimension `d` at `x`,
and residue-field transcendence degree `r` at `x`, then `e = d + r`. -/
theorem relativeDimensionAt_add_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {d r e : ℕ∞} {x : Points X}
    (he : RelativeDimensionEqAt f e x) (hd : FiberStalkDimEqAt f d x)
    (hr : ResidueFieldTrdegEqAt f r x) :
    e = d + r := by
  rcases he with ⟨U, V, a, b, h, u, ha, hb, w, hx, he⟩
  have he' := (relativeDimensionAt_eq_fiberStalkDim_add_trdeg f hd hr).apply
    a b h u ha hb w hx
  exact WithBot.coe_injective (he.symm.trans he')

/-- On any étale scheme square over a locally finite type morphism of algebraic
spaces, the local topological Krull dimension of the scheme-theoretic fibre
equals the Krull dimension of the fibre stalk plus the residue-field
transcendence degree. -/
theorem etaleSquare_topologicalKrullDimAt_eq_stalk_add_trdeg
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {U V : Over S} (a : ofOver U ⟶ X)
    (b : ofOver V ⟶ Y) (h : U ⟶ V) (u : U.left)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) :
    topologicalKrullDimAt (h.left.asFiber u) =
      ringKrullDim (Scheme.Hom.fiberStalkAt h.left u) +
        Scheme.Hom.residueFieldTrdegAt h.left u := by
  letI : AlgebraicGeometry.LocallyOfFiniteType h.left :=
    LocallyOfFiniteType.of_etale a b h ha hb w
  exact Scheme.Hom.FiberDimension.topologicalAt_eq_stalk_add_trdeg h.left u

end AlgebraicGeometry.AlgebraicSpace
