module

public import ReasLib.AlgebraicGeometry.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass.ClosedSubscheme
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemeAxiomA8

@[expose] public section

noncomputable section

universe u v w x y z q

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators TensorProduct

namespace WeilCohomology

/-- Raw data (D0), (D1), and (D2') on an existing presentation of all smooth
projective schemes. The surrounding geometry and integral Chow theory belong to
`SmoothProjectiveContext`, rather than being freely chosen cohomology data. -/
structure ChernTheory
    {k : Type u} [Field k] (F : Type v) [Field F] [CharZero F]
    (TateLine : Type x) [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    (geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle)
    (H : V → Type q) [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] where
  /-- Data (D0): the Tate line is one-dimensional. -/
  tateLine_rank : Module.finrank F TateLine = 1
  /-- The single integer grading of total cohomology. -/
  Hgrade : ∀ X, ℤ → Submodule F (H X)
  /-- The single graded summands exhaust total cohomology. -/
  Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X)
  /-- The unit has cohomological degree zero. -/
  one_mem : ∀ X, (1 : H X) ∈ Hgrade X (0)
  /-- Cup product adds cohomological degrees. -/
  mul_mem : ∀ X {p r : ℤ} (a : Hgrade X p) (b : Hgrade X r),
    (a : H X) * b ∈ Hgrade X (p + r)
  /-- Homogeneous cup products are graded-commutative. -/
  gradedComm : ∀ X {i i' : ℤ} (a : Hgrade X (i))
      (b : Hgrade X (i')),
    (a : H X) * b = (-1 : H X) ^ (i * i').natAbs * ((b : H X) * a)
  /-- Data (D1): contravariant pullback on total cohomology. -/
  pullback : ∀ {X Y : V}, (X ⟶ Y) → H Y →ₐ[F] H X
  /-- Pullback preserves both cohomological degrees. -/
  pullback_mem : ∀ {X Y : V} (f : X ⟶ Y) (p : ℤ) (a : Hgrade Y p),
    pullback f a ∈ Hgrade X p
  /-- Pullback by an identity is the identity. -/
  pullback_id : ∀ X, pullback (𝟙 X) = AlgHom.id F (H X)
  /-- Pullback reverses composition. -/
  pullback_comp : ∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback (f ≫ g) = (pullback f).comp (pullback g)
  /-- Data (D2'): the first Chern class on the canonical Picard group. -/
  firstChernClass : ∀ X,
    (geometry.scheme.obj X).left.PicardGroup →+ Hgrade X (2)

namespace ChernTheory

section ExternalTwists

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]

variable (T : ChernTheory F TateLine geometry H)

/-- External twists of a homogeneous cohomology space. -/
abbrev twistedGrade (X : V) (i n : ℤ) := Tate.Twist F TateLine (T.Hgrade X i) n

/-- D2' as external data on the canonical Picard groups. It must be supplied;
the one-dimensionality of the Tate line alone supplies no such class. -/
abbrev ExternalFirstChernClass :=
  ∀ X, (geometry.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1

/-- The coordinate formula is a comparison property for supplied external D2'
data. It does not define those data. The legacy adapter is retained below. -/
def ExternalFirstChernClassCoordinates (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ X L, Tate.trivialization T.tateLine_rank (T.Hgrade X 2) 1 (c1 X L) =
    T.firstChernClass X L

/-- Actual tensor-power Tate shift, derived from D0. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def tateTwist (X : V) (i n : ℤ) :
    T.twistedGrade X i n ⊗[F] TateLine ≃ₗ[F] T.twistedGrade X i (n + 1) :=
  Tate.shift T.tateLine_rank (T.Hgrade X i) n

/-- Legacy coordinate adapter for D2'. External data are supplied independently
to `twistedFirstChernClass`. -/
def coordinateFirstChernClass (X : V) :
    (geometry.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1 :=
  (Tate.trivialization T.tateLine_rank (T.Hgrade X 2) 1).symm.toLinearMap.toAddMonoidHom.comp
    (T.firstChernClass X)

/-- Consume the supplied external D2' data without choosing Tate coordinates. -/
def twistedFirstChernClass (c1 : T.ExternalFirstChernClass) (X : V) :
    (geometry.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1 :=
  c1 X

@[simp] theorem twistedFirstChernClass_apply (c1 : T.ExternalFirstChernClass)
    (X : V) (L : (geometry.scheme.obj X).left.PicardGroup) :
    T.twistedFirstChernClass c1 X L = c1 X L := rfl

/-- The comparison condition recovers exactly the legacy adapter. This is a
calculation rule, not a construction of external D2' data. -/
theorem externalFirstChernClassCoordinates_iff (c1 : T.ExternalFirstChernClass) :
    T.ExternalFirstChernClassCoordinates c1 ↔ c1 = T.coordinateFirstChernClass := by
  constructor
  · intro h
    funext X
    apply AddMonoidHom.ext
    intro L
    apply (Tate.trivialization T.tateLine_rank (T.Hgrade X 2) 1).injective
    simpa [coordinateFirstChernClass] using h X L
  · rintro rfl
    intro X L
    simp [coordinateFirstChernClass]

/-- Inclusion of a homogeneous external twist into total twisted cohomology. -/
def externalGradeInclusion (X : V) (i n : ℤ) :
    T.twistedGrade X i n →ₗ[F] Tate.Twist F TateLine (H X) n :=
  TensorProduct.map (T.Hgrade X i).subtype LinearMap.id

/-- Pullback on total external twists preserves the Tate factor. -/
def externalPullback {X Y : V} (f : X ⟶ Y) (n : ℤ) :
    Tate.Twist F TateLine (H Y) n →ₗ[F] Tate.Twist F TateLine (H X) n :=
  TensorProduct.map (T.pullback f).toLinearMap LinearMap.id

/-- A2 for independently supplied Chern classes on the actual Picard groups. -/
def ExternalFirstChernClassNatural (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ {X Y : V} (f : X ⟶ Y) (L : (geometry.scheme.obj Y).left.PicardGroup),
    T.externalPullback f 1 (T.externalGradeInclusion Y 2 1 (c1 Y L)) =
      T.externalGradeInclusion X 2 1
        (c1 X (Scheme.Hom.picardPullback (geometry.scheme.map f).left L))

/-- External cycle data on the Chow presentation of the actual schemes.
`geometry.chowEquiv` and its grading and operation laws anchor the domain in
canonical Chow cohomology. No line coordinate is used to supply this map. -/
abbrev ExternalCycleClass :=
  ∀ (X : V) (i : ℤ), CHgrade X i →+ T.twistedGrade X (2 * i) i

/-- External cup product uses multiplication of Tate powers, not coordinates. -/
def externalCup (X : V) (r s : ℤ) :
    Tate.Twist F TateLine (H X) r ⊗[F] Tate.Twist F TateLine (H X) s →ₗ[F]
      Tate.Twist F TateLine (H X) (r + s) :=
  Tate.tensorMap T.tateLine_rank (TensorProduct.lift (LinearMap.mul F (H X))) r s

/-- Pullback compatibility is separate from external cycle data. Equality in
total twisted cohomology avoids arbitrary identifications of graded subtypes. -/
def ExternalCycleClassNatural (gamma : T.ExternalCycleClass) : Prop :=
  ∀ {X Y : V} (f : X ⟶ Y) (i : ℤ) (z : CHgrade Y i),
    T.externalPullback f i
        (T.externalGradeInclusion Y (2 * i) i (gamma Y i z)) =
      T.externalGradeInclusion X (2 * i) i
        (gamma X i ⟨cyclePullback f z, (cyclePullback f).map_mem z.property⟩)

/-- Multiplicativity against the genuine intersection product. The degreewise
maps are additive by their type; this condition supplies the product law. -/
def ExternalCycleClassMultiplicative (gamma : T.ExternalCycleClass) : Prop :=
  ∀ (X : V) (i j : ℤ) (a : CHgrade X i) (b : CHgrade X j)
    (c : CHgrade X (i + j)), (c : CH X) = (a : CH X) * b →
      T.externalGradeInclusion X (2 * (i + j)) (i + j) (gamma X (i + j) c) =
        T.externalCup X i j
          (T.externalGradeInclusion X (2 * i) i (gamma X i a) ⊗ₜ[F]
            T.externalGradeInclusion X (2 * j) j (gamma X j b))

/-- Preservation of the unit uses the canonical empty tensor power. Together
with additivity and `ExternalCycleClassMultiplicative` this is the graded ring
condition, recording the unit requirement separately from multiplicativity. -/
def ExternalCycleClassUnital (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X, T.externalGradeInclusion X (2 * 0) 0 (gamma X 0 (1 : CHgrade X 0)) =
    (1 : H X) ⊗ₜ[F]
      ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm (1 : F) : Tate.Power F TateLine 0)

/-- Cartier normalization uses the actual Cartier predicate and canonical
Picard class. The Chow class is the pushforward of the divisor's unit, whose
geometric meaning is fixed by the context's Chow comparison. -/
def ExternalCycleClassCartier (gamma : T.ExternalCycleClass)
    (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left)
    (z : CHgrade X 1),
    (z : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
      gamma X 1 z = c1 X
        (effectiveCartierDivisorPicardClass (geometry.scheme.map i).left hi)

/-- Complete external Chow data for a Chern theory.  The cycle map itself is
supplied independently of Tate coordinates; these fields expose the genuine
Chow pullback, product, unit, and Cartier compatibilities needed by consumers. -/
structure ExternalCycleClassData (c1 : T.ExternalFirstChernClass) where
  gamma : T.ExternalCycleClass
  natural : T.ExternalCycleClassNatural gamma
  multiplicative : T.ExternalCycleClassMultiplicative gamma
  unital : T.ExternalCycleClassUnital gamma
  cartier : T.ExternalCycleClassCartier gamma c1

end ExternalTwists


/-- Forget the axioms of a scheme-level pre-Weil theory after supplying its
explicit Chow presentation and identifying its Picard groups with the canonical
Picard groups of that presentation. -/
def ofPreWeilTheory
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {H Picard : V → Type x} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)]
    (S : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (chowEquiv : ∀ X, letI := S.toSmoothProjectivePresentation.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0)
        (S.toSmoothProjectivePresentation.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (i : ℤ), letI := S.toSmoothProjectivePresentation.smooth X
      CHgrade X i = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.obj X).hom) i)).comap
        (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      chowEquiv X (cyclePullback f a) =
        ChowCohomology.restrict (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.map f) (chowEquiv Y a))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH X),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      letI := S.toSmoothProjectivePresentation.projective X
      letI := S.toSmoothProjectivePresentation.projective Y
      SmoothProjectiveChow.capFundamental
          (S.toSmoothProjectivePresentation.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f a)) =
        SmoothProjectiveChow.pushforward
          (S.toSmoothProjectivePresentation.scheme.map f)
          (SmoothProjectiveChow.capFundamental
            (S.toSmoothProjectivePresentation.scheme.obj X) (chowEquiv X a)))
    (pointCycle_eq : letI := S.toSmoothProjectivePresentation.smooth point
      chowEquiv point (pointCycle : CH point) = 1)
    (picardEquiv : ∀ X,
      (S.toSmoothProjectivePresentation.scheme.obj X).left.PicardGroup ≃+ Picard X) :
    let geometry := SmoothProjectivePresentation.toSmoothProjectiveContext
      S.toSmoothProjectivePresentation chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq
    ChernTheory F TateLine geometry H :=
  let geometry := SmoothProjectivePresentation.toSmoothProjectiveContext
    S.toSmoothProjectivePresentation chowEquiv chowGrade_eq chowPullback_eq
    chowPushforward_eq pointCycle_eq
  { tateLine_rank := S.tateLine_rank
    Hgrade := S.Hgrade
    Hgrade_isInternal := S.Hgrade_isInternal
    one_mem := S.one_mem
    mul_mem := S.mul_mem
    gradedComm := S.gradedComm
    pullback := S.pullback
    pullback_mem := S.pullback_mem
    pullback_id := S.pullback_id
    pullback_comp := S.pullback_comp
    firstChernClass := fun X ↦ (S.firstChernClass X).comp (picardEquiv X).toAddMonoidHom }

/-- Transfer external Chow/Cartier data through the actual Chow presentation
used by `ofPreWeilTheory`. All four independent laws are retained definitionally;
no comparison with the stored coordinate cycle class is required. -/
def externalCycleClassDataToPreWeil
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {H Picard : V → Type x} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)]
    (S : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (chowEquiv : ∀ X, letI := S.toSmoothProjectivePresentation.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0)
        (S.toSmoothProjectivePresentation.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (i : ℤ), letI := S.toSmoothProjectivePresentation.smooth X
      CHgrade X i = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.obj X).hom) i)).comap
        (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      chowEquiv X (cyclePullback f a) =
        ChowCohomology.restrict (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.map f) (chowEquiv Y a))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH X),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      letI := S.toSmoothProjectivePresentation.projective X
      letI := S.toSmoothProjectivePresentation.projective Y
      SmoothProjectiveChow.capFundamental
          (S.toSmoothProjectivePresentation.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f a)) =
        SmoothProjectiveChow.pushforward
          (S.toSmoothProjectivePresentation.scheme.map f)
          (SmoothProjectiveChow.capFundamental
            (S.toSmoothProjectivePresentation.scheme.obj X) (chowEquiv X a)))
    (pointCycle_eq : letI := S.toSmoothProjectivePresentation.smooth point
      chowEquiv point (pointCycle : CH point) = 1)
    (picardEquiv : ∀ X,
      (S.toSmoothProjectivePresentation.scheme.obj X).left.PicardGroup ≃+ Picard X)
    (c1 : (ofPreWeilTheory S chowEquiv chowGrade_eq chowPullback_eq chowPushforward_eq pointCycle_eq picardEquiv).ExternalFirstChernClass)
    (data : (ofPreWeilTheory S chowEquiv chowGrade_eq chowPullback_eq chowPushforward_eq pointCycle_eq picardEquiv).ExternalCycleClassData c1) :
    S.ExternalCycleClassData c1 where
  gamma := data.gamma
  natural := data.natural
  multiplicative := data.multiplicative
  unital := data.unital
  cartier := data.cartier

/-- The transferred class consumed by `SchemePreWeilTheory.twistedCycleClass`
is exactly the externally supplied class, in every integer codimension. -/
@[simp] theorem externalCycleClassDataToPreWeil_apply
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {H Picard : V → Type x} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)]
    (S : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (chowEquiv : ∀ X, letI := S.toSmoothProjectivePresentation.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0)
        (S.toSmoothProjectivePresentation.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (i : ℤ), letI := S.toSmoothProjectivePresentation.smooth X
      CHgrade X i = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.obj X).hom) i)).comap
        (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      chowEquiv X (cyclePullback f a) =
        ChowCohomology.restrict (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.map f) (chowEquiv Y a))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH X),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      letI := S.toSmoothProjectivePresentation.projective X
      letI := S.toSmoothProjectivePresentation.projective Y
      SmoothProjectiveChow.capFundamental
          (S.toSmoothProjectivePresentation.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f a)) =
        SmoothProjectiveChow.pushforward
          (S.toSmoothProjectivePresentation.scheme.map f)
          (SmoothProjectiveChow.capFundamental
            (S.toSmoothProjectivePresentation.scheme.obj X) (chowEquiv X a)))
    (pointCycle_eq : letI := S.toSmoothProjectivePresentation.smooth point
      chowEquiv point (pointCycle : CH point) = 1)
    (picardEquiv : ∀ X,
      (S.toSmoothProjectivePresentation.scheme.obj X).left.PicardGroup ≃+ Picard X)
    (c1 : (ofPreWeilTheory S chowEquiv chowGrade_eq chowPullback_eq chowPushforward_eq pointCycle_eq picardEquiv).ExternalFirstChernClass)
    (data : (ofPreWeilTheory S chowEquiv chowGrade_eq chowPullback_eq chowPushforward_eq pointCycle_eq picardEquiv).ExternalCycleClassData c1)
    (X : V) (i : ℤ) (z : CHgrade X i) :
    S.twistedCycleClass
      (externalCycleClassDataToPreWeil S chowEquiv chowGrade_eq chowPullback_eq
        chowPushforward_eq pointCycle_eq picardEquiv c1 data).gamma X i z =
      data.gamma X i z := rfl

/-- Build raw D0/D1/D2' data from its Tate line, grading, contravariant
cohomology functor, and canonical-Picard first Chern class. -/
def ofFunctor := @ChernTheory.mk

/-- `ofFunctor` retains the supplied single grading. -/
theorem ofFunctor_Hgrade
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (tateLine_rank : Module.finrank F TateLine = 1)
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    (Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X))
    (one_mem : ∀ X, (1 : H X) ∈ Hgrade X (0))
    (mul_mem : ∀ X {p r : ℤ} (a : Hgrade X p) (b : Hgrade X r),
      (a : H X) * b ∈ Hgrade X (p + r))
    (gradedComm : ∀ X {i i' : ℤ} (a : Hgrade X (i))
      (b : Hgrade X (i')),
      (a : H X) * b = (-1 : H X) ^ (i * i').natAbs * ((b : H X) * a))
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → H Y →ₐ[F] H X)
    (pullback_mem : ∀ {X Y : V} (f : X ⟶ Y) (p : ℤ) (a : Hgrade Y p),
      pullback f a ∈ Hgrade X p)
    (pullback_id : ∀ X, pullback (𝟙 X) = AlgHom.id F (H X))
    (pullback_comp : ∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z),
      pullback (f ≫ g) = (pullback f).comp (pullback g))
    (firstChernClass : ∀ X,
      (geometry.scheme.obj X).left.PicardGroup →+ Hgrade X (2)) :
    (ofFunctor tateLine_rank Hgrade Hgrade_isInternal one_mem mul_mem
      gradedComm pullback pullback_mem pullback_id pullback_comp firstChernClass).Hgrade =
        Hgrade := sorry

/-- Pullback restricted to a fixed bidegree. -/
noncomputable def pullbackGrade
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) {X Y : V}
    (f : X ⟶ Y) (p : ℤ) : T.Hgrade Y p →ₗ[F] T.Hgrade X p :=
  LinearMap.codRestrict (T.Hgrade X p)
    ((T.pullback f).toLinearMap.domRestrict (T.Hgrade Y p)) (T.pullback_mem f p)

/-- Restricted pullback agrees with total pullback. -/
theorem pullbackGrade_apply
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) {X Y : V}
    (f : X ⟶ Y) (p : ℤ) (a : T.Hgrade Y p) :
    T.pullback f a = T.pullbackGrade f p a := sorry

/-- The canonical exterior-product map determined by D1 and the product in the
smooth-projective context. -/
noncomputable def kunnethMap
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) (X Y : V) :
    H X ⊗[F] H Y →ₗ[F] H (product X Y) :=
  TensorProduct.lift ((LinearMap.mul F (H (product X Y))).compl₁₂
    (T.pullback (fst X Y)).toLinearMap (T.pullback (snd X Y)).toLinearMap)

/-- The Künneth map sends a pure tensor to the cup product of the two pullbacks. -/
theorem kunnethMap_tmul
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) (X Y : V) (a : H X) (b : H Y) :
    T.kunnethMap X Y (a ⊗ₜ[F] b) =
      T.pullback (fst X Y) a * T.pullback (snd X Y) b := sorry

/-- A cycle-class system on the canonical Chow rings of the smooth-projective context. -/
structure CycleClass
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) where
  /-- The cycle-class ring homomorphism. -/
  map : ∀ X, CH X →+* H X
  /-- Codimension `i` maps to bidegree `(2 * i, i)`. -/
  map_mem : ∀ X (i : ℤ) (z : CHgrade X i), map X z ∈ T.Hgrade X (2 * i)
  /-- Cycle classes commute with canonical Chow pullback. -/
  map_pullback : ∀ {X Y : V} (f : X ⟶ Y) (z : CH Y),
    map X (cyclePullback f z) = T.pullback f (map Y z)
  /-- The canonical cycle of an effective Cartier divisor maps to its first Chern class. -/
  map_cartier : ∀ {Y X : V} (i : Y ⟶ X)
      (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left)
      (z : CHgrade X 1),
    (z : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
      map X z = T.firstChernClass X
        (effectiveCartierDivisorPicardClass (geometry.scheme.map i).left hi)

namespace CycleClass

/-- The source-prescribed external Tate-valued cycle class associated to a
cycle-class system.  The underlying map is the supplied cycle-class map; the
Tate factor is introduced by the genuine tensor-power trivialization. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedMap
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    {T : ChernTheory F TateLine geometry H} (gamma : T.CycleClass)
    (X : V) (i : ℤ) : CHgrade X i →+ T.twistedGrade X (2 * i) i :=
  (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i).symm.toLinearMap.toAddMonoidHom.comp
    { toFun := fun z ↦ ⟨gamma.map X z, gamma.map_mem X i z⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext ((gamma.map X).map_add a b) }

/-- Build a cycle-class system from explicit homomorphisms and their canonical
Chow compatibility laws. -/
def ofHom := @CycleClass.mk

/-- The map of a cycle-class system built by `ofHom` is the supplied map. -/
theorem ofHom_map
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    {T : ChernTheory F TateLine geometry H}
    (map : ∀ X, CH X →+* H X)
    (map_mem : ∀ X (i : ℤ) (z : CHgrade X i), map X z ∈ T.Hgrade X (2 * i))
    (map_pullback : ∀ {X Y : V} (f : X ⟶ Y) (z : CH Y),
      map X (cyclePullback f z) = T.pullback f (map Y z))
    (map_cartier : ∀ {Y X : V} (i : Y ⟶ X)
      (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left)
      (z : CHgrade X 1),
      (z : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
        map X z = T.firstChernClass X
          (effectiveCartierDivisorPicardClass (geometry.scheme.map i).left hi)) :
    (ofHom map map_mem map_pullback map_cartier).map = map := sorry

end CycleClass

/-- A morphism is the diagonal for the product supplied by the smooth-projective context. -/
def IsDiagonal
    {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    (geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle)
    {X : V} (diagonal : X ⟶ product X X) : Prop :=
  geometry.scheme.map diagonal ≫ (geometry.schemeProduct X X).hom =
    Limits.prod.lift (𝟙 _) (𝟙 _)

/-- `IsDiagonal` is the canonical product-diagonal equation. -/
theorem isDiagonal_iff
    {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    (geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle)
    {X : V} (diagonal : X ⟶ product X X) :
    IsDiagonal geometry diagonal ↔
      geometry.scheme.map diagonal ≫ (geometry.schemeProduct X X).hom =
        Limits.prod.lift (𝟙 _) (𝟙 _) := sorry

/-- A homogeneous Chow class is the canonical pushforward of the fundamental
class along a represented diagonal. -/
def IsDiagonalCycle
    {V : Type w} [Category.{z} V] {product : V → V → V}
    {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    {X : V} (d : ℕ) (diagonal : X ⟶ product X X)
    (z : CHgrade (product X X) d) : Prop :=
  (z : CH (product X X)) = cyclePushforward diagonal (1 : CHgrade X 0)

/-- `IsDiagonalCycle` unfolds to canonical Chow pushforward along the diagonal. -/
theorem isDiagonalCycle_iff
    {V : Type w} [Category.{z} V] {product : V → V → V}
    {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    {X : V} (d : ℕ) (diagonal : X ⟶ product X X)
    (z : CHgrade (product X X) d) :
    IsDiagonalCycle cyclePushforward d diagonal z ↔
      (z : CH (product X X)) = cyclePushforward diagonal (1 : CHgrade X 0) := sorry

/-- A trace normalized by the canonical Chow diagonal and vanishing away from
the top bidegree. -/
def IsNormalizedTrace
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) (gamma : T.CycleClass)
    (X : V) (trace : H X →ₗ[F] F) : Prop :=
  (∀ p : ℤ, p ≠ (2 * (dimension X : ℤ)) →
      ∀ a : T.Hgrade X p, trace a = 0) ∧
    ∀ (diagonal : X ⟶ product X X), IsDiagonal geometry diagonal →
      ∀ (z : CHgrade (product X X) (dimension X)),
        IsDiagonalCycle cyclePushforward (dimension X) diagonal z →
          ∃ diagonalTensor : H X ⊗[F] H X,
            T.kunnethMap X X diagonalTensor = gamma.map (product X X) z ∧
              contractRight trace diagonalTensor = 1

/-- The normalized-trace predicate is its top-degree vanishing and canonical
diagonal-contraction formula. -/
theorem isNormalizedTrace_iff
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) (gamma : T.CycleClass)
    (X : V) (trace : H X →ₗ[F] F) :
    T.IsNormalizedTrace gamma X trace ↔
      ((∀ p : ℤ, p ≠ (2 * (dimension X : ℤ)) →
          ∀ a : T.Hgrade X p, trace a = 0) ∧
        ∀ (diagonal : X ⟶ product X X), IsDiagonal geometry diagonal →
          ∀ (z : CHgrade (product X X) (dimension X)),
            IsDiagonalCycle cyclePushforward (dimension X) diagonal z →
              ∃ diagonalTensor : H X ⊗[F] H X,
                T.kunnethMap X X diagonalTensor = gamma.map (product X X) z ∧
                  contractRight trace diagonalTensor = 1) := sorry

/-- The first four axioms for raw D0/D1/D2' data, stated using the canonical
scheme, Picard, and divisor geometry of the smooth-projective context. -/
structure InitialAxioms
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) : Prop where
  /-- Axiom (A1): empty objects vanish, and complementary clopen restrictions
  identify cohomology with a product. -/
  axiomA1 :
    (∀ X, IsEmpty (geometry.scheme.obj X).left → ∀ a : H X, a = 0) ∧
      ∀ (X : V) (U : (geometry.scheme.obj X).left.Opens)
        (hU : IsClopen (U : Set (geometry.scheme.obj X).left))
        (XU XU' : V) (iU : XU ⟶ X) (iU' : XU' ⟶ X)
        (eU : (geometry.scheme.obj XU).left ≅ U.toScheme)
        (eU' : (geometry.scheme.obj XU').left ≅
          (ChernClass.clopenComplement U hU).toScheme),
        (geometry.scheme.map iU).left = eU.hom ≫ U.ι →
          (geometry.scheme.map iU').left = eU'.hom ≫
            (ChernClass.clopenComplement U hU).ι →
          Function.Bijective (fun a : H X ↦ (T.pullback iU a, T.pullback iU' a))
  /-- Axiom (A2): first Chern classes commute with canonical Picard pullback. -/
  axiomA2 : ∀ {X Y : V} (f : X ⟶ Y)
      (L : (geometry.scheme.obj Y).left.PicardGroup),
    T.pullback f (T.firstChernClass Y L) =
      T.firstChernClass X (Scheme.Hom.picardPullback (geometry.scheme.map f).left L)
  /-- Axiom (A3): the canonical projective-bundle formula is an isomorphism in
  every bidegree. -/
  axiomA3 : ∀ {P X : V} (p : P ⟶ X) (E : (geometry.scheme.obj X).left.Modules)
      (n : ℕ) (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank n E)
      (hp : Scheme.ProjectiveBundle.Representation (geometry.scheme.map p).left E)
      (_hn : 0 < n) (i j : ℤ),
    ∃ e : (∀ r : Fin n,
        T.Hgrade X (i - 2 * ((r : ℕ) : ℤ))) ≃ₗ[F]
          T.Hgrade P (i),
      ∀ a, (e a : H P) = ∑ r : Fin n,
        T.pullback p (a r) *
          (T.firstChernClass P
            (ChernClass.tautologicalPicardClass (geometry.scheme.map p).left E hp) : H P) ^
              (r : ℕ)
  /-- Axiom (A4): a class vanishing on an effective Cartier divisor is
  annihilated by the divisor's canonical first Chern class. -/
  axiomA4 : ∀ {Y X : V} (i : Y ⟶ X)
      (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left) (a : H X),
    T.pullback i a = 0 →
      a * T.firstChernClass X
        (effectiveCartierDivisorPicardClass (geometry.scheme.map i).left hi) = 0

namespace InitialAxioms

/-- Construct the first-four-axiom bundle from its four component conditions. -/
def ofFields := @InitialAxioms.mk

end InitialAxioms

/-- Axioms (A1)--(A4) determine a unique cycle-class map on the canonical Chow
rings; this is the interface supplied by `existsUniqueCycleClass`. -/
theorem existsUniqueCycleClass
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) (h : T.InitialAxioms) :
    ∃ gamma : T.CycleClass, ∀ gamma' : T.CycleClass, gamma' = gamma := sorry

/-- Axiom (A8) using an object that represents the canonical spectrum of global
sections and the canonical map to it. -/
def SatisfiesAxiomA8
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) : Prop :=
  ∀ (X G : V) (g : X ⟶ G)
    (eG : geometry.scheme.obj G ≅ SchemeOverField.globalSectionsSpec (geometry.scheme.obj X)),
    (geometry.scheme.map g).left =
        (SchemeOverField.toGlobalSectionsSpec (geometry.scheme.obj X)).left ≫ eG.inv.left →
      Function.Bijective (T.pullbackGrade g 0)

/-- The A8 predicate unfolds to pullback along the canonical global-sections map. -/
theorem satisfiesAxiomA8_iff
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) :
    T.SatisfiesAxiomA8 ↔
      ∀ (X G : V) (g : X ⟶ G)
        (eG : geometry.scheme.obj G ≅ SchemeOverField.globalSectionsSpec (geometry.scheme.obj X)),
        (geometry.scheme.map g).left =
            (SchemeOverField.toGlobalSectionsSpec (geometry.scheme.obj X)).left ≫ eG.inv.left →
          Function.Bijective (T.pullbackGrade g 0) := sorry

/-- Axiom (A9): normalized traces obey the divisor trace formula. -/
def SatisfiesAxiomA9
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left),
    Nonempty (geometry.scheme.obj X).left → EquidimensionalSpace (geometry.scheme.obj X).left →
      Nonempty (geometry.scheme.obj Y).left → EquidimensionalSpace (geometry.scheme.obj Y).left →
      dimension X = dimension Y + 1 →
        ∀ (gamma : T.CycleClass) (traceX : H X →ₗ[F] F) (traceY : H Y →ₗ[F] F),
          T.IsNormalizedTrace gamma X traceX → T.IsNormalizedTrace gamma Y traceY →
            ∀ a : T.Hgrade X (2 * (dimension Y : ℤ)),
              traceY (T.pullback i a) = traceX
                ((a : H X) * T.firstChernClass X
                  (effectiveCartierDivisorPicardClass (geometry.scheme.map i).left hi))

/-- The A9 predicate unfolds to the canonical divisor trace formula. -/
theorem satisfiesAxiomA9_iff
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) :
    T.SatisfiesAxiomA9 ↔
      ∀ {Y X : V} (i : Y ⟶ X)
        (hi : IsEffectiveCartierDivisor (geometry.scheme.map i).left),
        Nonempty (geometry.scheme.obj X).left →
          EquidimensionalSpace (geometry.scheme.obj X).left →
          Nonempty (geometry.scheme.obj Y).left →
          EquidimensionalSpace (geometry.scheme.obj Y).left →
          dimension X = dimension Y + 1 →
            ∀ (gamma : T.CycleClass) (traceX : H X →ₗ[F] F) (traceY : H Y →ₗ[F] F),
              T.IsNormalizedTrace gamma X traceX →
                T.IsNormalizedTrace gamma Y traceY →
                ∀ a : T.Hgrade X (2 * (dimension Y : ℤ)),
                  traceY (T.pullback i a) = traceX
                    ((a : H X) * T.firstChernClass X
                      (effectiveCartierDivisorPicardClass
                        (geometry.scheme.map i).left hi)) := sorry

/-- Axioms (A1)--(A9) for fixed D0/D1/D2' data on the canonical
smooth-projective geometry. -/
structure Axioms
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (T : ChernTheory F TateLine geometry H) : Prop extends InitialAxioms T where
  /-- Axiom (A5): point cohomology is `F`, and the canonical Künneth maps are isomorphisms. -/
  axiomA5 :
    Function.Bijective (algebraMap F (H point)) ∧
      ∀ X Y, Function.Bijective (T.kunnethMap X Y)
  /-- Axiom (A6): every nonempty equidimensional object admits a normalized trace
  for the cycle class canonically determined by (A1)--(A4). -/
  axiomA6 : ∃ gamma : T.CycleClass, ∀ X,
    Nonempty (geometry.scheme.obj X).left → EquidimensionalSpace (geometry.scheme.obj X).left →
      ∃ trace : H X →ₗ[F] F, T.IsNormalizedTrace gamma X trace
  /-- Axiom (A7): pullback by a represented blowup in a smooth center is injective. -/
  axiomA7 : ∀ {X' X : V} (b : X' ⟶ X) (I : (geometry.scheme.obj X).left.IdealSheafData),
    Smooth (I.subschemeι ≫ (geometry.scheme.obj X).hom) →
      IsBlowup (geometry.scheme.map b).left I → Function.Injective (T.pullback b)
  /-- Axiom (A8): degree-zero pullback along the canonical global-sections map is bijective. -/
  axiomA8 : T.SatisfiesAxiomA8
  /-- Axiom (A9): normalized traces satisfy the effective-divisor trace formula. -/
  axiomA9 : T.SatisfiesAxiomA9

namespace Axioms

/-- Assemble the full axiom bundle from the first four axioms and the remaining
five axioms. -/
def ofInitialAxioms
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {geometry : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle}
    {H : V → Type q} [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    {T : ChernTheory F TateLine geometry H}
    (initial : T.InitialAxioms)
    (axiomA5 : Function.Bijective (algebraMap F (H point)) ∧
      ∀ X Y, Function.Bijective (T.kunnethMap X Y))
    (axiomA6 : ∃ gamma : T.CycleClass, ∀ X,
      Nonempty (geometry.scheme.obj X).left →
        EquidimensionalSpace (geometry.scheme.obj X).left →
        ∃ trace : H X →ₗ[F] F, T.IsNormalizedTrace gamma X trace)
    (axiomA7 : ∀ {X' X : V} (b : X' ⟶ X)
      (I : (geometry.scheme.obj X).left.IdealSheafData),
      Smooth (I.subschemeι ≫ (geometry.scheme.obj X).hom) →
        IsBlowup (geometry.scheme.map b).left I → Function.Injective (T.pullback b))
    (axiomA8 : T.SatisfiesAxiomA8) (axiomA9 : T.SatisfiesAxiomA9) : T.Axioms where
  toInitialAxioms := initial
  axiomA5 := axiomA5
  axiomA6 := axiomA6
  axiomA7 := axiomA7
  axiomA8 := axiomA8
  axiomA9 := axiomA9

/-- Forget a scheme-level pre-Weil theory to raw D0/D1/D2' data and assemble
its axioms using the explicitly supplied smooth-projective geometry data. -/
def ofPreWeilTheory
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0}
    {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)]
    (S : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (chowEquiv : ∀ X, letI := S.toSmoothProjectivePresentation.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0)
        (S.toSmoothProjectivePresentation.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (i : ℤ), letI := S.toSmoothProjectivePresentation.smooth X
      CHgrade X i = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.obj X).hom) i)).comap
        (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      chowEquiv X (cyclePullback f a) =
        ChowCohomology.restrict (fun _ ↦ 0)
          (S.toSmoothProjectivePresentation.scheme.map f) (chowEquiv Y a))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH X),
      letI := S.toSmoothProjectivePresentation.smooth X
      letI := S.toSmoothProjectivePresentation.smooth Y
      letI := S.toSmoothProjectivePresentation.projective X
      letI := S.toSmoothProjectivePresentation.projective Y
      SmoothProjectiveChow.capFundamental
          (S.toSmoothProjectivePresentation.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f a)) =
        SmoothProjectiveChow.pushforward
          (S.toSmoothProjectivePresentation.scheme.map f)
          (SmoothProjectiveChow.capFundamental
            (S.toSmoothProjectivePresentation.scheme.obj X) (chowEquiv X a)))
    (pointCycle_eq : letI := S.toSmoothProjectivePresentation.smooth point
      chowEquiv point (pointCycle : CH point) = 1)
    (picardEquiv : ∀ X,
      (S.toSmoothProjectivePresentation.scheme.obj X).left.PicardGroup ≃+ Picard X) :
    let T := ChernTheory.ofPreWeilTheory S chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq picardEquiv
    T.InitialAxioms →
      (Function.Bijective (algebraMap F (H point)) ∧
        ∀ X Y, Function.Bijective (T.kunnethMap X Y)) →
      (∃ gamma : T.CycleClass, ∀ X,
        Nonempty (S.toSmoothProjectivePresentation.scheme.obj X).left →
          EquidimensionalSpace (S.toSmoothProjectivePresentation.scheme.obj X).left →
          ∃ trace : H X →ₗ[F] F, T.IsNormalizedTrace gamma X trace) →
      (∀ {X' X : V} (b : X' ⟶ X)
          (I : (S.toSmoothProjectivePresentation.scheme.obj X).left.IdealSheafData),
        Smooth (I.subschemeι ≫ (S.toSmoothProjectivePresentation.scheme.obj X).hom) →
          IsBlowup (S.toSmoothProjectivePresentation.scheme.map b).left I → Function.Injective (T.pullback b)) →
      SchemePreWeilTheory.SatisfiesAxiomA8 S → T.SatisfiesAxiomA9 → T.Axioms :=
  fun initial axiomA5 axiomA6 axiomA7 axiomA8 axiomA9 ↦
    ofInitialAxioms initial axiomA5 axiomA6 axiomA7 axiomA8 axiomA9

end Axioms

end ChernTheory

namespace SchemePreWeilTheory

section ChernBridge

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0} {H Picard : V → Type x}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

variable (chowEquiv : ∀ X, letI := T.toSmoothProjectivePresentation.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0)
        (T.toSmoothProjectivePresentation.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (i : ℤ), letI := T.toSmoothProjectivePresentation.smooth X
      CHgrade X i = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0)
          (T.toSmoothProjectivePresentation.scheme.obj X).hom) i)).comap
        (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH Y),
      letI := T.toSmoothProjectivePresentation.smooth X
      letI := T.toSmoothProjectivePresentation.smooth Y
      chowEquiv X (cyclePullback f a) =
        ChowCohomology.restrict (fun _ ↦ 0)
          (T.toSmoothProjectivePresentation.scheme.map f) (chowEquiv Y a))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (a : CH X),
      letI := T.toSmoothProjectivePresentation.smooth X
      letI := T.toSmoothProjectivePresentation.smooth Y
      letI := T.toSmoothProjectivePresentation.projective X
      letI := T.toSmoothProjectivePresentation.projective Y
      SmoothProjectiveChow.capFundamental
          (T.toSmoothProjectivePresentation.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f a)) =
        SmoothProjectiveChow.pushforward
          (T.toSmoothProjectivePresentation.scheme.map f)
          (SmoothProjectiveChow.capFundamental
            (T.toSmoothProjectivePresentation.scheme.obj X) (chowEquiv X a)))
    (pointCycle_eq : letI := T.toSmoothProjectivePresentation.smooth point
      chowEquiv point (pointCycle : CH point) = 1)
variable (picardEquiv : ∀ X, (T.scheme.obj X).left.PicardGroup ≃+ Picard X)

/-- Forget cohomological axioms after supplying the geometric Chow comparison
and a presentation of the canonical Picard groups. All cohomology data are retained. -/
def toChernTheory :
    ChernTheory F TateLine
      (T.toSmoothProjectiveContext chowEquiv chowGrade_eq chowPullback_eq
        chowPushforward_eq pointCycle_eq) H :=
  ChernTheory.ofPreWeilTheory T chowEquiv chowGrade_eq chowPullback_eq
    chowPushforward_eq pointCycle_eq picardEquiv

/-- The bridge retains the original homogeneous pieces. -/
@[simp] theorem toChernTheory_Hgrade :
    (toChernTheory T chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq picardEquiv).Hgrade = T.Hgrade := rfl

/-- The bridge retains the original contravariant pullback. -/
@[simp] theorem toChernTheory_pullback {X Y : V} (f : X ⟶ Y) :
    (toChernTheory T chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq picardEquiv).pullback f = T.pullback f := rfl

/-- On the canonical Picard group, the bridge uses the supplied identification. -/
@[simp] theorem toChernTheory_firstChernClass (X : V)
    (L : (T.scheme.obj X).left.PicardGroup) :
    (toChernTheory T chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq picardEquiv).firstChernClass X L =
      T.firstChernClass X (picardEquiv X L) := rfl

/-- Transfer (A1)--(A4) along geometric identifications. The hypotheses concern
only the presentation: coprojections, Picard pullbacks, recognition of actual
projective bundles and Cartier divisors, and their line bundles. No cohomological
axiom of the target is assumed. The abstract predicates in `SchemePreWeilTheory`
do not themselves provide these identifications. -/
theorem toChernTheoryInitialAxioms
    (coproduct_compat : ∀ (X : V) (U : (T.scheme.obj X).left.Opens)
      (hU : IsClopen (U : Set (T.scheme.obj X).left))
      (XU XU' : V) (iU : XU ⟶ X) (iU' : XU' ⟶ X)
      (eU : (T.scheme.obj XU).left ≅ U.toScheme)
      (eU' : (T.scheme.obj XU').left ≅ (ChernClass.clopenComplement U hU).toScheme),
      (T.scheme.map iU).left = eU.hom ≫ U.ι →
        (T.scheme.map iU').left = eU'.hom ≫ (ChernClass.clopenComplement U hU).ι →
        ∃ e : T.coproduct XU XU' ≅ X,
          T.inl XU XU' ≫ e.hom = iU ∧ T.inr XU XU' ≫ e.hom = iU')
    (picardPullback_compat : ∀ {X Y : V} (f : X ⟶ Y)
      (L : (T.scheme.obj Y).left.PicardGroup),
      T.picardPullback f (picardEquiv Y L) =
        picardEquiv X (Scheme.Hom.picardPullback (T.scheme.map f).left L))
    (projectiveBundle_compat : ∀ {P X : V} (p : P ⟶ X)
      (E : (T.scheme.obj X).left.Modules) (n : ℕ),
      Scheme.Modules.IsFiniteLocallyFreeOfRank n E →
        Scheme.ProjectiveBundle.Representation (T.scheme.map p).left E →
        0 < n → T.IsProjectiveBundle p n)
    (tautological_compat : ∀ {P X : V} (p : P ⟶ X)
      (E : (T.scheme.obj X).left.Modules) (n : ℕ)
      (hE : Scheme.Modules.IsFiniteLocallyFreeOfRank n E)
      (hp : Scheme.ProjectiveBundle.Representation (T.scheme.map p).left E)
      (hn : 0 < n),
      T.projectiveBundleLineBundle p n (projectiveBundle_compat p E n hE hp hn) =
        picardEquiv P (ChernClass.tautologicalPicardClass (T.scheme.map p).left E hp))
    (cartier_compat : ∀ {Y X : V} (i : Y ⟶ X),
      AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left →
        T.IsEffectiveCartierDivisor i)
    (cartierLineBundle_compat : ∀ {Y X : V} (i : Y ⟶ X)
      (hi : AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left),
      T.cartierLineBundle i (cartier_compat i hi) =
        picardEquiv X (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi)) :
    (toChernTheory T chowEquiv chowGrade_eq chowPullback_eq
      chowPushforward_eq pointCycle_eq picardEquiv).InitialAxioms := by
  constructor
  · constructor
    · intro X hX a
      exact T.axiomA1_empty ((T.isEmpty_iff X).mpr hX) a
    · intro X U hU XU XU' iU iU' eU eU' hiU hiU'
      obtain ⟨e, heL, heR⟩ := coproduct_compat X U hU XU XU' iU iU' eU eU' hiU hiU'
      have h := (T.axiomA1 XU XU').comp (T.pullback_bijective_of_iso e)
      change Function.Bijective (fun a : H X ↦ (T.pullback iU a, T.pullback iU' a))
      simpa only [Function.comp_def, ← AlgHom.comp_apply, ← T.pullback_comp,
        heL, heR] using h
  · intro X Y f L
    change T.pullback f (T.firstChernClass Y (picardEquiv Y L)) =
      T.firstChernClass X (picardEquiv X (Scheme.Hom.picardPullback (T.scheme.map f).left L))
    rw [T.axiomA2, picardPullback_compat]
  · intro P X p E n hE hp hn i j
    let hp' := projectiveBundle_compat p E n hE hp hn
    refine ⟨LinearEquiv.ofBijective (T.projectiveBundleMap p n hp' i j)
      (T.axiomA3 p n hp' hn i j), ?_⟩
    intro a
    change (T.projectiveBundleMap p n hp' i j a : H P) = _
    rw [T.projectiveBundleMap_apply]
    change (∑ r : Fin n, T.pullback p (a r) *
      (T.firstChernClass P (T.projectiveBundleLineBundle p n hp') : H P) ^ (r : ℕ)) = _
    rw [tautological_compat p E n hE hp hn]
    rfl
  · intro Y X i hi a ha
    have h := T.axiomA4 i (cartier_compat i hi) a ha
    rw [cartierLineBundle_compat i hi] at h
    exact h

end ChernBridge

section GeometricChernConditions

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable {pointCycle : CHgrade point 0} {H Picard : V → Type x}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

/-- The injectivity part of (A1) for actual complementary clopen subschemes.
This handles codimension zero in the geometric annihilation argument; a
freely supplied abstract coproduct need not represent this decomposition. -/
def HasGeometricClopenInjectivity : Prop :=
  ∀ (X : V) (U : (T.scheme.obj X).left.Opens)
    (hU : IsClopen (U : Set (T.scheme.obj X).left))
    (XU XU' : V) (iU : XU ⟶ X) (iU' : XU' ⟶ X)
    (eU : (T.scheme.obj XU).left ≅ U.toScheme)
    (eU' : (T.scheme.obj XU').left ≅ (ChernClass.clopenComplement U hU).toScheme),
    (T.scheme.map iU).left = eU.hom ≫ U.ι →
      (T.scheme.map iU').left = eU'.hom ≫ (ChernClass.clopenComplement U hU).ι →
        Function.Injective (fun a : H X ↦ (T.pullback iU a, T.pullback iU' a))

/-- The Cartier normalization for a first Chern class on the actual Picard groups.
This is the scheme-pre-Weil version of `ChernTheory.CycleClass.map_cartier`;
it does not use the abstract Cartier predicate stored in `T`. -/
def HasGeometricCartierFirstChern
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left)
    (z : CHgrade X 1),
    (z : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
      T.cycleClass X z = c1 X
        (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi)

/-- Axiom (A4) for actual effective Cartier divisors and their canonical Picard classes.
Only this vanishing condition and the Cartier normalization are needed from the
first Chern class in the diagonal argument. -/
def HasGeometricCartierVanishing
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left) (a : H X),
    T.pullback i a = 0 →
      a * c1 X (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi) = 0

/-- Axiom (A7) for represented geometric blowups in smooth centers.  The abstract
blowup predicate stored in a pre-Weil theory alone does not supply this condition. -/
def HasGeometricBlowupInjectivity : Prop :=
  ∀ {X' X : V} (b : X' ⟶ X) (I : (T.scheme.obj X).left.IdealSheafData),
    Smooth (I.subschemeι ≫ (T.scheme.obj X).hom) →
      IsBlowup (T.scheme.map b).left I → Function.Injective (T.pullback b)

end GeometricChernConditions

end SchemePreWeilTheory
end WeilCohomology
