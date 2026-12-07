module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.WeilCohomology.Trace
public import ReasLib.AlgebraicGeometry.WeilCohomology.SmoothProjective
public import ReasLib.Topology.KrullDimension.Equidimensional

@[expose] public section

noncomputable section

universe u v w x y z

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators
open scoped TensorProduct

namespace WeilCohomology

/-- Data (D0), (D1), and (D2') on a presentation of all smooth projective
`k`-schemes, together with axioms (A1)–(A7). -/
structure SchemePreWeilTheory
    (k : Type u) [Field k]
    (F : Type v) [Field F] [CharZero F]
    (TateLine : Type x) [AddCommGroup TateLine] [Module F TateLine]
    (V : Type w) [Category.{z} V]
    (dimension : V → ℕ) (product : V → V → V)
    (fst : ∀ X Y, product X Y ⟶ X) (snd : ∀ X Y, product X Y ⟶ Y)
    (point : V) (CH : V → Type y) [∀ X, CommRing (CH X)]
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)) [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    (pointCycle : CHgrade point 0)
    (H Picard : V → Type x)
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    [∀ X, AddCommGroup (Picard X)] extends
      SmoothProjectivePresentation k V dimension product fst snd point CH CHgrade
        cyclePullback cyclePushforward where
  /-- The predicate that a represented scheme is nonempty and equidimensional of
  dimension `d`. -/
  IsNonemptyEquidimensional : V → ℕ → Prop
  /-- The nonempty-equidimensional predicate has its intended geometric meaning. -/
  nonemptyEquidimensional_iff : ∀ {X d}, IsNonemptyEquidimensional X d ↔
    Nonempty (scheme.obj X).left ∧ EquidimensionalSpace (scheme.obj X).left ∧
      dimension X = d
  /-- Products of nonempty equidimensional schemes are nonempty equidimensional,
  with dimensions adding. -/
  product_isNonemptyEquidimensional : ∀ {X Y d e},
    IsNonemptyEquidimensional X d → IsNonemptyEquidimensional Y e →
      IsNonemptyEquidimensional (product X Y) (d + e)
  /-- Data (D0): the chosen Tate line is one-dimensional. -/
  tateLine_rank : Module.finrank F TateLine = 1
  /-- Data (D0): the cohomological-degree and Tate-twist summands. -/
  Hgrade : ∀ X, ℤ → Submodule F (H X)
  /-- The cohomological-degree summands exhaust total cohomology as an internal direct sum. -/
  Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X)
  /-- The unit has cohomological degree zero. -/
  one_mem : ∀ X, (1 : H X) ∈ Hgrade X (0)
  /-- Cup product adds cohomological degrees; external twists are handled by Tate.tensorMap. -/
  mul_mem : ∀ X {p q : ℤ} (a : Hgrade X p) (b : Hgrade X q),
    (a : H X) * b ∈ Hgrade X (p + q)
  /-- Homogeneous cup products satisfy graded commutativity. -/
  gradedComm : ∀ X {i i' : ℤ} (a : Hgrade X (i))
      (b : Hgrade X (i')),
    (a : H X) * b = (-1 : H X) ^ (i * i').natAbs * ((b : H X) * a)
  /-- Data (D1): pullback on total cohomology. -/
  pullback : ∀ {X Y : V}, (X ⟶ Y) → H Y →ₐ[F] H X
  /-- Pullback preserves cohomological degree and Tate twist. -/
  pullback_mem : ∀ {X Y : V} (f : X ⟶ Y) (p : ℤ)
      (a : Hgrade Y p),
    pullback f a ∈ Hgrade X p
  /-- Pullback by an identity is the identity. -/
  pullback_id : ∀ X, pullback (𝟙 X) = AlgHom.id F (H X)
  /-- Pullback reverses composition. -/
  pullback_comp : ∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback (f ≫ g) = (pullback f).comp (pullback g)
  /-- A chosen binary disjoint union in the smooth-projective presentation. -/
  coproduct : V → V → V
  /-- The left coprojection. -/
  inl : ∀ X Y, X ⟶ coproduct X Y
  /-- The right coprojection. -/
  inr : ∀ X Y, Y ⟶ coproduct X Y
  /-- The assertion that an object is empty. -/
  IsEmpty : V → Prop
  /-- Emptiness is the actual emptiness of the represented scheme. -/
  isEmpty_iff : ∀ X, IsEmpty X ↔ _root_.IsEmpty (scheme.obj X).left
  /-- Axiom (A1), empty clause: an empty object has zero cohomology. -/
  axiomA1_empty : ∀ {X}, IsEmpty X → ∀ a : H X, a = 0
  /-- Axiom (A1), disjoint-union clause: cohomology carries binary disjoint
  unions to products. -/
  axiomA1 : ∀ X Y, Function.Bijective (fun a : H (coproduct X Y) ↦
    (pullback (inl X Y) a, pullback (inr X Y) a))
  /-- Pullback of Picard classes. -/
  picardPullback : ∀ {X Y : V}, (X ⟶ Y) → Picard Y →+ Picard X
  /-- Data (D2'): the first Chern class has bidegree `2`. -/
  firstChernClass : ∀ X, Picard X →+ Hgrade X (2)
  /-- Axiom (A2): first Chern classes commute with pullback. -/
  axiomA2 : ∀ {X Y : V} (f : X ⟶ Y) (L : Picard Y),
    pullback f (firstChernClass Y L) = firstChernClass X (picardPullback f L)
  /-- The assertion that a morphism is a projective bundle of rank `n`. -/
  IsProjectiveBundle : ∀ {P X : V}, (P ⟶ X) → ℕ → Prop
  /-- The tautological invertible sheaf on a projective bundle. -/
  projectiveBundleLineBundle : ∀ {P X : V} (p : P ⟶ X) (n : ℕ),
    IsProjectiveBundle p n → Picard P
  /-- The graded map in the projective-bundle formula. -/
  projectiveBundleMap : ∀ {P X : V} (p : P ⟶ X) (n : ℕ),
    IsProjectiveBundle p n → (i j : ℤ) →
      (∀ r : Fin n, Hgrade X (i - 2 * ((r : ℕ) : ℤ))) →ₗ[F]
        Hgrade P (i)
  /-- The projective-bundle map is the sum of pullbacks multiplied by powers of
  the tautological first Chern class. -/
  projectiveBundleMap_apply : ∀ {P X : V} (p : P ⟶ X) (n : ℕ)
      (hp : IsProjectiveBundle p n) (i j : ℤ)
      (a : ∀ r : Fin n,
        Hgrade X (i - 2 * ((r : ℕ) : ℤ))),
    (projectiveBundleMap p n hp i j a : H P) =
      ∑ r : Fin n, pullback p (a r) *
        (firstChernClass P (projectiveBundleLineBundle p n hp) : H P) ^ (r : ℕ)
  /-- Axiom (A3): the projective-bundle map is an isomorphism in every bidegree. -/
  axiomA3 : ∀ {P X : V} (p : P ⟶ X) (n : ℕ)
      (hp : IsProjectiveBundle p n) (_hn : 0 < n) (i j : ℤ),
    Function.Bijective (projectiveBundleMap p n hp i j)
  /-- The assertion that a morphism includes an effective Cartier divisor. -/
  IsEffectiveCartierDivisor : ∀ {Y X : V}, (Y ⟶ X) → Prop
  /-- The invertible sheaf associated to an effective Cartier divisor. -/
  cartierLineBundle : ∀ {Y X : V} (i : Y ⟶ X),
    IsEffectiveCartierDivisor i → Picard X
  /-- Axiom (A4): a class vanishing on a divisor is annihilated by its class. -/
  axiomA4 : ∀ {Y X : V} (i : Y ⟶ X) (hi : IsEffectiveCartierDivisor i)
      (a : H X),
    pullback i a = 0 → a * firstChernClass X (cartierLineBundle i hi) = 0
  /-- The scalar map to bidegree `0` cohomology of the point. -/
  pointH0Map : F →ₗ[F] Hgrade point (0)
  /-- The scalar map to point cohomology agrees with the algebra structure. -/
  pointH0Map_apply : ∀ a : F,
    (pointH0Map a : H point) = algebraMap F (H point) a
  /-- The exterior-product Künneth map. -/
  kunnethMap : ∀ X Y, H X ⊗[F] H Y →ₗ[F] H (product X Y)
  /-- The Künneth map is pullback to the two factors followed by cup product. -/
  kunnethMap_tmul : ∀ {X Y : V} (a : H X) (b : H Y),
    kunnethMap X Y (a ⊗ₜ[F] b) =
      pullback (fst X Y) a * pullback (snd X Y) b
  /-- The Künneth map adds cohomological degrees. -/
  kunnethMap_mem : ∀ {X Y : V} {p q : ℤ}
      (a : Hgrade X p) (b : Hgrade Y q),
    kunnethMap X Y (a ⊗ₜ[F] b) ∈ Hgrade (product X Y) (p + q)
  /-- Axiom (A5), point clause: `H⁰(point) = F`. -/
  axiomA5_point : Function.Bijective pointH0Map
  axiomA5_point_total : Function.Bijective (algebraMap F (H point))
  /-- Axiom (A5), Künneth clause: exterior product is an isomorphism for every
  pair of smooth projective schemes. -/
  axiomA5 : ∀ X Y, Function.Bijective (kunnethMap X Y)
  /-- Tate-coordinate cycle-class homomorphism. `coordinateTwistedCycleClass` is its
  legacy coordinate adapter; genuine external data are supplied separately. -/
  cycleClass : ∀ X, CH X →+ H X
  /-- A codimension-i cycle has cohomological degree 2i in Tate coordinates.
  Its legacy twist is exposed by `coordinateTwistedCycleClass`. -/
  cycleClass_mem : ∀ X (i : ℤ) (z : CHgrade X i),
    cycleClass X z ∈ Hgrade X (2 * i)
  /-- Cycle classes commute with pullback. -/
  cycleClass_pullback : ∀ {X Y : V} (f : X ⟶ Y) (z : CH Y),
    cycleClass X (cyclePullback f z) = pullback f (cycleClass Y z)
  /-- Cycle classes carry intersection products to cup products. -/
  cycleClass_mul : ∀ X (a b : CH X),
    cycleClass X (a * b) = cycleClass X a * cycleClass X b
  /-- The diagonal cycle of a nonempty equidimensional scheme has codimension its
  dimension. Its normalization is fixed by `diagonalCycle_eq_pushforward`. -/
  diagonalCycle : ∀ {X d}, IsNonemptyEquidimensional X d →
    CHgrade (product X X) d
  /-- The diagonal cycle is the pushforward of the Chow unit along the actual
  product diagonal, transported through the fully faithful presentation. This
  anchors the cycle used in (A6), rather than merely specifying its codimension.
  `HasGeometricDiagonal` additionally identifies it in geometric Chow homology. -/
  diagonalCycle_eq_pushforward : ∀ {X d} (hX : IsNonemptyEquidimensional X d),
    (diagonalCycle hX : CH (product X X)) =
      cyclePushforward
        (scheme_fullyFaithful.preimage
          (Limits.prod.lift (𝟙 (scheme.obj X)) (𝟙 (scheme.obj X)) ≫
            (schemeProduct X X).inv)) (1 : CH X)
  /-- The cycle class of a product diagonal is the exterior product of the two
  factor diagonal classes after regrouping tensor factors. -/
  diagonalCycle_product : ∀ {X Y d e}
      (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e),
    cycleClass (product (product X Y) (product X Y))
        (diagonalCycle (product_isNonemptyEquidimensional hX hY)) =
      kunnethMap (product X Y) (product X Y)
        (TensorProduct.map (kunnethMap X Y) (kunnethMap X Y)
          ((tensorInterchange F (Hgrade X) (Hgrade Y)
              (Hgrade_isInternal X) (Hgrade_isInternal Y)).symm
            ((LinearEquiv.ofBijective (kunnethMap X X) (axiomA5 X X)).symm
                (cycleClass (product X X) (diagonalCycle hX)) ⊗ₜ[F]
              (LinearEquiv.ofBijective (kunnethMap Y Y) (axiomA5 Y Y)).symm
                (cycleClass (product Y Y) (diagonalCycle hY)))))
  /-- Chosen normalized trace witness in Tate coordinates, zero outside degree
  2d. This is supplied data, never chosen from an unproved existence theorem. -/
  integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F
  /-- The total trace vanishes outside cohomological degree `2 * d` (Tate coordinates). -/
  integral_vanishes : ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (p : ℤ), p ≠ (2 * (d : ℤ)) →
    ∀ a : Hgrade X p, integral hX a = 0
  /-- Axiom (A6): contracting the diagonal class by the normalized trace gives the
  cohomological unit. -/
  integral_normalized : ∀ {X d} (hX : IsNonemptyEquidimensional X d),
    contractRight (integral hX)
        ((LinearEquiv.ofBijective (kunnethMap X X) (axiomA5 X X)).symm
          (cycleClass (product X X) (diagonalCycle hX))) = 1
  /-- Source (A6): existence of a linear functional on the externally twisted
  top degree. Its zero extension contracts the canonical twisted diagonal to 1.
  The supplied coordinate trace above is chosen normalized witness data. -/
  axiomA6 : ∀ {X d} (hX : IsNonemptyEquidimensional X d),
    ∃ ell : Tate.Twist F TateLine (Hgrade X (2 * (d : ℤ))) d →ₗ[F] F,
      contractTwistedRight (extendTopTrace (Hgrade X) (Hgrade_isInternal X) d ell)
        (TensorProduct.map LinearMap.id
          (Tate.trivialization tateLine_rank (H X) (d : ℤ)).symm.toLinearMap
          ((LinearEquiv.ofBijective (kunnethMap X X)
            (axiomA5 X X)).symm
            (cycleClass (product X X) (diagonalCycle hX)))) = 1
  /-- The assertion that a morphism is the blowup of a smooth center. -/
  IsBlowupOfSmoothCenter : ∀ {X' X : V}, (X' ⟶ X) → Prop
  /-- Axiom (A7): pullback by the blowup of a smooth center is injective. -/
  axiomA7 : ∀ {X' X : V} (b : X' ⟶ X),
    IsBlowupOfSmoothCenter b → Function.Injective (pullback b)

namespace SchemePreWeilTheory

section LegacyProjections

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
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


/- Source-compatible names for the inherited presentation projections.
The stored data and laws belong only to `SmoothProjectivePresentation`. -/
namespace PresentationProjection

variable (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
  cyclePullback cyclePushforward pointCycle H Picard)

abbrev scheme := T.toSmoothProjectivePresentation.scheme
abbrev scheme_fullyFaithful := T.toSmoothProjectivePresentation.scheme_fullyFaithful
abbrev smooth := T.toSmoothProjectivePresentation.smooth
abbrev projective := T.toSmoothProjectivePresentation.projective
abbrev dimension_eq := T.toSmoothProjectivePresentation.dimension_eq
abbrev schemeProduct := T.toSmoothProjectivePresentation.schemeProduct
abbrev scheme_fst := T.toSmoothProjectivePresentation.scheme_fst
abbrev scheme_snd := T.toSmoothProjectivePresentation.scheme_snd
abbrev schemePoint := T.toSmoothProjectivePresentation.schemePoint
abbrev structureMorphism := T.toSmoothProjectivePresentation.structureMorphism
abbrev scheme_structureMorphism := T.toSmoothProjectivePresentation.scheme_structureMorphism
abbrev scheme_essentiallySurjective := T.toSmoothProjectivePresentation.scheme_essentiallySurjective
abbrev cyclePullback_id := T.toSmoothProjectivePresentation.cyclePullback_id
abbrev cyclePullback_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :=
  T.toSmoothProjectivePresentation.cyclePullback_comp f g
abbrev cyclePushforward_id := T.toSmoothProjectivePresentation.cyclePushforward_id
abbrev cyclePushforward_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :=
  T.toSmoothProjectivePresentation.cyclePushforward_comp f g

end PresentationProjection

export PresentationProjection (scheme scheme_fullyFaithful smooth projective dimension_eq
  schemeProduct scheme_fst scheme_snd schemePoint structureMorphism scheme_structureMorphism
  scheme_essentiallySurjective cyclePullback_id cyclePullback_comp cyclePushforward_id
  cyclePushforward_comp)

end LegacyProjections

/-- The source diagonal-class relation (Stacks, lines 55516-55533).
It records the balanced class identity and the canonical point diagonal.
This explicit Prop mixin is an axiom of the abstract layer. Stacks derives
it geometrically from the diagonal in Section 45.14; scheme-level anchoring
is tracked by RL-2194. -/
class HasDiagonalClassRelation
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) : Prop where
  balanced : ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (a : H X),
    T.cycleClass (product X X) (T.diagonalCycle hX) * T.pullback (fst X X) a =
      T.cycleClass (product X X) (T.diagonalCycle hX) * T.pullback (snd X X) a
  point : ∀ hpoint : T.IsNonemptyEquidimensional point 0,
    T.cycleClass (product point point) (T.diagonalCycle hpoint) =
      T.kunnethMap point point ((1 : H point) ⊗ₜ[F] (1 : H point))



/-- The canonical Künneth preimage of the cycle class of the diagonal. -/
noncomputable def diagonalTensor
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) : H X ⊗[F] H X :=
  (LinearEquiv.ofBijective (T.kunnethMap X X) (T.axiomA5 X X)).symm
    (T.cycleClass (product X X) (T.diagonalCycle hX))

/-- The canonical diagonal tensor maps to the cycle class of the diagonal. -/
theorem diagonalTensor_spec
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    T.kunnethMap X X (T.diagonalTensor hX) =
      T.cycleClass (product X X) (T.diagonalCycle hX) := sorry

/-- The diagonal tensor of a product is the regrouped tensor product of the two
factor diagonal tensors. -/
theorem diagonalTensor_product
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) :
    tensorInterchange F (T.Hgrade X) (T.Hgrade Y)
        (T.Hgrade_isInternal X) (T.Hgrade_isInternal Y)
        (TensorProduct.map
          (LinearEquiv.ofBijective (T.kunnethMap X Y)
            (T.axiomA5 X Y)).symm.toLinearMap
          (LinearEquiv.ofBijective (T.kunnethMap X Y)
            (T.axiomA5 X Y)).symm.toLinearMap
          (T.diagonalTensor (T.product_isNonemptyEquidimensional hX hY))) =
      T.diagonalTensor hX ⊗ₜ[F] T.diagonalTensor hY := sorry

/-- The normalized diagonal equation uniquely characterizes the trace. -/
theorem axiomA6_unique
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (trace : H X →ₗ[F] F) :
    contractRight trace (T.diagonalTensor hX) = 1 → trace = T.integral hX := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry


variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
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

/-- Attach the explicitly supplied geometric Chow comparison to a pre-Weil
presentation. This comparison is additional data, not a consequence of (A1)--(A7). -/
def toSmoothProjectiveContext
    (chowEquiv : ∀ X, letI := T.toSmoothProjectivePresentation.smooth X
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
    : SmoothProjectiveContext k V dimension product fst snd point CH CHgrade
        cyclePullback cyclePushforward pointCycle :=
  T.toSmoothProjectivePresentation.toSmoothProjectiveContext chowEquiv chowGrade_eq
    chowPullback_eq chowPushforward_eq pointCycle_eq

/-- Pullback along a presented isomorphism is bijective, by functoriality. -/
theorem pullback_bijective_of_iso {X Y : V} (e : X ≅ Y) :
    Function.Bijective (T.pullback e.hom) := by
  have hleft (a : H Y) : T.pullback e.inv (T.pullback e.hom a) = a := by
    rw [← AlgHom.comp_apply, ← T.pullback_comp, e.inv_hom_id, T.pullback_id]
    rfl
  have hright (a : H X) : T.pullback e.hom (T.pullback e.inv a) = a := by
    rw [← AlgHom.comp_apply, ← T.pullback_comp, e.hom_inv_id, T.pullback_id]
    rfl
  exact ⟨fun a b h ↦ by simpa only [hleft] using congrArg (T.pullback e.inv) h,
    fun a ↦ ⟨T.pullback e.inv a, hright a⟩⟩

/-- External Tate twists of the singly graded total cohomology. -/
abbrev twistedCohomology
    (_T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) (X : V) (n : ℤ) := Tate.Twist F TateLine (H X) n

/-- A homogeneous degree with an external Tate twist. There is no inclusion of
all twists as independent summands of H X. -/
abbrev twistedGrade (X : V) (i n : ℤ) := Tate.Twist F TateLine (T.Hgrade X i) n

/-- External first Chern data on the presented Picard groups. The coordinate
comparison with the stored class is a separate property. -/
abbrev ExternalFirstChernClass :=
  ∀ X, Picard X →+ T.twistedGrade X 2 1

/-- Compatibility of supplied external first Chern data with the stored coordinates. -/
def ExternalFirstChernClassCoordinates (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ X L, Tate.trivialization T.tateLine_rank (T.Hgrade X 2) 1 (c1 X L) =
    T.firstChernClass X L

/-- Reindex an external twist along an equality of its integer indices. -/
def externalTwistCongr (X : V) {r s : ℤ} (h : r = s) :
    T.twistedCohomology X r ≃ₗ[F] T.twistedCohomology X s := by
  subst s
  exact LinearEquiv.refl F _

/-- External cycle-class data, supplied in each codimension. Unlike the legacy
`coordinateTwistedCycleClass` adapter, this datum is not reconstructed from a line coordinate.
Compatibility with products, pullbacks and Cartier classes is a separate property. -/
abbrev ExternalCycleClass :=
  ∀ (X : V) (i : ℤ), CHgrade X i →+ T.twistedGrade X (2 * i) i

/-- Consume independently supplied external Chow classes. No Tate coordinate
is chosen, and the stored coordinate cycle map is not consulted. -/
def twistedCycleClass (gamma : T.ExternalCycleClass) (X : V) (i : ℤ) :
    CHgrade X i →+ T.twistedGrade X (2 * i) i := gamma X i

@[simp] theorem twistedCycleClass_apply (gamma : T.ExternalCycleClass)
    (X : V) (i : ℤ) (z : CHgrade X i) :
    T.twistedCycleClass gamma X i z = gamma X i z := rfl

/-- External top trace data for the specified geometric dimension. Normalization
is a separate property (`ExternalTraceNormalized`), not a choice of coordinates. -/
abbrev ExternalTopTrace {X : V} {d : ℕ}
    (_hX : T.IsNonemptyEquidimensional X d) :=
  T.twistedGrade X (2 * (d : ℤ)) d →ₗ[F] F

/-- Cup product on external twists, using canonical multiplication of Tate powers. -/
def externalCup (X : V) (r s : ℤ) :
    T.twistedCohomology X r ⊗[F] T.twistedCohomology X s →ₗ[F]
      T.twistedCohomology X (r + s) :=
  Tate.tensorMap T.tateLine_rank (TensorProduct.lift (LinearMap.mul F (H X))) r s

/-- Named source of the inverse used by the external diagonal consumer.  The
Künneth morphism is the canonical one stored in the pre-Weil theory, and its
bijectivity is the corresponding A5 field. -/
theorem externalKunneth_bijective (X Y : V) :
    Function.Bijective (T.kunnethMap X Y) := T.axiomA5 X Y

/-- The external tensor of the diagonal cycle stored in `T`, obtained from the
supplied cycle class by
inverting the specified Künneth map. A5 certifies this map, so no arbitrary
isomorphism or Tate-line coordinate is used. Identifying the stored cycle with
the represented geometric diagonal remains a separate geometric obligation. -/
def externalDiagonalTensor (gamma : T.ExternalCycleClass)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    H X ⊗[F] T.twistedCohomology X d :=
  (TensorProduct.assoc F (H X) (H X) (Tate.Power F TateLine (d : ℤ)))
    (TensorProduct.map
      (LinearEquiv.ofBijective (T.kunnethMap X X)
        (T.externalKunneth_bijective X X)).symm.toLinearMap
      LinearMap.id
      (twistedInclusion (T.Hgrade (product X X)) (2 * (d : ℤ)) d
        (T.twistedCycleClass gamma (product X X) d (T.diagonalCycle hX))))

/-- The canonical Künneth map sends the external diagonal tensor back to
the supplied Chow class. This computation is independent of the stored cycle
map, the stored integral, and all choices of Tate coordinates. -/
theorem externalDiagonalTensor_spec (gamma : T.ExternalCycleClass)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    TensorProduct.map (T.kunnethMap X X) LinearMap.id
      ((TensorProduct.assoc F (H X) (H X) (Tate.Power F TateLine (d : ℤ))).symm
        (T.externalDiagonalTensor gamma hX)) =
      twistedInclusion (T.Hgrade (product X X)) (2 * (d : ℤ)) d
        (gamma (product X X) d (T.diagonalCycle hX)) := by
  unfold externalDiagonalTensor
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_map]
  simp only [LinearMap.id_comp]
  have hinv : (T.kunnethMap X X).comp
      (LinearEquiv.ofBijective (T.kunnethMap X X)
        (T.externalKunneth_bijective X X)).symm.toLinearMap = LinearMap.id := by
    ext a
    exact (LinearEquiv.ofBijective (T.kunnethMap X X)
      (T.externalKunneth_bijective X X)).apply_symm_apply a
  rw [hinv]
  simp only [TensorProduct.map_id, LinearMap.id_apply]
  rfl

/-- A6 normalization for independently supplied external cycle and trace data. -/
def ExternalTraceNormalized (gamma : T.ExternalCycleClass)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) : Prop :=
  contractTwistedRight
    (extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d ell)
    (T.externalDiagonalTensor gamma hX) = 1

/-- The Tate shift uses canonical multiplication of genuine tensor powers. -/
def tateTwist (X : V) (i n : ℤ) :
    T.twistedGrade X i n ⊗[F] TateLine ≃ₗ[F] T.twistedGrade X i (n + 1) :=
  Tate.shift T.tateLine_rank (T.Hgrade X i) n

/-- Legacy coordinate adapter for the stored first Chern class. -/
def coordinateFirstChernClass (X : V) : Picard X →+ T.twistedGrade X 2 1 :=
  (Tate.trivialization T.tateLine_rank (T.Hgrade X 2) 1).symm.toLinearMap.toAddMonoidHom.comp
    (T.firstChernClass X)

/-- Consume independently supplied external first Chern data. -/
def twistedFirstChernClass (c1 : T.ExternalFirstChernClass) (X : V) :
    Picard X →+ T.twistedGrade X 2 1 :=
  c1 X

@[simp] theorem twistedFirstChernClass_apply (c1 : T.ExternalFirstChernClass)
    (X : V) (L : Picard X) : T.twistedFirstChernClass c1 X L = c1 X L := rfl

/-- Coordinate compatibility identifies the supplied class with the legacy adapter. -/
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

/-- Legacy coordinate adapter; use `ExternalCycleClass` for external source data.
The degreewise cycle class with its source-prescribed external Tate twist. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def coordinateTwistedCycleClass (X : V) (i : ℤ) : CHgrade X i →+ T.twistedGrade X (2 * i) i :=
  (Tate.trivialization T.tateLine_rank (T.Hgrade X (2 * i)) i).symm.toLinearMap.toAddMonoidHom.comp
    { toFun := fun z ↦ ⟨T.cycleClass X z, T.cycleClass_mem X i z⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext ((T.cycleClass X).map_add a b) }

/-- Comparison of supplied external cycle data with the legacy coordinate
formula. This condition is not assumed when constructing the external diagonal. -/
def ExternalCycleClassCoordinates (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X i z, gamma X i z = T.coordinateTwistedCycleClass X i z

/-- Pullback acts on a fixed external twist. -/
def twistedPullback {X Y : V} (f : X ⟶ Y) (n : ℤ) :
    T.twistedCohomology Y n →ₗ[F] T.twistedCohomology X n :=
  TensorProduct.map (T.pullback f).toLinearMap LinearMap.id

/-- Pullback compatibility for an externally supplied Chow cycle class.  The
statement is made after inclusion into total twisted cohomology, so it does
not identify different graded subtypes by a coordinate choice on the Tate
line. -/
def ExternalCycleClassNatural (gamma : T.ExternalCycleClass) : Prop :=
  ∀ {X Y : V} (f : X ⟶ Y) (i : ℤ) (z : CHgrade Y i),
    T.twistedPullback f i
        (twistedInclusion (T.Hgrade Y) (2 * i) i (gamma Y i z)) =
      twistedInclusion (T.Hgrade X) (2 * i) i
        (gamma X i ⟨cyclePullback f z, (cyclePullback f).map_mem z.property⟩)

/-- Multiplicativity of an external cycle class with respect to the genuine
Chow intersection product and the canonical Tate tensor multiplication. -/
def ExternalCycleClassMultiplicative (gamma : T.ExternalCycleClass) : Prop :=
  ∀ (X : V) (i j : ℤ) (a : CHgrade X i) (b : CHgrade X j)
    (c : CHgrade X (i + j)), (c : CH X) = (a : CH X) * b →
      twistedInclusion (T.Hgrade X) (2 * (i + j)) (i + j) (gamma X (i + j) c) =
        T.externalCup X i j
          (twistedInclusion (T.Hgrade X) (2 * i) i (gamma X i a) ⊗ₜ[F]
            twistedInclusion (T.Hgrade X) (2 * j) j (gamma X j b))

/-- The Chow unit is sent to the cohomological unit in the empty Tate power. -/
def ExternalCycleClassUnital (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X, twistedInclusion (T.Hgrade X) (2 * 0) 0 (gamma X 0 (1 : CHgrade X 0)) =
    (1 : H X) ⊗ₜ[F]
      ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm (1 : F) :
        Tate.Power F TateLine 0)

/-- Cartier normalization on the actual represented scheme and its canonical
Picard group. The divisor cycle is its Chow pushforward of the unit. -/
def ExternalCycleClassCartier (gamma : T.ExternalCycleClass)
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : AlgebraicGeometry.IsEffectiveCartierDivisor (T.scheme.map i).left)
    (z : CHgrade X 1),
    (z : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
      gamma X 1 z = c1 X
        (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi)

/-- Genuine external Chow data.  The cycle map is supplied by the geometric
Chow/cohomology comparison; the four laws below record its independent
compatibility with pullback, intersection, the unit, and Cartier divisors. -/
structure ExternalCycleClassData
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1) where
  gamma : T.ExternalCycleClass
  natural : T.ExternalCycleClassNatural gamma
  multiplicative : T.ExternalCycleClassMultiplicative gamma
  unital : T.ExternalCycleClassUnital gamma
  cartier : T.ExternalCycleClassCartier gamma c1

/-- The diagonal consumer for genuine external Chow data.  The compatibility
proofs are carried by `data`; only its supplied cycle map is consumed by the
canonical Künneth inverse. -/
def externalDiagonalTensor_ofData (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    H X ⊗[F] T.twistedCohomology X d :=
  T.externalDiagonalTensor data.gamma hX

/-- A6 normalization phrased for the bundled genuine Chow data. -/
def ExternalTraceNormalizedData (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1)
    (data : T.ExternalCycleClassData c1)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) : Prop :=
  T.ExternalTraceNormalized data.gamma hX ell

/-- Legacy coordinate adapter; use `ExternalTopTrace` for external source data.
The chosen normalized trace as a functional on externally twisted cohomology.
The stored integral is its coordinate functional, not a functional on a sum of twists. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedIntegral {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    T.twistedCohomology X d →ₗ[F] F :=
  (T.integral hX).comp (Tate.trivialization T.tateLine_rank (H X) d).toLinearMap

/-- The top-degree restriction of the chosen twisted trace. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedTopIntegral {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    T.twistedGrade X (2 * (d : ℤ)) d →ₗ[F] F :=
  (T.twistedIntegral hX).comp (twistedInclusion (T.Hgrade X) (2 * (d : ℤ)) d)

/-- The legacy top trace is a coordinate comparison for external trace data,
not a construction required by `externalPushforward` or the external pairing. -/
def ExternalTopTraceCoordinates {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX) : Prop :=
  ell = T.twistedTopIntegral hX

/-- The Künneth map on external twists, using canonical Tate multiplication. -/
def twistedKunnethMap (X Y : V) (r s : ℤ) :
    T.twistedCohomology X r ⊗[F] T.twistedCohomology Y s →ₗ[F]
      T.twistedCohomology (product X Y) (r + s) :=
  Tate.tensorMap T.tateLine_rank (T.kunnethMap X Y) r s

/-- The diagonal class lives in H(X) ⊗ H(X)(d), with an external twist on the
right factor, rather than in an algebra containing all twists. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedDiagonalTensor {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    H X ⊗[F] T.twistedCohomology X d :=
  TensorProduct.map LinearMap.id
    (Tate.trivialization T.tateLine_rank (H X) d).symm.toLinearMap (T.diagonalTensor hX)

/-- Twisted Künneth sends the derived diagonal tensor to the external
cycle class of the geometric diagonal. -/
theorem twistedDiagonalTensor_spec {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) :
    TensorProduct.map (T.kunnethMap X X) LinearMap.id
      ((TensorProduct.assoc F (H X) (H X) (Tate.Power F TateLine (d : ℤ))).symm
        (T.twistedDiagonalTensor hX)) =
      twistedInclusion (T.Hgrade (product X X)) (2 * (d : ℤ)) d
        (T.coordinateTwistedCycleClass (product X X) d (T.diagonalCycle hX)) := sorry

/-- The supplied trace coordinates give normalized chosen witness data for A6. -/
theorem twistedIntegral_normalized {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) :
    contractTwistedRight (T.twistedIntegral hX) (T.twistedDiagonalTensor hX) = 1 := sorry

/-- The source's uniqueness assertion compares functionals on the twisted top
cohomological degree, after their canonical zero extension. -/
theorem sourceAxiomA6_unique [T.HasDiagonalClassRelation]
     {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.twistedGrade X (2 * (d : ℤ)) d →ₗ[F] F) :
    contractTwistedRight (extendTopTrace (T.Hgrade X) (T.Hgrade_isInternal X) d ell)
      (T.twistedDiagonalTensor hX) = 1 → ell = T.twistedTopIntegral hX := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

end SchemePreWeilTheory

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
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

/-- The exterior-product map of a scheme pre-Weil theory is bijective. -/
theorem kunnethMap_bijective_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (X Y : V) :
    Function.Bijective (T.kunnethMap X Y) := T.axiomA5 X Y

/-- Integration on a product is the tensor-product trace transported across the
Künneth isomorphism. -/
theorem integral_eq_tensorProductTrace_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    (X Y : V) {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) :
    T.integral (T.product_isNonemptyEquidimensional hX hY) =
      tensorProductTrace (T.kunnethMap X Y)
        (kunnethMap_bijective_of_axiomsA1ToA7 T X Y)
        (T.integral hX) (T.integral hY) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

/-- The integral of an exterior product is the product of the two integrals. -/
theorem integral_kunnethMap_tmul_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    (X Y : V) {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (a : H X) (b : H Y) :
    T.integral (T.product_isNonemptyEquidimensional hX hY)
        (T.kunnethMap X Y (a ⊗ₜ[F] b)) =
      T.integral hX a * T.integral hY b := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

/-- The product-trace identity on the actual external dimension twists. -/
theorem twistedIntegral_kunnethMap_tmul_of_axiomsA1ToA7
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard) [T.HasDiagonalClassRelation]
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e)
    (a : T.twistedCohomology X d) (b : T.twistedCohomology Y e) :
    T.twistedIntegral (T.product_isNonemptyEquidimensional hX hY)
        (T.twistedKunnethMap X Y d e (a ⊗ₜ[F] b)) =
      T.twistedIntegral hX a * T.twistedIntegral hY b := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

end WeilCohomology
