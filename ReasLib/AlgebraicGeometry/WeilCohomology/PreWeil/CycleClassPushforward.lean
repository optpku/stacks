module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemeAxiomA8
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemePushforward
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology.SchemePreWeilTheory

/-- The comparison owner detects the grading of a supplied Chow pushforward.
Unlike the conditional field in `RespectsOperations`, this property requires an
actual homogeneous representative of every homogeneous pushforward and records
the canonical geometric cap-pushforward equation for that representative. -/
def _root_.WeilCohomology.SchemeChowComparison.RespectsGradedPushforward
    {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {scheme : V ⥤ SchemeOverField k} {CH : V → Type y}
    [∀ X, CommRing (CH X)] {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (CHgrade X)]
    {IsNonemptyEquidimensional : V → ℕ → Prop}
    [∀ X, LocallyOfFiniteType (scheme.obj X).hom]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    (C : SchemeChowComparison k scheme CH CHgrade IsNonemptyEquidimensional) : Prop :=
  ∀ {X Y : V} {d e : ℕ}
    (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
    (a : CHgrade X i) [IsProper (scheme.map f).left],
    ∃ b : CHgrade Y (i + ((e : ℤ) - d)),
      (b : CH Y) = cyclePushforward f (a : CH X) ∧
        HEq
          (SchemeChowComparison.capFundamental (scheme.obj Y) e
            (i + ((e : ℤ) - d)) ((C.operational Y (i + ((e : ℤ) - d))) b))
          (ChowGroup.map (fun _ ↦ 0) (scheme.obj X) (scheme.obj Y) (scheme.map f)
            ((d : ℤ) - i)
            (SchemeChowComparison.capFundamental (scheme.obj X) d i
              ((C.operational X i) a)))

/-- A comparison respecting graded pushforward gives its codimension shift
without choosing a homogeneous representative as data. -/
theorem _root_.WeilCohomology.SchemeChowComparison.RespectsGradedPushforward.mem
    {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {scheme : V ⥤ SchemeOverField k} {CH : V → Type y}
    [∀ X, CommRing (CH X)] {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (CHgrade X)]
    {IsNonemptyEquidimensional : V → ℕ → Prop}
    [∀ X, LocallyOfFiniteType (scheme.obj X).hom]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {C : SchemeChowComparison k scheme CH CHgrade IsNonemptyEquidimensional}
    (hCgrade : C.RespectsGradedPushforward
      (cyclePullback := cyclePullback) (cyclePushforward := cyclePushforward))
    {X Y : V} {d e : ℕ}
    (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
    (a : CHgrade X i) [IsProper (scheme.map f).left] :
    cyclePushforward f a ∈ CHgrade Y (i + ((e : ℤ) - d)) := by
  obtain ⟨b, hb, _⟩ := hCgrade hX hY f i a
  rw [← hb]
  exact b.property

/-- The supplied diagonal cycle is the actual geometric diagonal. The comparison
is evaluated on the fundamental cycle of the represented product; the right side
uses the canonical product diagonal transported through the supplied product
isomorphism. This fixes the normalization used by axiom (A6), independently of
any cohomological pushforward conclusion. -/
def HasGeometricDiagonal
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
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)) : Prop :=
  letI : ∀ X, LocallyOfFiniteType (T.scheme.obj X).hom :=
    fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType
  letI : ∀ X, Projective (T.scheme.obj X).hom := T.projective
  ∀ {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d),
    let delta : T.scheme.obj X ⟶ T.scheme.obj (product X X) :=
      Limits.prod.lift (𝟙 _) (𝟙 _) ≫ (T.schemeProduct X X).inv
    letI : IsProper (delta.left ≫ (T.scheme.obj (product X X)).hom) := by
      simpa using (T.projective X).isProper
    letI : IsProper delta.left :=
      IsProper.of_comp delta.left (T.scheme.obj (product X X)).hom
    HEq
      (SchemeChowComparison.capFundamental (T.scheme.obj (product X X)) (d + d) d
        (C.operational (product X X) d (T.diagonalCycle hX)))
      (ChowGroup.map (fun _ ↦ 0) (T.scheme.obj X) (T.scheme.obj (product X X)) delta d
        (RelativeChow.fundamentalClass (fun _ ↦ 0) (T.scheme.obj X) d))

section GeometricDiagonalMorphism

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

/-- The represented diagonal, using the inverse on hom-sets supplied by the
fully faithful presentation.  No object or morphism is chosen from an existence theorem. -/
def diagonalMorphism (X : V) : X ⟶ product X X :=
  T.scheme_fullyFaithful.preimage
    (Limits.prod.lift (𝟙 _) (𝟙 _) ≫ (T.schemeProduct X X).inv)

/-- The cycle used in (A6) is the unit pushed forward along the represented
geometric diagonal. No cohomological pushforward compatibility is assumed. -/
theorem diagonalCycle_eq_diagonalMorphism_pushforward
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    (T.diagonalCycle hX : CH (product X X)) =
      cyclePushforward (T.diagonalMorphism X) (1 : CH X) :=
  T.diagonalCycle_eq_pushforward hX

/-- The represented diagonal maps to the canonical geometric product diagonal. -/
theorem map_diagonalMorphism (X : V) :
    T.scheme.map (T.diagonalMorphism X) =
      Limits.prod.lift (𝟙 _) (𝟙 _) ≫ (T.schemeProduct X X).inv :=
  T.scheme_fullyFaithful.map_preimage _

@[simp]
theorem diagonalMorphism_fst (X : V) : T.diagonalMorphism X ≫ fst X X = 𝟙 X := by
  apply T.scheme_fullyFaithful.map_injective
  rw [T.scheme.map_comp, T.map_diagonalMorphism, T.scheme_fst, T.scheme.map_id]
  simp [Category.assoc, Limits.prod.lift_fst]

@[simp]
theorem diagonalMorphism_snd (X : V) : T.diagonalMorphism X ≫ snd X X = 𝟙 X := by
  apply T.scheme_fullyFaithful.map_injective
  rw [T.scheme.map_comp, T.map_diagonalMorphism, T.scheme_snd, T.scheme.map_id]
  simp [Category.assoc, Limits.prod.lift_snd]

/-- Over the distinguished point the actual diagonal is the fundamental unit.
The operational comparison must preserve the unit; an arbitrary additive Chow
comparison does not imply this normalization. -/
theorem pointDiagonalCycle_eq_one
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hpoint : T.IsNonemptyEquidimensional point 0) :
    (T.diagonalCycle hpoint : CH (product point point)) = 1 := by
  sorry

end GeometricDiagonalMorphism

/-- Under a geometric Chow comparison whose graded pushforward and diagonal are canonical,
the cycle-class map commutes with Chow pushforward and cohomological
pushforward on every cycle of nonempty equidimensional objects. -/
theorem cycleClass_pushforward_of_axiomsA1ToA8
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
    (C : @SchemeChowComparison k _ V _ T.scheme CH _ CHgrade
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType))
    (hC : @SchemeChowComparison.RespectsOperations k _ V _
      T.scheme CH _ CHgrade _ T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      C cyclePullback cyclePushforward)
    (hCgrade : @SchemeChowComparison.RespectsGradedPushforward k _ V _ T.scheme CH _ CHgrade _
      T.IsNonemptyEquidimensional
      (fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType)
      cyclePullback cyclePushforward C)
    (hCdiagonal : T.HasGeometricDiagonal C)
    (hA8 : T.SatisfiesAxiomA8) {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X) :
    T.cycleClass Y (cyclePushforward f alpha) =
      T.pushforward hX hY f (T.cycleClass X alpha) := by
  have hdiagonal : T.HasDiagonalClassRelation := inferInstance
  sorry

end WeilCohomology.SchemePreWeilTheory
