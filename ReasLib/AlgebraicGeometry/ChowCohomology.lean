module

public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import Mathlib.Algebra.DirectSum.Ring

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

variable {S X : Scheme.{u}} (delta : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction delta] [LocallyOfFiniteType p]

/-- The structure morphism of `Over.mk p` inherits local finite type from `p`. -/
instance instLocallyOfFiniteTypeOverMk : LocallyOfFiniteType (Over.mk p).hom := inferInstance

/-- The degree-`n` group `Aⁿ(X ⟶ X)` of concrete bivariant classes on the identity of
`Over.mk p`. -/
abbrev degree (n : ℤ) : Type (u + 1) :=
  BivariantClass delta (𝟙 (Over.mk p)) n

/-- The degree-`n` piece is the concrete bivariant-class carrier of the identity of
`Over.mk p`. -/
theorem degree_def (n : ℤ) :
    degree delta p n =
      BivariantClass delta (𝟙 (Over.mk p)) n := sorry

/-- Compatibility alias for the pointwise sum of identity bivariant classes. -/
abbrev addClass {n : ℤ} (a b : degree delta p n) : degree delta p n := a + b

/-- The sum class acts by the pointwise sum of the two cap maps. -/
theorem addClass_apply {n : ℤ} (a b : degree delta p n) {X' Y' : Over S}
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ Over.mk p) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk p)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (𝟙 X) g.left) (k : ℤ) :
    (addClass delta p a b).cap i f' g square k =
      a.cap i f' g square k + b.cap i f' g square k := rfl

/-- The degree calculation for composing classes of degrees `i` and `j`. -/
theorem compositionDegree (k i j : ℤ) :
    (k - j) - i = k - (i + j) := BivariantClass.compDegree k i j

/-- The cap family obtained by composing two identity-morphism bivariant classes. -/
def mulCap {i j : ℤ} (a : degree delta p i)
    (b : degree delta p j) :
    BivariantClass.CapFamily delta (𝟙 (Over.mk p)) (i + j) :=
  fun {_ Y'} _ _ l f' g _ square k ↦
    (RelativeChow.castDegree delta (X := _) (compositionDegree k i j)).comp
      ((a.cap l f' g square (k - j)).comp
        (b.cap g (𝟙 Y') g IsPullback.of_id_snd k))

/-- Identity proper pushforward on relative Chow groups is the identity map. -/
theorem map_identity (Y : Over S) [LocallyOfFiniteType Y.hom] (k : ℤ)
    (alpha : RelativeChow delta Y k) :
    ChowGroup.map delta Y Y (𝟙 Y) k alpha = alpha := by
  refine QuotientAddGroup.induction_on alpha ?_
  intro c
  simp only [ChowGroup.map, QuotientAddGroup.map_mk, Over.id_left,
    CycleGroup.mapHom_id, AddMonoidHom.id_apply]

/-- For identity classes, canonical-pullback composition agrees with the cap formula
using the given test scheme as intermediate object. The comparison projection is an
isomorphism, so proper compatibility applies to both classes. -/
theorem comp_cap_identity {i j : ℤ} (a : degree delta p i) (b : degree delta p j)
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (l : X' ⟶ Over.mk p) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk p)
    [LocallyOfFiniteType g.left]
    (square : IsPullback l.left f'.left ((𝟙 (Over.mk p)) ≫ 𝟙 (Over.mk p)).left g.left)
    (k : ℤ) :
    (BivariantClass.comp delta (𝟙 (Over.mk p)) (𝟙 (Over.mk p)) a b).cap
        l f' g square k =
      mulCap delta p a b l f' g (by simpa only [Category.id_comp] using square) k := by
  let P := BivariantClass.ComponentRestriction.baseChange (𝟙 (Over.mk p)) g
  letI : LocallyOfFiniteType P.hom :=
    BivariantClass.ComponentRestriction.locallyOfFiniteTypeBaseChange (𝟙 (Over.mk p)) g
  let s : P ⟶ Over.mk p :=
    BivariantClass.ComponentRestriction.baseChangeToSource (𝟙 (Over.mk p)) g
  letI : LocallyOfFiniteType s.left :=
    BivariantClass.locallyOfFiniteTypeBaseChangeToSource (𝟙 (Over.mk p)) g
  let t : P ⟶ Y' :=
    BivariantClass.ComponentRestriction.baseChangeToTarget (𝟙 (Over.mk p)) g
  have pb := BivariantClass.ComponentRestriction.baseChange_isPullback (𝟙 (Over.mk p)) g
  letI : IsIso t.left := pb.isIso_snd_of_isIso
  letI : IsProper t.left := MorphismProperty.of_isIso @IsProper _
  let L : X' ⟶ P :=
    BivariantClass.compLift (𝟙 (Over.mk p)) (𝟙 (Over.mk p)) l f' g square
  have ht : t ≫ g = s := by
    apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Over.id_left, Category.comp_id] using pb.w.symm
  have hLt : L.left ≫ t.left = f'.left := by
    exact pullback.lift_fst _ _ _
  have innerA : IsPullback (𝟙 X' : X' ⟶ X').left L.left f'.left t.left :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Over.id_left, Category.id_comp] using hLt.symm⟩
  have innerB : IsPullback t.left t.left (𝟙 Y' : Y' ⟶ Y').left (𝟙 Y' : Y' ⟶ Y').left :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hb (alpha : RelativeChow delta Y' k) :
      b.cap g (𝟙 Y') g IsPullback.of_id_snd k alpha =
        ChowGroup.map delta P Y' t (k - j) (b.cap s t g pb k alpha) := by
    simpa only [map_identity, Category.id_comp, ht] using
      b.map_proper g (𝟙 Y') g IsPullback.of_id_snd t t (𝟙 Y') innerB k alpha
  have ha (beta : RelativeChow delta P (k - j)) :
      a.cap l f' g (by simpa only [Category.id_comp] using square) (k - j)
          (ChowGroup.map delta P Y' t (k - j) beta) =
        a.cap l L s
          (BivariantClass.compLift_isPullback (𝟙 (Over.mk p)) (𝟙 (Over.mk p))
            l f' g square) (k - j) beta := by
    simpa only [map_identity, Category.id_comp, ht] using
      a.map_proper l f' g (by simpa only [Category.id_comp] using square)
        (𝟙 X') L t innerA (k - j) beta
  ext alpha
  change RelativeChow.castDegree delta (BivariantClass.compDegree k i j)
      (a.cap l L s _ (k - j) (b.cap s t g pb k alpha)) =
    RelativeChow.castDegree delta (compositionDegree k i j)
      (a.cap l f' g _ (k - j) (b.cap g (𝟙 Y') g IsPullback.of_id_snd k alpha))
  rw [hb, ha]

/-- Homogeneous multiplication is bivariant composition, transported along the
identity-composition equality. Its internal Chow degree cast is `compDegree`. -/
def mul {i j : ℤ} (a : degree delta p i)
    (b : degree delta p j) : degree delta p (i + j) := by
  change BivariantClass delta (𝟙 (Over.mk p)) (i + j)
  exact (Category.id_comp (𝟙 (Over.mk p))) ▸
    BivariantClass.comp delta (𝟙 (Over.mk p)) (𝟙 (Over.mk p)) a b

/-- Transport of the morphism index transports the square argument of a cap map. -/
theorem cap_transport {Y Z : Over S}
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    {f h : Y ⟶ Z} (e : f = h) {n : ℤ} (c : BivariantClass delta f n)
    {Y' Z' : Over S} [LocallyOfFiniteType Y'.hom] [LocallyOfFiniteType Z'.hom]
    (l : Y' ⟶ Y) (f' : Y' ⟶ Z') (g : Z' ⟶ Z) [LocallyOfFiniteType g.left]
    (square : IsPullback l.left f'.left h.left g.left) (k : ℤ) :
    (e ▸ c).cap l f' g square k =
      c.cap l f' g (e.symm ▸ square) k := by
  subst h
  rfl

/-- Homogeneous multiplication is computed pointwise by composition of cap operations. -/
theorem mul_cap {i j : ℤ} (a : degree delta p i) (b : degree delta p j)
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (l : X' ⟶ Over.mk p) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk p)
    [LocallyOfFiniteType g.left]
    (square : IsPullback l.left f'.left (𝟙 X) g.left) (k : ℤ) :
    (mul delta p a b).cap l f' g square k = mulCap delta p a b l f' g square k := by
  exact (cap_transport delta (Category.id_comp (𝟙 (Over.mk p)))
    (BivariantClass.comp delta (𝟙 (Over.mk p)) (𝟙 (Over.mk p)) a b)
    l f' g square k).trans (comp_cap_identity delta p a b l f' g _ k)

/-- The inverse underlying map of an isomorphism in `Over S` defines a morphism in the
opposite direction. -/
theorem inverseOver_fac {X' Y' : Over S} (f' : X' ⟶ Y') [IsIso f'.left] :
    inv f'.left ≫ X'.hom = Y'.hom := sorry

/-- The inverse over-morphism determined by an isomorphism on underlying schemes. -/
def inverseOver {X' Y' : Over S} (f' : X' ⟶ Y') [IsIso f'.left] : Y' ⟶ X' :=
  Over.homMk (inv f'.left) (inverseOver_fac f')

/-- The underlying map of `inverseOver f'` is the inverse of the underlying map of `f'`. -/
theorem inverseOver_left {X' Y' : Over S} (f' : X' ⟶ Y') [IsIso f'.left] :
    (inverseOver f').left = inv f'.left := sorry

/-- The underlying map of `inverseOver f'` is an isomorphism. -/
instance inverseOverLeftIsIso {X' Y' : Over S} (f' : X' ⟶ Y') [IsIso f'.left] :
    IsIso (inverseOver f').left := sorry

/-- An identity pullback square induces the cap family of the degree-zero identity class. -/
def identityCap : BivariantClass.CapFamily delta (𝟙 (Over.mk p)) 0 :=
  fun {X' Y'} _ _ _ f' _ _ square k ↦
    -- The displayed pullback of `𝟙 (Over.mk p)` proves this particular top map is an isomorphism.
    -- Local instance justification (proof-local temporary data): this `square` alone supplies `IsIso f'.left`.
    letI : IsIso f'.left := square.isIso_snd_of_isIso
    -- An inverse isomorphism of schemes is proper, as required by proper pushforward on Chow groups.
    -- Local instance justification (proof-local temporary data): this inverse of `f'` is used only in this cap value.
    letI : IsProper (inverseOver f').left := MorphismProperty.of_isIso @IsProper _
    RelativeChow.castDegree delta (X := X') (Int.sub_zero k).symm |>.comp
      (ChowGroup.map delta Y' X' (inverseOver f') k)

/-- The identity cap family satisfies proper-pushforward compatibility. -/
theorem identityMapProper :
    BivariantClass.CompatibleWithProperPushforward delta (identityCap delta p) := sorry

/-- The identity cap family satisfies flat-pullback compatibility. -/
theorem identityPullbackFlat :
    BivariantClass.CompatibleWithFlatPullback delta (identityCap delta p) := sorry

/-- The identity cap family satisfies effective-Cartier Gysin compatibility. -/
theorem identityGysinCartier :
    BivariantClass.CompatibleWithCartierGysin delta
      (identityCap delta p) := sorry

/-- The degree-zero identity bivariant class. -/
def one : degree delta p 0 where
  cap := identityCap delta p
  map_proper := identityMapProper delta p
  pullback_flat := identityPullbackFlat delta p
  gysin_cartier := identityGysinCartier delta p

/-- The degree-zero identity class acts by the canonical identity cap map. -/
theorem one_cap {X' Y' : Over S}
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ Over.mk p) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk p)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (𝟙 X) g.left) (k : ℤ) :
    (one delta p).cap i f' g square k = identityCap delta p i f' g square k := sorry

/-- Homogeneous multiplication by zero on the right vanishes. -/
theorem mul_zero {i j : ℤ} (a : degree delta p i) :
    mul delta p a (0 : degree delta p j) = 0 := sorry

/-- Homogeneous multiplication by zero on the left vanishes. -/
theorem zero_mul {i j : ℤ} (b : degree delta p j) :
    mul delta p (0 : degree delta p i) b = 0 := sorry

/-- Homogeneous multiplication distributes over addition in the right variable. -/
theorem mul_add {i j : ℤ} (a : degree delta p i)
    (b c : degree delta p j) :
    mul delta p a (b + c) =
      mul delta p a b + mul delta p a c := sorry

/-- Homogeneous multiplication distributes over addition in the left variable. -/
theorem add_mul {i j : ℤ} (a b : degree delta p i)
    (c : degree delta p j) :
    mul delta p (a + b) c =
      mul delta p a c + mul delta p b c := sorry

/-- Bivariant composition supplies the additive graded multiplication data. -/
instance instGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (degree delta p) where
  mul := fun a b ↦ mul delta p a b
  mul_zero := mul_zero delta p
  zero_mul := zero_mul delta p
  mul_add := mul_add delta p
  add_mul := add_mul delta p

/-- The identity bivariant class supplies the graded unit data. -/
instance instGOne : GradedMonoid.GOne (degree delta p) where
  one := one delta p

/-- The identity bivariant class is a left identity for homogeneous composition. -/
theorem one_mul (a : GradedMonoid (degree delta p)) :
    (1 : GradedMonoid (degree delta p)) * a = a := sorry

/-- The identity bivariant class is a right identity for homogeneous composition. -/
theorem mul_one (a : GradedMonoid (degree delta p)) :
    a * (1 : GradedMonoid (degree delta p)) = a := sorry

/-- Homogeneous bivariant composition is associative. -/
theorem mul_assoc (a b c : GradedMonoid (degree delta p)) :
    a * b * c = a * (b * c) := sorry

/-- Identity-morphism bivariant classes form a graded monoid under composition. -/
instance instGMonoid : GradedMonoid.GMonoid (degree delta p) where
  one_mul := one_mul delta p
  mul_one := mul_one delta p
  mul_assoc := mul_assoc delta p

/-- The natural-number cast in degree zero. -/
def natCast (n : ℕ) : degree delta p 0 := n • one delta p

/-- The degree-zero natural-number cast sends zero to zero. -/
theorem natCast_zero : natCast delta p 0 = 0 := sorry

/-- The degree-zero natural-number cast respects successors. -/
theorem natCast_succ (n : ℕ) :
    natCast delta p (n + 1) =
      natCast delta p n + one delta p := sorry

/-- Identity-morphism bivariant classes form a graded semiring. -/
instance instGSemiring : DirectSum.GSemiring (degree delta p) where
  natCast := natCast delta p
  natCast_zero := natCast_zero delta p
  natCast_succ := natCast_succ delta p

/-- The integer cast in degree zero. -/
def intCast (z : ℤ) : degree delta p 0 := z • one delta p

/-- The degree-zero integer cast extends the natural-number cast. -/
theorem intCast_ofNat (n : ℕ) :
    intCast delta p n = natCast delta p n := sorry

/-- The degree-zero integer cast has the canonical negative-successor value. -/
theorem intCast_negSucc (n : ℕ) :
    intCast delta p (Int.negSucc n) =
      -natCast delta p (n + 1) := sorry

/-- Identity-morphism bivariant classes form a graded ring, without a commutativity claim. -/
instance instGRing : DirectSum.GRing (degree delta p) where
  intCast := intCast delta p
  intCast_ofNat := intCast_ofNat delta p
  intCast_negSucc_ofNat := intCast_negSucc delta p

/-- The Chow cohomology ring `A⁎(X)` as the external direct sum of its concrete bivariant
degrees. -/
abbrev ring : Type (u + 1) := ⨁ n : ℤ, degree delta p n

/-- Chow cohomology is the external direct sum of the identity bivariant-class groups. -/
theorem ring_def :
    ring delta p = (⨁ n : ℤ, degree delta p n) := sorry

/-- Products of homogeneous inclusions are induced by bivariant composition. -/
theorem of_mul_of {i j : ℤ} (a : degree delta p i)
    (b : degree delta p j) :
    DirectSum.of (degree delta p) i a *
        DirectSum.of (degree delta p) j b =
      DirectSum.of (degree delta p) (i + j)
        (mul delta p a b) := sorry

end AlgebraicGeometry.ChowCohomology
