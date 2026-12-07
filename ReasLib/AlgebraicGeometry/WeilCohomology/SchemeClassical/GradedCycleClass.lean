module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Graded cycle-class maps

This module records the restriction of a scheme-valued classical cycle-class map
to a single Chow degree and its prescribed cohomological bidegree.
-/

@[expose] public section

noncomputable section

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V},
  (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

/-- The cycle-class homomorphism restricted to codimension `i` cycles and its
prescribed cohomological degree 2i in Tate coordinates. The source-valued
external version is twistedCycleClass. -/
def gradedCycleClass (X : V) (i : ℤ) :
    CHgrade X i →+ Hgrade X (2 * i) :=
  AddMonoidHom.codRestrict
    ((T.cycleClass X).comp (CHgrade X i).subtype.toAddMonoidHom)
    (Hgrade X (2 * i)) (T.cycleClass_mem X i)

/-- The graded cycle-class homomorphism agrees with the total cycle-class map
after coercion to total cohomology. -/
theorem gradedCycleClass_apply (X : V) (i : ℤ) (alpha : CHgrade X i) :
    T.gradedCycleClass X i alpha = T.cycleClass X alpha := rfl

/-- The public twisted cycle class is the inverse-coordinate adapter of the
graded class. This states its current meaning explicitly; it does not assert
compatibility with a coordinate-free cycle-class construction. -/
theorem twistedCycleClass_eq_coordinateAdapter (X : V) (i : ℤ) :
    T.twistedCycleClass X i =
      (Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i).symm.toLinearMap.toAddMonoidHom.comp
        (T.gradedCycleClass X i) := rfl

/-- In the chosen coordinates, the public twisted cycle class recovers the
graded class. -/
theorem trivialization_twistedCycleClass (X : V) (i : ℤ) (alpha : CHgrade X i) :
    Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i
        (T.twistedCycleClass X i alpha) = T.gradedCycleClass X i alpha :=
  (Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i).apply_symm_apply _


/-- Comparison with the retained coordinate cycle-class adapter. It neither
supplies external data nor asserts their geometric compatibility. -/
def ExternalCycleClassCoordinates (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X i, gamma X i = T.twistedCycleClass X i

/-- External first Chern classes on the actual geometric Picard groups. -/
abbrev ExternalFirstChernClass :=
  ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.twistedGrade X 2 1

/-- Cup product on external twists uses canonical multiplication of Tate powers. -/
def externalCup (X : V) (r s : ℤ) :
    T.twistedCohomology X r ⊗[F] T.twistedCohomology X s →ₗ[F]
      T.twistedCohomology X (r + s) :=
  Tate.tensorMap T.tateLine_rank (TensorProduct.lift (LinearMap.mul F (H X))) r s

/-- External cycle classes commute with geometric refined pullback. The Chow
operation is anchored by `T.chow_compatible.pullback`. -/
def ExternalCycleClassNatural (gamma : T.ExternalCycleClass) : Prop :=
  ∀ {X Y : V} (f : X ⟶ Y) (i : ℤ) (a : CHgrade Y i),
    T.twistedPullback f i
        (twistedInclusion (Hgrade Y) (2 * i) i (gamma Y i a)) =
      twistedInclusion (Hgrade X) (2 * i) i
        (gamma X i ⟨cyclePullback f a, (cyclePullback f).map_mem a.property⟩)

/-- Coordinates of an included homogeneous cycle class give its total class. -/
theorem trivialization_inclusion_twistedCycleClass (X : V) (i : ℤ) (a : CHgrade X i) :
    Tate.trivialization T.tateLine_rank (H X) i
      (twistedInclusion (Hgrade X) (2 * i) i (T.twistedCycleClass X i a)) =
        T.cycleClass X a := by
  calc
    _ = (Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i
        (T.twistedCycleClass X i a) : H X) :=
      DFunLike.congr_fun (Tate.trivialization_map T.tateLine_rank
        (Hgrade X (2 * i)).subtype i) (T.twistedCycleClass X i a)
    _ = _ := congrArg Subtype.val (T.trivialization_twistedCycleClass X i a)

/-- Pullback comparison for supplied external classes follows from their
coordinate compatibility and the geometric cycle-class pullback law. -/
theorem externalCycleClass_commutes (gamma : T.ExternalCycleClass)
    (hgamma : T.ExternalCycleClassCoordinates gamma)
    {X Y : V} (f : X ⟶ Y) (i : ℤ) (a : CHgrade Y i) :
    T.twistedPullback f i
        (twistedInclusion (Hgrade Y) (2 * i) i (gamma Y i a)) =
      twistedInclusion (Hgrade X) (2 * i) i
        (gamma X i ⟨cyclePullback f a, (cyclePullback f).map_mem a.property⟩) := by
  apply (Tate.trivialization T.tateLine_rank (H X) i).injective
  calc
    _ = T.pullback f (Tate.trivialization T.tateLine_rank (H Y) i
        (twistedInclusion (Hgrade Y) (2 * i) i (gamma Y i a))) :=
      DFunLike.congr_fun (Tate.trivialization_map T.tateLine_rank
        (T.pullback f).toAlgHom.toLinearMap i)
          (twistedInclusion (Hgrade Y) (2 * i) i (gamma Y i a))
    _ = T.pullback f (T.cycleClass Y a) := by
      rw [hgamma Y i, T.trivialization_inclusion_twistedCycleClass]
    _ = T.cycleClass X (cyclePullback f a) := (T.cycleClass_pullback f a).symm
    _ = _ := by rw [hgamma X i, T.trivialization_inclusion_twistedCycleClass]

/-- External cycle classes preserve the intersection product, independently of
any choice of Tate coordinates. -/
def ExternalCycleClassMultiplicative (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X (i j : ℤ) (a : CHgrade X i) (b : CHgrade X j)
    (c : CHgrade X (i + j)), (c : CH X) = (a : CH X) * b →
      twistedInclusion (Hgrade X) (2 * (i + j)) (i + j) (gamma X (i + j) c) =
        T.externalCup X i j
          (twistedInclusion (Hgrade X) (2 * i) i (gamma X i a) ⊗ₜ[F]
            twistedInclusion (Hgrade X) (2 * j) j (gamma X j b))

/-- The fundamental class goes to the unit with its canonical empty Tate power. -/
def ExternalCycleClassUnital (gamma : T.ExternalCycleClass) : Prop :=
  ∀ X, twistedInclusion (Hgrade X) (2 * 0) 0 (gamma X 0 (1 : CHgrade X 0)) =
    (1 : H X) ⊗ₜ[F] (Tate.unit (F := F) (L := TateLine) 1)

/-- First Chern classes commute with pullback of actual line bundles. -/
def ExternalFirstChernClassNatural (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ {X Y : V} (f : X ⟶ Y) (L : (T.scheme.obj Y).left.PicardGroup),
    T.twistedPullback f 1 (twistedInclusion (Hgrade Y) 2 1 (c1 Y L)) =
      twistedInclusion (Hgrade X) 2 1
        (c1 X (Scheme.Hom.picardPullback (T.scheme.map f).left L))

/-- Cartier normalization identifies the divisor cycle with the first Chern
class of its actual associated invertible sheaf. -/
def ExternalCycleClassCartier (gamma : T.ExternalCycleClass)
    (c1 : T.ExternalFirstChernClass) : Prop :=
  ∀ {Y X : V} (i : Y ⟶ X)
    (hi : IsEffectiveCartierDivisor (T.scheme.map i).left) (a : CHgrade X 1),
    (a : CH X) = cyclePushforward i (1 : CHgrade Y 0) →
      gamma X 1 a = c1 X (effectiveCartierDivisorPicardClass (T.scheme.map i).left hi)

/-- Trace normalization on genuine closed-point cycles, including inseparable
points: the trace is their residue-field degree over the base field. -/
def ExternalTraceDegree (gamma : T.ExternalCycleClass)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) : Prop :=
  ∀ (p : closedPoints (T.scheme.obj X).left)
    [FiniteDimensional k ((T.scheme.obj X).left.residueField p)],
    ell (gamma X d (T.closedPointClass hX p)) =
      (Module.finrank k ((T.scheme.obj X).left.residueField p) : F)

/-- Integrating the right factor of the genuine diagonal gives the unit.
The Tate power is moved to the integrated factor using tensor associativity. -/
def ExternalTraceNormalized (gamma : T.ExternalCycleClass)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) : Prop :=
  contractTwistedRight (extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ell)
    (TensorProduct.map LinearMap.id
      (TensorProduct.comm F (Tate.Power F TateLine (d : ℤ)) (H X)).toLinearMap
      ((TensorProduct.assoc F (H X) (Tate.Power F TateLine (d : ℤ)) (H X))
        (T.externalCorrespondenceTensor gamma d (T.geometricDiagonalCycle hX)))) = 1

/-- External pushforward is adjoint to pullback for the supplied top traces.
The map being tested is the independently constructed diagonal contraction. -/
def ExternalPushforwardAdjunction (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ellX : T.ExternalTopTrace hX) (ellY : T.ExternalTopTrace hY)
    (f : X ⟶ Y) : Prop :=
  ∀ (a : T.twistedCohomology X d) (b : H Y),
    extendTopTrace (Hgrade Y) (T.Hgrade_isInternal Y) e ellY
        (TensorProduct.map ((LinearMap.mul F (H Y)) b) LinearMap.id
          (T.externalPushforward gamma hX hY ellX f a)) =
      extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ellX
        (TensorProduct.map ((LinearMap.mul F (H X)) (T.pullback f b)) LinearMap.id a)

/-- Comparison with the retained coordinate trace, restricted to top degree. -/
def ExternalTopTraceCoordinates {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX) : Prop :=
  ell = (T.twistedIntegral hX).comp
    (twistedInclusion (Hgrade X) (2 * (d : ℤ)) d)

/-- The geometric diagonal contraction agrees with the coordinate pushforward
when its external trace adjunction and cohomological grading hold. These are
structural specifications of the actual contraction, not the desired equality. -/
theorem externalPushforward_eq_coordinateAdapter (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ellX : T.ExternalTopTrace hX) (ellY : T.ExternalTopTrace hY) (f : X ⟶ Y)
    (hellX : T.ExternalTopTraceCoordinates hX ellX)
    (hellY : T.ExternalTopTraceCoordinates hY ellY)
    (hadj : T.ExternalPushforwardAdjunction gamma hX hY ellX ellY f)
    (hgrade : ∀ (i : ℤ) (a : Hgrade X i),
      Tate.trivialization T.tateLine_rank (H Y) e
        (T.externalPushforward gamma hX hY ellX f
          ((Tate.trivialization T.tateLine_rank (H X) d).symm a)) ∈
            Hgrade Y (i + 2 * ((e : ℤ) - d))) :
    T.externalPushforward gamma hX hY ellX f = T.twistedPushforward hX hY f := by
  let g : H X →ₗ[F] H Y :=
    (Tate.trivialization T.tateLine_rank (H Y) e).toLinearMap.comp
      ((T.externalPushforward gamma hX hY ellX f).comp
        (Tate.trivialization T.tateLine_rank (H X) d).symm.toLinearMap)
  have hadj' (a : H X) (b : H Y) :
      T.integral hY (b * g a) = T.integral hX (T.pullback f b * a) := by
    have h := hadj ((Tate.trivialization T.tateLine_rank (H X) d).symm a) b
    rw [extendTopTrace_eq_coordinate T.tateLine_rank (Hgrade Y) (T.Hgrade_isInternal Y) e
      (T.integral hY) (T.integral_vanishes hY) ellY hellY,
      extendTopTrace_eq_coordinate T.tateLine_rank (Hgrade X) (T.Hgrade_isInternal X) d
        (T.integral hX) (T.integral_vanishes hX) ellX hellX] at h
    have hm (Z : V) (r : ℤ) (c : H Z) (z : T.twistedCohomology Z r) :
        Tate.trivialization T.tateLine_rank (H Z) r
          (TensorProduct.map ((LinearMap.mul F (H Z)) c) LinearMap.id z) =
            c * Tate.trivialization T.tateLine_rank (H Z) r z :=
      DFunLike.congr_fun
        (Tate.trivialization_map T.tateLine_rank ((LinearMap.mul F (H Z)) c) r) z
    change T.integral hY (Tate.trivialization T.tateLine_rank (H Y) e _) =
      T.integral hX (Tate.trivialization T.tateLine_rank (H X) d _) at h
    rw [hm, hm, LinearEquiv.apply_symm_apply] at h
    exact h
  have hg : g = T.pushforward hX hY f := by
    apply DirectSum.decompose_lhom_ext (Hgrade X)
    intro i
    ext a
    let q : ℤ := 2 * (e : ℤ) - (i + 2 * ((e : ℤ) - d))
    have hd : 2 * (e : ℤ) - q = i + 2 * ((e : ℤ) - d) := by dsimp [q]; ring
    let u : Hgrade Y (2 * (e : ℤ) - q) := ⟨g a, hd.symm ▸ hgrade i a⟩
    let v : Hgrade Y (2 * (e : ℤ) - q) :=
      ⟨T.pushforward hX hY f a, hd.symm ▸ T.pushforward_mem hX hY f i a⟩
    change (u : H Y) = (v : H Y)
    apply congrArg Subtype.val
    apply (T.poincarePairing_bijective hY q).injective
    ext b
    rw [T.poincarePairing_apply, T.poincarePairing_apply]
    exact (hadj' a b).trans (T.pushforward_spec hX hY f a b)
  apply LinearMap.ext
  intro a
  apply (Tate.trivialization T.tateLine_rank (H Y) e).injective
  have h := DFunLike.congr_fun hg (Tate.trivialization T.tateLine_rank (H X) d a)
  simpa only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, twistedPushforward, Tate.map,
    LinearEquiv.apply_symm_apply] using h

/-- Cycle compatibility in top degree, where cycle twists are the dimension
twists used by `externalPushforward`. This tests actual Chow pushforward. -/
def ExternalPushforwardCycleCompatible (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ell : T.ExternalTopTrace hX) (f : X ⟶ Y) : Prop :=
  ∀ (a : CHgrade X d) (b : CHgrade Y e),
    (b : CH Y) = cyclePushforward f a →
      twistedInclusion (Hgrade Y) (2 * (e : ℤ)) e (gamma Y e b) =
        T.externalPushforward gamma hX hY ell f
          (twistedInclusion (Hgrade X) (2 * (d : ℤ)) d (gamma X d a))

/-- Compatibility with genuine Chow pushforward follows from cycle/trace
coordinates and the graded external adjunction. -/
theorem externalPushforward_commutes (gamma : T.ExternalCycleClass)
    (hgamma : T.ExternalCycleClassCoordinates gamma)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ellX : T.ExternalTopTrace hX) (ellY : T.ExternalTopTrace hY) (f : X ⟶ Y)
    (hellX : T.ExternalTopTraceCoordinates hX ellX)
    (hellY : T.ExternalTopTraceCoordinates hY ellY)
    (hadj : T.ExternalPushforwardAdjunction gamma hX hY ellX ellY f)
    (hgrade : ∀ (i : ℤ) (a : Hgrade X i),
      Tate.trivialization T.tateLine_rank (H Y) e
        (T.externalPushforward gamma hX hY ellX f
          ((Tate.trivialization T.tateLine_rank (H X) d).symm a)) ∈
            Hgrade Y (i + 2 * ((e : ℤ) - d)))
    (a : CHgrade X d) (b : CHgrade Y e)
    (hab : (b : CH Y) = cyclePushforward f a) :
    twistedInclusion (Hgrade Y) (2 * (e : ℤ)) e (gamma Y e b) =
      T.externalPushforward gamma hX hY ellX f
        (twistedInclusion (Hgrade X) (2 * (d : ℤ)) d (gamma X d a)) := by
  rw [T.externalPushforward_eq_coordinateAdapter gamma hX hY ellX ellY f
    hellX hellY hadj hgrade, hgamma Y e, hgamma X d]
  apply (Tate.trivialization T.tateLine_rank (H Y) e).injective
  change Tate.trivialization T.tateLine_rank (H Y) e _ =
    Tate.trivialization T.tateLine_rank (H Y) e
      ((Tate.trivialization T.tateLine_rank (H Y) e).symm _)
  rw [LinearEquiv.apply_symm_apply, T.trivialization_inclusion_twistedCycleClass]
  change T.cycleClass Y b = T.pushforward hX hY f
    (Tate.trivialization T.tateLine_rank (H X) d
      (twistedInclusion (Hgrade X) (2 * (d : ℤ)) d (T.twistedCycleClass X d a)))
  rw [T.trivialization_inclusion_twistedCycleClass, hab]
  exact T.cycleClass_pushforward hX hY f a

/-- The map compared here is the contraction of the actual geometric diagonal. -/
theorem externalPushforward_eq_geometric (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ellX : T.ExternalTopTrace hX) (ellY : T.ExternalTopTrace hY) (f : X ⟶ Y)
    (hellX : T.ExternalTopTraceCoordinates hX ellX)
    (hellY : T.ExternalTopTraceCoordinates hY ellY)
    (hadj : T.ExternalPushforwardAdjunction gamma hX hY ellX ellY f)
    (hgrade : ∀ (i : ℤ) (a : Hgrade X i),
      Tate.trivialization T.tateLine_rank (H Y) e
        (T.externalPushforward gamma hX hY ellX f
          ((Tate.trivialization T.tateLine_rank (H X) d).symm a)) ∈
            Hgrade Y (i + 2 * ((e : ℤ) - d))) :
    T.externalPushforward gamma hX hY ellX f = T.twistedPushforward hX hY f :=
  T.externalPushforward_eq_coordinateAdapter gamma hX hY ellX ellY f hellX hellY hadj hgrade

/-- Zero extension of the supplied external top trace agrees with the total
integral adapter. The conclusion follows from top compatibility and vanishing
of the coordinate trace on every other degree. -/
theorem externalIntegral_eq_coordinateAdapter {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) :
    extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ell = T.twistedIntegral hX :=
  extendTopTrace_eq_coordinate T.tateLine_rank (Hgrade X) (T.Hgrade_isInternal X) d
    (T.integral hX) (T.integral_vanishes hX) ell hell

/-- Restrict the actual external cup--trace pairing to complementary
cohomological degrees. The flip only curries the degree-`i` argument last;
the cup product still has that argument first, so no Koszul swap is used. -/
theorem externalPoincarePairing_eq_coordinateAdapter {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) (i n : ℤ) :
    (T.externalPoincarePairing hX ell n).flip.compl₁₂
      (twistedInclusion (Hgrade X) (2 * (d : ℤ) - i) ((d : ℤ) - n))
      (twistedInclusion (Hgrade X) i n) = T.twistedPoincarePairing hX i n := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ell _ = _
  simp only [LinearMap.comp_apply]
  have hcup := externalCupTrace_apply T.tateLine_rank (Hgrade X) (T.Hgrade_isInternal X) d
    (T.integral hX) (T.integral_vanishes hX) ell hell n
      (twistedInclusion (Hgrade X) i n b)
      (twistedInclusion (Hgrade X) (2 * (d : ℤ) - i) ((d : ℤ) - n) a)
  refine hcup.trans ?_
  have hincl (p r : ℤ) (x : T.twistedGrade X p r) :
      Tate.trivialization T.tateLine_rank (H X) r (twistedInclusion (Hgrade X) p r x) =
        (Tate.trivialization T.tateLine_rank (Hgrade X p) r x : H X) :=
    DFunLike.congr_fun (Tate.trivialization_map T.tateLine_rank (Hgrade X p).subtype r) x
  simp only [hincl, twistedPoincarePairing, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_toLinearMap, T.poincarePairing_apply]

/-- Compatibility spelling for the actual external pairing comparison. -/
theorem externalPoincarePairing_commutes {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX)
    (hell : T.ExternalTopTraceCoordinates hX ell) (i n : ℤ) :
    (T.externalPoincarePairing hX ell n).flip.compl₁₂
      (twistedInclusion (Hgrade X) (2 * (d : ℤ) - i) ((d : ℤ) - n))
      (twistedInclusion (Hgrade X) i n) = T.twistedPoincarePairing hX i n :=
  T.externalPoincarePairing_eq_coordinateAdapter hX ell hell i n

/-- Coordinate comparison recovers the old graded cycle class. -/
theorem externalCycleClassCoordinates_apply (gamma : T.ExternalCycleClass)
    (h : T.ExternalCycleClassCoordinates gamma) (X : V) (i : ℤ)
    (a : CHgrade X i) :
    Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i (gamma X i a) =
      T.gradedCycleClass X i a := by
  rw [h X i]
  exact T.trivialization_twistedCycleClass X i a

end WeilCohomology.SchemeClassicalTheory
