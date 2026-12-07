module

public import Mathlib.Algebra.DirectSum.Module
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup.Point
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.WeilCohomology.Trace
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical

@[expose] public section

noncomputable section

universe u v w x y z

namespace WeilCohomology

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

/-- Comparisons with geometric Chow theory. The operational comparison covers all
codimensions, including schemes with components of different dimensions. The top
comparison supplies actual inverse data for zero cycles on equidimensional schemes;
its compatibility with cap product is a separate proposition below. -/
structure SchemeChowComparison
    (k : Type u) [Field k] {V : Type w} [Category.{z} V]
    (scheme : V ⥤ SchemeOverField k) (CH : V → Type y)
    [∀ X, CommRing (CH X)] (CHgrade : ∀ X, ℤ → Submodule ℤ (CH X))
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    [∀ X, LocallyOfFiniteType (scheme.obj X).hom] where
  /-- Integral operational Chow cohomology, with its actual cap operations. -/
  operational : ∀ X i, CHgrade X i ≃+
    ChowCohomology.degree (fun _ ↦ 0) (scheme.obj X).hom i
  /-- Integral zero cycles modulo rational equivalence. -/
  top : ∀ {X d}, IsNonemptyEquidimensional X d →
    CHgrade X d ≃+ RelativeChow (fun _ ↦ 0) (scheme.obj X) 0

namespace SchemeChowComparison

/-- Evaluation of an operational class on the geometric fundamental cycle. -/
def capFundamental {k : Type u} [Field k]
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (d : ℕ) (i : ℤ)
    (a : ChowCohomology.degree (fun _ ↦ 0) X.hom i) :
    RelativeChow (fun _ ↦ 0) X ((d : ℤ) - i) :=
  a.cap (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom)) (𝟙 (Over.mk X.hom))
    CategoryTheory.IsPullback.of_id_snd d
    (RelativeChow.fundamentalClass (fun _ ↦ 0) X d)

/-- The genuine Chow class of a closed point, without a separability assumption. -/
def pointCycleClass {k : Type u} [Field k]
    (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : closedPoints X.left) : RelativeChow (fun _ ↦ 0) X 0 :=
  @chowClass X.left
    (@LocallyOfFiniteType.isLocallyNoetherian _ _ X.hom inferInstance
      (@instIsLocallyNoetherianSpecOfIsNoetherianRingCarrier
        (CommRingCat.of k) PrincipalIdealRing.isNoetherianRing))
    (X.hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance 0
    (CycleGroup.point (X.hom.relativeDimensionFunction (fun _ ↦ 0)) 0 p
    (SchemeOverField.closedPoint_relativeDimensionFunction_eq_zero X p))

/-- Geometric compatibility of a Chow comparison. These laws concern the actual
intersection product, refined pullback and proper pushforward. They do not assume
any cohomological generation or separation conclusion. -/
structure RespectsOperations
    {k : Type u} [Field k] {V : Type w} [Category.{z} V]
    {scheme : V ⥤ SchemeOverField k} {CH : V → Type y}
    [∀ X, CommRing (CH X)] {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
    [∀ X, GradedAlgebra (CHgrade X)]
    {IsNonemptyEquidimensional : V → ℕ → Prop}
    [∀ X, LocallyOfFiniteType (scheme.obj X).hom]
    (C : SchemeChowComparison k scheme CH CHgrade IsNonemptyEquidimensional)
    (cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y) : Prop where
  /-- The fundamental class corresponds to the operational unit. -/
  unit : ∀ X, C.operational X 0 1 = ChowCohomology.one (fun _ ↦ 0) (scheme.obj X).hom
  /-- Multiplication is the geometric intersection product. -/
  mul : ∀ X i j (a : CHgrade X i) (b : CHgrade X j),
    ((C.operational X (i + j)).symm
      (ChowCohomology.mul (fun _ ↦ 0) (scheme.obj X).hom
        (C.operational X i a) (C.operational X j b)) : CH X) = (a : CH X) * b
  /-- Refined pullback is restriction of operational Chow classes. -/
  pullback : ∀ {X Y : V} (f : X ⟶ Y) i (a : CHgrade Y i),
    ((C.operational X i).symm
      (BivariantClass.restrict (fun _ ↦ 0) (scheme.map f) (𝟙 _)
        (scheme.map f) CategoryTheory.IsPullback.of_id_snd i
        (C.operational Y i a)) : CH X) = cyclePullback f a
  /-- Proper pushforward is geometric pushforward after capping with fundamental
  cycles. The explicit homogeneous representative avoids choosing a grading proof. -/
  pushforward : ∀ {X Y d e}
      (hX : IsNonemptyEquidimensional X d) (hY : IsNonemptyEquidimensional Y e)
      (f : X ⟶ Y) [IsProper (scheme.map f).left] i (a : CHgrade X i)
      (b : CHgrade Y (i + ((e : ℤ) - d))),
    (b : CH Y) = cyclePushforward f a →
      HEq (capFundamental (scheme.obj Y) e _ (C.operational Y _ b))
        (ChowGroup.map (fun _ ↦ 0) (scheme.obj X) (scheme.obj Y) (scheme.map f)
          ((d : ℤ) - i) (capFundamental (scheme.obj X) d i (C.operational X i a)))
  /-- The zero-cycle comparison is evaluation of the same operational comparison. -/
  top_cap : ∀ {X d} (hX : IsNonemptyEquidimensional X d) (a : CHgrade X d),
    C.top hX a = RelativeChow.castDegree (fun _ ↦ 0) (sub_self (d : ℤ))
      (capFundamental (scheme.obj X) d d (C.operational X d a))

end SchemeChowComparison

namespace SchemeClassicalTheory

/-- A fixed external Tate twist of a singly graded total space. -/
abbrev twistSlice := @Tate.Twist

/-- The exterior product on fixed external twists. -/
abbrev twistSliceTensorMap := @Tate.tensorMap

end SchemeClassicalTheory

/-- A functional vanishing off degree `q` factors through the canonical projection.
This uses the specified internal direct sum, without choosing representatives. -/
theorem integral_gradeProjection
    {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (G : ℤ → Submodule F M) (hG : DirectSum.IsInternal G)
    (q : ℤ) (ell : M →ₗ[F] F)
    (hv : ∀ p, p ≠ q → ∀ a : G p, ell a = 0) (a : M) :
    ell (gradeProjection G hG q a) = ell a := by
  obtain ⟨s, rfl⟩ := hG.surjective a
  induction s using DirectSum.induction_on with
  | zero => simp
  | of p a =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hp : p = q
    · subst p
      change ell ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).symm a q : M) = ell a
      rw [hG.ofBijective_coeLinearMap_same a]
    · change ell ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).symm a q : M) = ell a
      rw [hG.ofBijective_coeLinearMap_of_ne hp a, ZeroMemClass.coe_zero, map_zero, hv p hp a]
  | add a b ha hb => simpa only [map_add, AddMemClass.coe_add] using congrArg₂ (· + ·) ha hb

/-- Zero extension of a compatible top trace agrees with the total trace in
Tate coordinates. Only vanishing away from top degree is needed. -/
theorem extendTopTrace_eq_coordinate
    {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M]
    (hL : Module.finrank F L = 1)
    (G : ℤ → Submodule F M) (hG : DirectSum.IsInternal G) (d : ℕ)
    (integral : M →ₗ[F] F)
    (hv : ∀ p, p ≠ 2 * (d : ℤ) → ∀ a : G p, integral a = 0)
    (ell : Tate.Twist F L (G (2 * (d : ℤ))) d →ₗ[F] F)
    (hell : ell = (integral.comp (Tate.trivialization hL M d).toLinearMap).comp
      (twistedInclusion G (2 * (d : ℤ)) d)) :
    extendTopTrace G hG d ell =
      integral.comp (Tate.trivialization hL M d).toLinearMap := by
  subst ell
  apply TensorProduct.ext'
  intro a t
  change integral (Tate.trivialization hL M d
    ((gradeProjection G hG (2 * (d : ℤ)) a : M) ⊗ₜ[F] t)) =
      integral (Tate.trivialization hL M d (a ⊗ₜ[F] t))
  rw [Tate.trivialization_tmul, Tate.trivialization_tmul, map_smul, map_smul,
    integral_gradeProjection G hG (2 * (d : ℤ)) integral hv]

/-- Coordinates commute with reindexing an external Tate power. -/
theorem trivialization_powerCongr
    {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup M] [Module F M] (hL : Module.finrank F L = 1)
    {r s : ℤ} (h : r = s) (a : Tate.Twist F L M r) :
    Tate.trivialization hL M s
      (TensorProduct.map LinearMap.id (Tate.powerCongr h).toLinearMap a) =
        Tate.trivialization hL M r a := by
  subst s
  simp [Tate.powerCongr]

/-- The ordered external cup followed by a compatible top trace has exactly
its ordered coordinate formula. No interchange of the two factors occurs. -/
theorem externalCupTrace_apply
    {F L M : Type*} [Field F] [AddCommGroup L] [Module F L]
    [Ring M] [Algebra F M] (hL : Module.finrank F L = 1)
    (G : ℤ → Submodule F M) (hG : DirectSum.IsInternal G) (d : ℕ)
    (integral : M →ₗ[F] F)
    (hv : ∀ p, p ≠ 2 * (d : ℤ) → ∀ a : G p, integral a = 0)
    (ell : Tate.Twist F L (G (2 * (d : ℤ))) d →ₗ[F] F)
    (hell : ell = (integral.comp (Tate.trivialization hL M d).toLinearMap).comp
      (twistedInclusion G (2 * (d : ℤ)) d))
    (n : ℤ) (a : Tate.Twist F L M n) (b : Tate.Twist F L M ((d : ℤ) - n)) :
    extendTopTrace G hG d ell
      (TensorProduct.map LinearMap.id
        (Tate.powerCongr (show n + ((d : ℤ) - n) = (d : ℤ) by omega)).toLinearMap
        (Tate.tensorMap hL (TensorProduct.lift (LinearMap.mul F M)) n ((d : ℤ) - n)
          (a ⊗ₜ[F] b))) =
      integral (Tate.trivialization hL M n a *
        Tate.trivialization hL M ((d : ℤ) - n) b) := by
  rw [extendTopTrace_eq_coordinate hL G hG d integral hv ell hell]
  change integral (Tate.trivialization hL M d _) = _
  rw [trivialization_powerCongr, Tate.tensorMap_eq_trivialization]
  change integral (Tate.trivialization hL M (n + ((d : ℤ) - n))
    ((Tate.trivialization hL M (n + ((d : ℤ) - n))).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The complementary-degree map forced by a perfect Poincaré pairing. -/
noncomputable def poincarePushforwardHomogeneousCore
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    {X Y : V} {d e : ℕ}
    (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i q : ℤ) :
    Hgrade X i →ₗ[F] Hgrade Y (2 * (e : ℤ) - q) := by
  classical
  let functional : Hgrade X i →ₗ[F] (Hgrade Y q →ₗ[F] F) :=
    (((LinearMap.mul F (H X)).flip).compl₁₂
      (Hgrade X i).subtype
      ((pullback f).toLinearMap.comp (Hgrade Y q).subtype)).compr₂
        (integral hX)
  let pairingEquiv : Hgrade Y (2 * (e : ℤ) - q) ≃ₗ[F]
      (Hgrade Y q →ₗ[F] F) :=
    LinearEquiv.ofBijective (poincarePairing hY q)
      (poincarePairing_bijective hY q)
  exact pairingEquiv.symm.comp functional

/-- The complementary-degree pairing of the canonical homogeneous
pushforward is the defining pullback-integral functional. -/
theorem poincarePushforwardHomogeneousCore_spec
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    {X Y : V} {d e : ℕ} (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i q : ℤ)
    (a : Hgrade X i) (b : Hgrade Y q) :
    poincarePairing hY q
        (poincarePushforwardHomogeneousCore Hgrade IsNonemptyEquidimensional
          pullback integral poincarePairing poincarePairing_bijective
          hX hY f i q a) b =
      integral hX (pullback f b * a) := by
  classical
  let functional : Hgrade X i →ₗ[F] (Hgrade Y q →ₗ[F] F) :=
    (((LinearMap.mul F (H X)).flip).compl₁₂
      (Hgrade X i).subtype
      ((pullback f).toLinearMap.comp (Hgrade Y q).subtype)).compr₂
        (integral hX)
  let pairingEquiv : Hgrade Y (2 * (e : ℤ) - q) ≃ₗ[F]
      (Hgrade Y q →ₗ[F] F) :=
    LinearEquiv.ofBijective (poincarePairing hY q)
      (poincarePairing_bijective hY q)
  have h := pairingEquiv.apply_symm_apply (functional a)
  simpa [poincarePushforwardHomogeneousCore, functional, pairingEquiv] using
    congrArg (fun g => g b) h

/-- The homogeneous pushforward forced by a perfect Poincaré pairing.  The
construction uses the inverse of the displayed pairing in the complementary
degree; it is therefore canonical and carries no independently supplied
pushforward map. -/
noncomputable def poincarePushforwardHomogeneous
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    {X Y : V} {d e : ℕ}
    (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ) :
    Hgrade X i →ₗ[F] Hgrade Y (i + 2 * ((e : ℤ) - d)) := by
  classical
  let q : ℤ := 2 * (e : ℤ) - (i + 2 * ((e : ℤ) - d))
  have hdegree : 2 * (e : ℤ) - q = i + 2 * ((e : ℤ) - d) := by
    dsimp [q]
    ring
  exact hdegree ▸ poincarePushforwardHomogeneousCore Hgrade
    IsNonemptyEquidimensional pullback integral poincarePairing
    poincarePairing_bijective hX hY f i q

/-- The total pushforward obtained by assembling the canonical homogeneous
pieces through the internal direct-sum decomposition. -/
noncomputable def poincarePushforward
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X))
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    {X Y : V} {d e : ℕ}
    (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) : H X →ₗ[F] H Y := by
  classical
  let shift : ℤ := 2 * ((e : ℤ) - d)
  let pieces : ∀ i : ℤ, Hgrade X i →ₗ[F] H Y := fun i ↦
    let q : ℤ := 2 * (e : ℤ) - (i + shift)
    (Hgrade Y (2 * (e : ℤ) - q)).subtype.comp
      (poincarePushforwardHomogeneousCore Hgrade IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f i q)
  exact (DirectSum.toModule F ℤ (H Y) pieces).comp
    (DirectSum.decomposeLinearEquiv (Hgrade X)).toLinearMap

/-- On a homogeneous source class, the total canonical map is the
corresponding homogeneous inverse-pairing map. -/
theorem poincarePushforward_apply_homogeneous
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X))
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    {X Y : V} {d e : ℕ} (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
    (a : Hgrade X i) :
    poincarePushforward Hgrade Hgrade_isInternal IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f
        (a : H X) =
      (poincarePushforwardHomogeneousCore Hgrade IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f i
        (2 * (e : ℤ) - (i + 2 * ((e : ℤ) - d))) a : H Y) := by
  classical
  simp [poincarePushforward, DirectSum.decomposeLinearEquiv_apply_coe]

/-- A map satisfying the prescribed degree condition and Poincaré adjunction
is the canonical pushforward. -/
theorem poincarePushforward_eq_of_adjoint
    {F : Type v} [Field F] [CharZero F]
    {V : Type w} [Category.{z} V] {H : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    [∀ X, GradedAlgebra (Hgrade X)]
    (Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X))
    (IsNonemptyEquidimensional : V → ℕ → Prop)
    (pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X)
    (integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F)
    (poincarePairing : ∀ {X d}, IsNonemptyEquidimensional X d → (i : ℤ) →
      Hgrade X (2 * (d : ℤ) - i) →ₗ[F] (Hgrade X i →ₗ[F] F))
    (poincarePairing_apply : ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (i : ℤ) (u : Hgrade X (2 * (d : ℤ) - i)) (v : Hgrade X i),
      poincarePairing hX i u v = integral hX ((v : H X) * u))
    (poincarePairing_bijective : ∀ {X d}
      (hX : IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (poincarePairing hX i))
    (g : ∀ {X Y : V} {d e : ℕ}, IsNonemptyEquidimensional X d →
      IsNonemptyEquidimensional Y e → (X ⟶ Y) → H X →ₗ[F] H Y)
    (g_mem : ∀ {X Y : V} {d e : ℕ}
      (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
      (a : Hgrade X i),
      g hX hY f (a : H X) ∈ Hgrade Y (i + 2 * ((e : ℤ) - d)))
    (g_adj : ∀ {X Y : V} {d e : ℕ}
      (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (a : H X) (b : H Y),
      integral hX (pullback f b * a) =
        integral hY (b * g hX hY f a))
    {X Y : V} {d e : ℕ} (hX : IsNonemptyEquidimensional X d)
    (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) :
    poincarePushforward Hgrade Hgrade_isInternal IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f =
      g hX hY f := by
  classical
  apply DirectSum.decompose_lhom_ext (Hgrade X)
  intro i
  apply LinearMap.ext
  intro a
  let j : ℤ := i + 2 * ((e : ℤ) - d)
  let q : ℤ := 2 * (e : ℤ) - (i + 2 * ((e : ℤ) - d))
  have hdegree : 2 * (e : ℤ) - q = j := by
    dsimp [q]
    ring
  let E : Hgrade Y (2 * (e : ℤ) - q) ≃ₗ[F] (Hgrade Y q →ₗ[F] F) :=
    LinearEquiv.ofBijective (poincarePairing hY q) (poincarePairing_bijective hY q)
  let gHom : Hgrade X i →ₗ[F] Hgrade Y (2 * (e : ℤ) - q) :=
    ((g hX hY f).comp (Hgrade X i).subtype).codRestrict
      (Hgrade Y (2 * (e : ℤ) - q)) (fun z ↦ by
        have hz := g_mem hX hY f i z
        exact hdegree.symm ▸ (by simpa [j] using hz))
  have hhom :
      poincarePushforwardHomogeneousCore Hgrade IsNonemptyEquidimensional
          pullback integral poincarePairing poincarePairing_bijective hX hY f i q =
        gHom := by
    apply LinearMap.ext
    intro z
    apply E.injective
    apply LinearMap.ext
    intro b
    have hcan := poincarePushforwardHomogeneousCore_spec Hgrade
      IsNonemptyEquidimensional pullback integral poincarePairing
      poincarePairing_bijective hX hY f i q z b
    have hright := g_adj hX hY f (z : H X) (b : H Y)
    change poincarePairing hY q _ b = poincarePairing hY q (gHom z) b
    rw [poincarePairing_apply hY q (gHom z) b]
    simpa [gHom] using hcan.trans hright
  change poincarePushforward Hgrade Hgrade_isInternal IsNonemptyEquidimensional
      pullback integral poincarePairing poincarePairing_bijective hX hY f (a : H X) =
    g hX hY f (a : H X)
  rw [poincarePushforward_apply_homogeneous Hgrade Hgrade_isInternal
    IsNonemptyEquidimensional pullback integral poincarePairing
    poincarePairing_bijective hX hY f i a]
  have hval := congrArg Subtype.val (DFunLike.congr_fun hhom a)
  change (poincarePushforwardHomogeneousCore Hgrade IsNonemptyEquidimensional
      pullback integral poincarePairing poincarePairing_bijective hX hY f i q a : H Y) =
    (gHom a : H Y)
  exact hval

/-- A classical Weil cohomology theory on a scheme-valued presentation over an arbitrary field. -/
structure SchemeClassicalTheory
    (k : Type u) [Field k]
    (F : Type v) [Field F] [CharZero F]
    (TateLine : Type w) [AddCommGroup TateLine] [Module F TateLine]
    (V : Type w) [Category.{z} V]
    (dimension : V → ℕ) (product : V → V → V)
    (fst : ∀ X Y, product X Y ⟶ X) (snd : ∀ X Y, product X Y ⟶ Y)
    (point : V) (H : V → Type x) (CH : V → Type y)
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH X))
    [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y) extends
      SmoothProjectivePresentation k V dimension product fst snd point CH CHgrade
        cyclePullback cyclePushforward where
  /-- The predicate for nonempty equidimensional represented schemes of dimension `d`. -/
  IsNonemptyEquidimensional : V → ℕ → Prop
  /-- The nonempty-equidimensional predicate has its geometric meaning. -/
  nonemptyEquidimensional_iff : ∀ {X d}, IsNonemptyEquidimensional X d ↔
    Nonempty (scheme.obj X).left ∧ EquidimensionalSpace (scheme.obj X).left ∧
      dimension X = d
  /-- Products of nonempty equidimensional schemes remain so, with dimensions adding. -/
  product_isNonemptyEquidimensional : ∀ {X Y d e},
    IsNonemptyEquidimensional X d → IsNonemptyEquidimensional Y e →
      IsNonemptyEquidimensional (product X Y) (d + e)
  /-- The distinguished point is nonempty and equidimensional of dimension zero. -/
  point_isNonemptyEquidimensional : IsNonemptyEquidimensional point 0
  /-- Pullback of the point fundamental class is the fundamental class of every object. -/
  fundamentalClass_pullback : ∀ X,
    cyclePullback (structureMorphism X) (1 : CHgrade point 0) = 1
  /-- A uniform comparison with actual integral geometric Chow groups. -/
  chowComparison :
    letI : ∀ X, LocallyOfFiniteType (scheme.obj X).hom :=
      fun X ↦ (projective X).isProper.toLocallyOfFiniteType
    SchemeChowComparison k scheme CH CHgrade IsNonemptyEquidimensional
  /-- The comparison preserves all geometric Chow operations. -/
  chow_compatible :
    letI : ∀ X, LocallyOfFiniteType (scheme.obj X).hom :=
      fun X ↦ (projective X).isProper.toLocallyOfFiniteType
    chowComparison.RespectsOperations cyclePullback cyclePushforward
  /-- The Chow class of a closed point on a nonempty equidimensional scheme. -/
  closedPointClass : ∀ {X d}, IsNonemptyEquidimensional X d →
    closedPoints (scheme.obj X).left → CHgrade X d
  /-- Pushforward of a closed-point class records the residue-field degree. -/
  closedPointClass_pushforward : ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (x : closedPoints (scheme.obj X).left)
      [FiniteDimensional k ((scheme.obj X).left.residueField x)],
    cyclePushforward (structureMorphism X) (closedPointClass hX x) =
      (Module.finrank k ((scheme.obj X).left.residueField x) : ℤ) •
        (1 : CHgrade point 0)
  /-- The specified class is the class of this particular geometric closed point,
  including points with inseparable residue fields. -/
  closedPointClass_comparison :
    letI : ∀ X, LocallyOfFiniteType (scheme.obj X).hom :=
      fun X ↦ (projective X).isProper.toLocallyOfFiniteType
    ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (p : closedPoints (scheme.obj X).left),
      chowComparison.top hX (closedPointClass hX p) =
        SchemeChowComparison.pointCycleClass (scheme.obj X) p
  /-- The chosen Tate line has dimension one. -/
  tateLine_rank : Module.finrank F TateLine = 1
  /-- The singly graded cohomology summands exhaust total cohomology. -/
  Hgrade_isInternal : ∀ X, DirectSum.IsInternal (Hgrade X)
  /-- Contravariant pullback on singly graded cohomology. -/
  pullback : ∀ {X Y : V}, (X ⟶ Y) → Hgrade Y →ₐᵍ[F] Hgrade X
  /-- Pullback by an identity morphism is the identity. -/
  pullback_id : ∀ X, pullback (𝟙 X) = GradedAlgHom.id F (Hgrade X)
  /-- Pullback reverses composition. -/
  pullback_comp : ∀ {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z),
    pullback (f ≫ g) = (pullback f).comp (pullback g)
  /-- Homogeneous cup products satisfy graded commutativity in cohomological degree. -/
  gradedComm : ∀ X {i i' : ℤ} (a : Hgrade X (i))
      (b : Hgrade X (i')),
    (a : H X) * b = (-1 : H X) ^ (i * i').natAbs * ((b : H X) * a)
  /-- The additive cycle-class map on total Chow and cohomology groups. -/
  cycleClass : ∀ X, CH X →+ H X
  /-- A codimension-i cycle has cohomological degree 2i in Tate coordinates.
  Its externally twisted class is exposed by twistedCycleClass. -/
  cycleClass_mem : ∀ X (i : ℤ) (alpha : CHgrade X i),
    cycleClass X alpha ∈ Hgrade X (2 * i)
  /-- The trace on a nonempty equidimensional scheme. -/
  integral : ∀ {X d}, IsNonemptyEquidimensional X d → H X →ₗ[F] F
  /-- The trace vanishes away from top cohomological degree. -/
  integral_vanishes : ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (p : ℤ), p ≠ (2 * (d : ℤ)) →
    ∀ a : Hgrade X p, integral hX a = 0
  /-- Every homogeneous cohomology group is finite-dimensional. -/
  finiteDimensional : ∀ {X d}, IsNonemptyEquidimensional X d →
    ∀ p : ℤ, Module.Finite F (Hgrade X p)
  /-- The linear map associated to the Poincare pairing. -/
  poincarePairing : ∀ {X d} (hX : IsNonemptyEquidimensional X d) (i : ℤ),
    Hgrade X (2 * (d : ℤ) - i) →ₗ[F]
      (Hgrade X (i) →ₗ[F] F)
  /-- The Poincare pairing is cup product followed by the trace. -/
  poincarePairing_apply : ∀ {X d} (hX : IsNonemptyEquidimensional X d) (i : ℤ)
      (a : Hgrade X (2 * (d : ℤ) - i))
      (b : Hgrade X (i)),
    poincarePairing hX i a b = integral hX ((b : H X) * a)
  /-- The Poincare pairing is perfect in every cohomological degree. -/
  poincarePairing_bijective : ∀ {X d} (hX : IsNonemptyEquidimensional X d)
      (i : ℤ), Function.Bijective (poincarePairing hX i)
  /-- The canonical Poincaré pushforward has the cohomological degree shift
  prescribed by dimensions. -/
  pushforward_mem : ∀ {X Y d e} (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
      (a : Hgrade X (i)),
    poincarePushforward Hgrade Hgrade_isInternal IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f a ∈
      Hgrade Y (i + 2 * ((e : ℤ) - d))
  /-- The canonical Poincaré pushforward is adjoint to pullback for the
  Poincaré pairings. -/
  pushforward_spec : ∀ {X Y d e} (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (a : H X) (b : H Y),
    integral hX (pullback f b * a) =
      integral hY (b * poincarePushforward Hgrade Hgrade_isInternal
        IsNonemptyEquidimensional pullback integral poincarePairing
        poincarePairing_bijective hX hY f a)
  /-- The exterior-product map in the Kunneth formula. -/
  kunnethMap : ∀ X Y, H X ⊗[F] H Y →ₗ[F] H (product X Y)
  /-- On pure tensors, the Kunneth map is the product of pullbacks. -/
  kunnethMap_tmul : ∀ X Y (a : H X) (b : H Y),
    kunnethMap X Y (a ⊗ₜ[F] b) = pullback (fst X Y) a * pullback (snd X Y) b
  /-- The Kunneth map adds cohomological degrees. -/
  kunnethMap_mem : ∀ X Y (p q : ℤ) (a : Hgrade X p) (b : Hgrade Y q),
    kunnethMap X Y (a ⊗ₜ[F] b) ∈ Hgrade (product X Y) (p + q)
  /-- Exterior product is an isomorphism on any specified external twists. -/
  kunnethMap_fixedTwists : ∀ X Y (r s : ℤ),
    Function.Bijective (Tate.tensorMap tateLine_rank (kunnethMap X Y) r s)
  /-- Integration of an exterior product of top-bidegree classes is multiplicative. -/
  integral_kunnethMap_tmul : ∀ {X Y d e} (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e)
      (a : Hgrade X (2 * (d : ℤ)))
      (b : Hgrade Y (2 * (e : ℤ))),
    integral (product_isNonemptyEquidimensional hX hY)
        (kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y))) = integral hX a * integral hY b
  /-- Chow pushforward has the codimension shift prescribed by dimensions. -/
  cyclePushforward_mem : ∀ {X Y d e} (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (i : ℤ)
      (alpha : CHgrade X i),
    cyclePushforward f alpha ∈ CHgrade Y (i + ((e : ℤ) - d))
  /-- Cycle classes commute with pullback. -/
  cycleClass_pullback : ∀ {X Y : V} (f : X ⟶ Y) (beta : CH Y),
    cycleClass X (cyclePullback f beta) = pullback f (cycleClass Y beta)
  /-- Cycle classes commute with pushforward. -/
  cycleClass_pushforward : ∀ {X Y d e} (hX : IsNonemptyEquidimensional X d)
      (hY : IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X),
    cycleClass Y (cyclePushforward f alpha) =
      poincarePushforward Hgrade Hgrade_isInternal IsNonemptyEquidimensional
        pullback integral poincarePairing poincarePairing_bijective hX hY f
        (cycleClass X alpha)
  /-- Cycle classes carry intersection products to cup products. -/
  cycleClass_mul : ∀ X (alpha beta : CH X),
    cycleClass X (alpha * beta) = cycleClass X alpha * cycleClass X beta
  /-- The point fundamental class has trace one. -/
  point_normalization :
    integral point_isNonemptyEquidimensional
      (cycleClass point (1 : CHgrade point 0)) = 1

namespace SchemeClassicalTheory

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
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

/-- The cohomological pushforward is derived from the supplied Poincaré
pairings.  It is an accessor for the canonical construction rather than an
additional field of `SchemeClassicalTheory`. -/
noncomputable def pushforward
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) : H X →ₗ[F] H Y :=
  WeilCohomology.poincarePushforward Hgrade T.Hgrade_isInternal
    T.IsNonemptyEquidimensional T.pullback T.integral T.poincarePairing
    T.poincarePairing_bijective hX hY f


/- Source-compatible names for the inherited presentation projections.
The stored data and laws belong only to `SmoothProjectivePresentation`. -/
namespace PresentationProjection

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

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

section GeometricChow

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

local instance chowFiniteType (X : V) : LocallyOfFiniteType (T.scheme.obj X).hom :=
  (T.projective X).isProper.toLocallyOfFiniteType

/-- The uniform top Chow comparison supplied by the theory. -/
abbrev chowTopEquiv {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    CHgrade X d ≃+ RelativeChow (fun _ ↦ 0) (T.scheme.obj X) 0 :=
  T.chowComparison.top hX

/-- The closed-point field is determined by its genuine geometric point cycle. -/
theorem closedPointClass_eq_geometric {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d)
    (p : closedPoints (T.scheme.obj X).left) :
    T.closedPointClass hX p = (T.chowTopEquiv hX).symm
      (SchemeChowComparison.pointCycleClass (T.scheme.obj X) p) :=
  (T.chowTopEquiv hX).injective (by
    rw [T.closedPointClass_comparison, AddEquiv.apply_symm_apply])

end GeometricChow

section ExternalTwists

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

/-- External Tate twists of the singly graded total cohomology. -/
abbrev twistedCohomology (_T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) (n : ℤ) := Tate.Twist F TateLine (H X) n

/-- A homogeneous degree with an external Tate twist. There is no inclusion of
all twists as independent summands of H X. -/
abbrev twistedGrade
    (_T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) (i n : ℤ) := Tate.Twist F TateLine (Hgrade X i) n

/-- The Tate shift is derived from genuine tensor powers, not stored as an
identification between subspaces of H X. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def tateTwist (X : V) (i n : ℤ) :
    T.twistedGrade X i n ⊗[F] TateLine ≃ₗ[F] T.twistedGrade X i (n + 1) :=
  Tate.shift T.tateLine_rank (Hgrade X i) n

/-- The degreewise cycle class with its source-prescribed external Tate twist. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedCycleClass (X : V) (i : ℤ) : CHgrade X i →+ T.twistedGrade X (2 * i) i :=
  (Tate.trivialization T.tateLine_rank (Hgrade X (2 * i)) i).symm.toLinearMap.toAddMonoidHom.comp
    { toFun := fun z ↦ ⟨T.cycleClass X z, T.cycleClass_mem X i z⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext ((T.cycleClass X).map_add a b) }

/-- Pullback acts on a fixed external twist. -/
def twistedPullback {X Y : V} (f : X ⟶ Y) (n : ℤ) :
    T.twistedCohomology Y n →ₗ[F] T.twistedCohomology X n :=
  TensorProduct.map (T.pullback f).toAlgHom.toLinearMap LinearMap.id

/-- A chosen trace on an external twist; the field `integral` contains its
coordinate functional with respect to the genuine Tate-line coordinate. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedIntegral
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) :
    T.twistedCohomology X d →ₗ[F] F :=
  (T.integral hX).comp (Tate.trivialization T.tateLine_rank (H X) d).toLinearMap

/-- Pushforward on dimension twists, obtained by transporting the actual coordinate map. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedPushforward
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    {X Y : V} {d e : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) :
    T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e :=
  Tate.map T.tateLine_rank (T.pushforward hX hY f) d e

/-- Exterior product on genuine fixed external twists. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedKunnethMap
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    (X Y : V) (r s : ℤ) :
    T.twistedCohomology X r ⊗[F] T.twistedCohomology Y s →ₗ[F]
      T.twistedCohomology (product X Y) (r + s) :=
  Tate.tensorMap T.tateLine_rank (T.kunnethMap X Y) r s

/-- Poincare pairing on external twists n and d-n, reconstructed from its
actual cup-trace coordinate map. Coordinate adapter using the chosen Tate coordinates; canonical external
compatibility and coherence are tracked by RL-2195. -/
def twistedPoincarePairing
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    {X : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d) (i n : ℤ) :
    T.twistedGrade X (2 * (d : ℤ) - i) ((d : ℤ) - n) →ₗ[F]
      (T.twistedGrade X i n →ₗ[F] F) :=
  (T.poincarePairing hX i).compl₁₂
    (Tate.trivialization T.tateLine_rank (Hgrade X (2 * (d : ℤ) - i))
      ((d : ℤ) - n)).toLinearMap
    (Tate.trivialization T.tateLine_rank (Hgrade X i) n).toLinearMap


/-- The represented geometric diagonal, transported through the *supplied*
fully faithful inverse on morphisms. No object or morphism is chosen. -/
def geometricDiagonal (X : V) : X ⟶ product X X :=
  T.scheme_fullyFaithful.preimage
    (Limits.prod.lift (𝟙 _) (𝟙 _) ≫ (T.schemeProduct X X).inv)

/-- The represented diagonal is the actual scheme diagonal under the specified
product comparison. -/
theorem geometricDiagonal_spec (X : V) :
    T.scheme.map (T.geometricDiagonal X) ≫ (T.schemeProduct X X).hom =
      Limits.prod.lift (𝟙 _) (𝟙 _) := by
  simp [geometricDiagonal]

/-- The represented diagonal is a section of the first projection. -/
theorem geometricDiagonal_fst (X : V) : T.geometricDiagonal X ≫ fst X X = 𝟙 X := by
  apply T.scheme_fullyFaithful.map_injective
  simp [geometricDiagonal, T.scheme_fst, Category.assoc]
  exact Limits.prod.lift_fst _ _

/-- The represented diagonal is a section of the second projection. -/
theorem geometricDiagonal_snd (X : V) : T.geometricDiagonal X ≫ snd X X = 𝟙 X := by
  apply T.scheme_fullyFaithful.map_injective
  simp [geometricDiagonal, T.scheme_snd, Category.assoc]
  exact Limits.prod.lift_snd _ _

/-- A diagonal cycle is the pushforward of the fundamental class along the
actual represented diagonal, not an arbitrary correspondence of this degree.
The geometric meaning of Chow pushforward is supplied by `T.chow_compatible`. -/
def IsDiagonalCycle {X : V} (d : ℕ) (z : CHgrade (product X X) d) : Prop :=
  (z : CH (product X X)) = cyclePushforward (T.geometricDiagonal X) (1 : CHgrade X 0)

/-- The geometric diagonal class, with the grading certified by Chow pushforward.
This uses neither a cycle-class map nor a cohomological pushforward. -/
def geometricDiagonalCycle {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) : CHgrade (product X X) d :=
  ⟨cyclePushforward (T.geometricDiagonal X) (1 : CHgrade X 0), by
    have h := T.cyclePushforward_mem hX
      (T.product_isNonemptyEquidimensional hX hX) (T.geometricDiagonal X) 0
      (1 : CHgrade X 0)
    simpa using h⟩

/-- The constructed class satisfies the diagonal specification by construction. -/
theorem geometricDiagonalCycle_spec {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) :
    T.IsDiagonalCycle d (T.geometricDiagonalCycle hX) := rfl

/-- The diagonal specification uniquely determines its homogeneous cycle. -/
theorem IsDiagonalCycle.eq {X : V} {d : ℕ}
    {a b : CHgrade (product X X) d}
    (ha : T.IsDiagonalCycle d a) (hb : T.IsDiagonalCycle d b) : a = b :=
  Subtype.ext (ha.trans hb.symm)

/-- Independently supplied external cycle classes in their source-prescribed twists. -/
abbrev ExternalCycleClass :=
  ∀ (X : V) (i : ℤ), CHgrade X i →+ T.twistedGrade X (2 * i) i

/-- Independently supplied top trace. Extension to total cohomology is by zero. -/
abbrev ExternalTopTrace {X : V} {d : ℕ}
    (_hX : T.IsNonemptyEquidimensional X d) :=
  T.twistedGrade X (2 * (d : ℤ)) d →ₗ[F] F

/-- The ordered cup--trace pairing on total external twists. The degree-`i`
argument is on the left of the cup product, as in the pushforward adjunction. -/
def externalPoincarePairing {X : V} {d : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (ell : T.ExternalTopTrace hX) (n : ℤ) :
    T.twistedCohomology X n →ₗ[F]
      (T.twistedCohomology X ((d : ℤ) - n) →ₗ[F] F) :=
  TensorProduct.curry
    ((extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ell).comp
      ((TensorProduct.map LinearMap.id
        (Tate.powerCongr (show n + ((d : ℤ) - n) = (d : ℤ) by omega)).toLinearMap).comp
          (Tate.tensorMap T.tateLine_rank
            (TensorProduct.lift (LinearMap.mul F (H X))) n ((d : ℤ) - n))))

/-- The unique inverse of the specified external Künneth map. Its bijectivity is
part of the theory; no arbitrary isomorphism is an input. -/
def externalKunnethEquiv (X Y : V) (r s : ℤ) :
    T.twistedCohomology X r ⊗[F] T.twistedCohomology Y s ≃ₗ[F]
      T.twistedCohomology (product X Y) (r + s) :=
  LinearEquiv.ofBijective (T.twistedKunnethMap X Y r s)
    (T.kunnethMap_fixedTwists X Y r s)

/-- Twist zero is canonically the original module, using the empty tensor power. -/
def externalZeroTwist (X : V) : T.twistedCohomology X 0 ≃ₗ[F] H X :=
  TensorProduct.congr (LinearEquiv.refl F _) Tate.unit.symm ≪≫ₗ
    TensorProduct.rid F _

/-- Computation rule for the specified external Künneth inverse. -/
theorem externalKunnethEquiv_symm_map (X Y : V) (r s : ℤ)
    (a : T.twistedCohomology X r ⊗[F] T.twistedCohomology Y s) :
    (T.externalKunnethEquiv X Y r s).symm (T.twistedKunnethMap X Y r s a) = a :=
  (T.externalKunnethEquiv X Y r s).symm_apply_apply a

/-- The tensor of a general correspondence class. This construction does not
claim that the class is a diagonal. The Tate power is retained in the left factor. -/
def externalCorrespondenceTensor (gamma : T.ExternalCycleClass)
    {Y : V} (e : ℕ) (z : CHgrade (product Y Y) e) :
    T.twistedCohomology Y e ⊗[F] H Y :=
  TensorProduct.map LinearMap.id (T.externalZeroTwist Y).toLinearMap
    ((T.externalKunnethEquiv Y Y e 0).symm
      (by simpa using
        (twistedInclusion (Hgrade (product Y Y)) (2 * (e : ℤ)) e
          (gamma (product Y Y) e z))))

/-- Contraction against an arbitrary correspondence. On `a`, the functional
on the right factor is `b ↦ Tr_X(f* b ∪ a)`. No diagonal assertion is made. -/
def externalCorrespondenceContraction (gamma : T.ExternalCycleClass)
    {X Y : V} {d : ℕ} (hX : T.IsNonemptyEquidimensional X d)
    (ell : T.ExternalTopTrace hX) (f : X ⟶ Y) (e : ℕ)
    (z : CHgrade (product Y Y) e) :
    T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e := by
  let multiply : H Y ⊗[F] H X →ₗ[F] H X :=
    TensorProduct.lift ((LinearMap.mul F (H X)).compl₁₂
      (T.pullback f).toAlgHom.toLinearMap LinearMap.id)
  let functional : T.twistedCohomology X d →ₗ[F] (H Y →ₗ[F] F) :=
    (TensorProduct.curry
      ((extendTopTrace (Hgrade X) (T.Hgrade_isInternal X) d ell).comp
        ((TensorProduct.map multiply LinearMap.id).comp
          (TensorProduct.assoc F (H Y) (H X)
            (Tate.Power F TateLine (d : ℤ))).symm.toLinearMap))).flip
  exact (TensorProduct.rid F (T.twistedCohomology Y e)).toLinearMap.comp
    (((LinearMap.applyₗ (T.externalCorrespondenceTensor gamma e z)).comp
      (LinearMap.lTensorHom (T.twistedCohomology Y e))).comp functional)

/-- External pushforward: contract the genuine target diagonal against pullback
and the supplied source trace. Compatibility of these external data is a separate
property, rather than a substitute for this construction. -/
def externalPushforward (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ell : T.ExternalTopTrace hX) (f : X ⟶ Y) :
    T.twistedCohomology X d →ₗ[F] T.twistedCohomology Y e :=
  T.externalCorrespondenceContraction gamma hX ell f e (T.geometricDiagonalCycle hY)

/-- Any cycle certified as the geometric diagonal gives the same pushforward. -/
theorem externalPushforward_eq_contraction (gamma : T.ExternalCycleClass)
    {X Y : V} {d e : ℕ}
    (hX : T.IsNonemptyEquidimensional X d) (hY : T.IsNonemptyEquidimensional Y e)
    (ell : T.ExternalTopTrace hX) (f : X ⟶ Y)
    (z : CHgrade (product Y Y) e) (hz : T.IsDiagonalCycle e z) :
    T.externalPushforward gamma hX hY ell f =
      T.externalCorrespondenceContraction gamma hX ell f e z := by
  have hz' : z = T.geometricDiagonalCycle hY :=
    IsDiagonalCycle.eq T hz (T.geometricDiagonalCycle_spec hY)
  rw [hz']
  rfl

end ExternalTwists

/-- The intrinsic predicate is equivalent to nonemptiness, equidimensionality, and the specified dimension. -/
theorem nonemptyEquidimensional_spec
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward)
    {X : V} {d : ℕ} :
    T.IsNonemptyEquidimensional X d ↔
      Nonempty (T.scheme.obj X).left ∧ EquidimensionalSpace (T.scheme.obj X).left ∧
        dimension X = d := sorry

/-- The scheme presentation consists of faithful morphisms, smooth projectivity, and essential surjectivity. -/
theorem schemePresentation_spec
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) :
    (∀ (X Y : V), Function.Bijective (T.scheme.map : (X ⟶ Y) → _)) ∧
    (∀ X, Smooth (T.scheme.obj X).hom) ∧
    (∀ X, Projective (T.scheme.obj X).hom) ∧
    (∀ S : SchemeOverField k, [Smooth S.hom] → [Projective S.hom] →
      ∃ X : V, Nonempty (T.scheme.obj X ≅ S)) := sorry

/-- Poincare duality comprises finite-dimensional graded pieces, the cup-trace pairing, and its perfectness. -/
theorem poincareDuality_spec
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) :
    (∀ {X d}, T.IsNonemptyEquidimensional X d → ∀ p : ℤ,
      Module.Finite F (Hgrade X p)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ)
      (a : Hgrade X (2 * (d : ℤ) - i)) (b : Hgrade X (i)),
      T.poincarePairing hX i a b = T.integral hX ((b : H X) * a)) ∧
    (∀ {X d} (hX : T.IsNonemptyEquidimensional X d) (i : ℤ),
      Function.Bijective (T.poincarePairing hX i)) := sorry

/-- The Kunneth formula describes pure tensors, grading, fixed-twist isomorphisms,
and integration of top-bidegree exterior products. -/
theorem kunnethFormula_spec
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) :
    (∀ X Y (a : H X) (b : H Y),
      T.kunnethMap X Y (a ⊗ₜ[F] b) =
        T.pullback (fst X Y) a * T.pullback (snd X Y) b) ∧
    (∀ X Y (p q : ℤ) (a : Hgrade X p) (b : Hgrade Y q),
      T.kunnethMap X Y (a ⊗ₜ[F] b) ∈ Hgrade (product X Y) (p + q)) ∧
    (∀ X Y (r s : ℤ),
      Function.Bijective (Tate.tensorMap T.tateLine_rank (T.kunnethMap X Y) r s)) ∧
    (∀ {X Y d e} (hX : T.IsNonemptyEquidimensional X d)
      (hY : T.IsNonemptyEquidimensional Y e)
      (a : Hgrade X (2 * (d : ℤ)))
      (b : Hgrade Y (2 * (e : ℤ))),
      T.integral (T.product_isNonemptyEquidimensional hX hY)
          (T.kunnethMap X Y ((a : H X) ⊗ₜ[F] (b : H Y))) =
        T.integral hX a * T.integral hY b) := sorry

/-- Cycle-class compatibility comprises pullback, pushforward, products, and point normalization. -/
theorem cycleClassCompatibility_spec
    (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) :
    (∀ {X Y : V} (f : X ⟶ Y) (beta : CH Y),
      T.cycleClass X (cyclePullback f beta) = T.pullback f (T.cycleClass Y beta)) ∧
    (∀ {X Y d e} (hX : T.IsNonemptyEquidimensional X d)
      (hY : T.IsNonemptyEquidimensional Y e) (f : X ⟶ Y) (alpha : CH X),
      T.cycleClass Y (cyclePushforward f alpha) =
        T.pushforward hX hY f (T.cycleClass X alpha)) ∧
    (∀ X (alpha beta : CH X),
      T.cycleClass X (alpha * beta) = T.cycleClass X alpha * T.cycleClass X beta) ∧
    T.integral T.point_isNonemptyEquidimensional
      (T.cycleClass point (1 : CHgrade point 0)) = 1 := sorry

end SchemeClassicalTheory

end WeilCohomology
