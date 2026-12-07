module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import Mathlib.Algebra.DirectSum.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Cohomology.Even

variable {X S : Scheme.{u}}

/-- The even degree `2 * i` component of relative de Rham cohomology. -/
abbrev component (f : X ⟶ S) (i : ℕ) : Type u :=
  DeRham.cohomology f (2 * (i : ℤ))

/-- The direct sum of all nonnegative even relative de Rham cohomology groups.

The index is the nonnegative half-degree; the summand at `i` is the actual de Rham
cohomology group in degree `2 * i`. -/
abbrev Carrier (f : X ⟶ S) : Type u :=
  DirectSum ℕ (component f)

/-- The arithmetic reindexing used by the even cup product. -/
theorem degree_add (i j : ℕ) :
    2 * (i : ℤ) + 2 * (j : ℤ) = 2 * ((i + j : ℕ) : ℤ) := by
  omega

/-- The actual cup product on homogeneous even components, reindexed by half-degree. -/
noncomputable def componentCup (f : X ⟶ S) (i j : ℕ)
    (x : component f i) (y : component f j) : component f (i + j) :=
  (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom
    ((CanonicalAction.cupMorphism f (2 * (i : ℤ)) (2 * (j : ℤ))).hom (x ⊗ₜ y))

/-- The homogeneous cup map, bundled as an additive map in the second factor. -/
noncomputable def componentCupRight (f : X ⟶ S) (i j : ℕ) (x : component f i) :
    component f j →+ component f (i + j) := by
  let b := (CanonicalAction.cupBilinear f (2 * (i : ℤ)) (2 * (j : ℤ))) x
  exact
    { toFun := fun y ↦
        (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom (b y)
      map_zero' := by
        change (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom (b 0) = 0
        rw [map_zero]
        exact map_zero (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom
      map_add' := by
        intro y z
        change
          (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom (b (y + z)) =
            (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom (b y) +
              (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom (b z)
        rw [map_add]
        exact map_add (eqToHom (congrArg (DeRham.cohomology f) (degree_add i j))).hom _ _ }

/-- Left multiplication by a homogeneous even class on the direct sum. -/
noncomputable def componentCupLeft (f : X ⟶ S) (i : ℕ) (x : component f i) :
    Carrier f →+ Carrier f :=
  DirectSum.toAddMonoid fun j ↦
    (DirectSum.of (component f) (i + j)).comp (componentCupRight f i j x)

/-- Cup multiplication on the even direct sum, defined by the finite-support sum of the
homogeneous cup maps. -/
noncomputable def cup (f : X ⟶ S) : Carrier f → Carrier f → Carrier f := by
  classical
  exact fun x y ↦ x.sum fun i xi ↦ componentCupLeft f i xi y

/-- The cohomological unit in the degree-zero summand of the even direct sum. -/
noncomputable def one (f : X ⟶ S) : Carrier f :=
  DirectSum.of (component f) 0 (ClassAction.cohomologyOneCanonical f)

/-- The canonical first Chern class in the degree-one even summand. -/
noncomputable def firstChern (f : X ⟶ S) (L : X.Modules)
    [Scheme.Modules.Invertible L] : Carrier f :=
  DirectSum.of (component f) 1 (DeRham.firstChernClass f L)

/-- Pullback of even cohomology along a commutative square, componentwise through the
canonical derived pullback of the de Rham complex. -/
noncomputable def pullback {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) : Carrier h → Carrier h' := by
  classical
  exact fun x ↦ x.sum fun i xi ↦
    DirectSum.of (component h') i
      ((Cohomology.restrictedPullback sq (2 * (i : ℤ))
        (hPull := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived
          (Cohomology.coefficientHom sq))).hom xi)

/-- The canonical absolute base morphism to the scheme `Spec ℤ`. -/
noncomputable abbrev integerBase (X : Scheme.{u}) :
    X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from X

/-- Naturality of the canonical absolute base morphism. -/
theorem integerBase_naturality {X' X : Scheme.{u}} (f : X' ⟶ X) :
    f ≫ integerBase X = integerBase X' := by
  exact specULiftZIsTerminal.hom_ext _ _

/-- The canonical commutative square for absolute de Rham pullback. -/
theorem integerBaseSquare {X' X : Scheme.{u}} (f : X' ⟶ X) :
    CommSq f (integerBase X') (integerBase X) (𝟙 _) :=
  ⟨by simpa using integerBase_naturality f⟩

/-- Absolute even de Rham cohomology over `ℤ`. -/
abbrev absoluteCarrier (X : Scheme.{u}) : Type u :=
  Carrier (integerBase X)

/-- Cup multiplication on absolute even de Rham cohomology. -/
noncomputable abbrev absoluteCup (X : Scheme.{u}) :
    absoluteCarrier X → absoluteCarrier X → absoluteCarrier X :=
  cup (integerBase X)

/-- The absolute de Rham unit. -/
noncomputable abbrev absoluteOne (X : Scheme.{u}) : absoluteCarrier X :=
  one (integerBase X)

/-- The absolute first Chern class of an invertible module. -/
noncomputable def absoluteFirstChern (X : Scheme.{u}) (L : X.Modules)
    [Scheme.Modules.Invertible L] : absoluteCarrier X :=
  firstChern (integerBase X) L

/-- Absolute even de Rham pullback induced by a scheme morphism. -/
noncomputable def absolutePullback {X' X : Scheme.{u}} (f : X' ⟶ X) :
    absoluteCarrier X → absoluteCarrier X' :=
  pullback (integerBaseSquare f)

/-- Homogeneous left multiplication is additive in its class. -/
theorem componentCupLeft_add (f : X ⟶ S) (i : ℕ)
    (x y : component f i) :
    componentCupLeft f i (x + y) = componentCupLeft f i x + componentCupLeft f i y := by
  apply DirectSum.addHom_ext
  intro j z
  simp only [componentCupLeft, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    AddMonoidHom.add_apply]
  simp only [componentCupRight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    map_add, LinearMap.add_apply]

/-- Multiplication by the zero homogeneous class vanishes. -/
theorem componentCupLeft_zero (f : X ⟶ S) (i : ℕ) :
    componentCupLeft f i 0 = 0 := by
  apply DirectSum.addHom_ext
  intro j z
  simp only [componentCupLeft, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    componentCupRight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    map_zero, LinearMap.zero_apply, AddMonoidHom.zero_apply]

/-- Cup multiplication is the displayed finite sum of the actual homogeneous cup maps. -/
theorem cup_of_of (f : X ⟶ S) (i j : ℕ)
    (x : component f i) (y : component f j) :
    cup f (DirectSum.of (component f) i x) (DirectSum.of (component f) j y) =
      DirectSum.of (component f) (i + j) (componentCup f i j x y) := by
  classical
  rw [cup, show DirectSum.of (component f) i x = DFinsupp.single i x from rfl,
    DFinsupp.sum_single_index]
  · simp only [componentCupLeft, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    rfl
  · simp [componentCupLeft_zero]

/-- The even cup product is additive in each variable. -/
theorem cup_add_left (f : X ⟶ S) (x y z : Carrier f) :
    cup f (x + y) z = cup f x z + cup f y z := by
  classical
  exact DFinsupp.sum_add_index
    (fun i ↦ by simp [componentCupLeft_zero])
    (fun i a b ↦ by rw [componentCupLeft_add, AddMonoidHom.add_apply])

/-- The even cup product is additive in the second variable. -/
theorem cup_add_right (f : X ⟶ S) (x y z : Carrier f) :
    cup f x (y + z) = cup f x y + cup f x z := by
  classical
  simp only [cup, map_add, DFinsupp.sum, Finset.sum_add_distrib]

@[simp]
theorem cup_zero_right (f : X ⟶ S) (x : Carrier f) : cup f x 0 = 0 := by
  classical
  simp [cup, DFinsupp.sum]

@[simp]
theorem cup_zero_left (f : X ⟶ S) (x : Carrier f) : cup f 0 x = 0 := by
  classical
  exact DFinsupp.sum_zero_index

/-- The canonical unit is a left unit for the even cup product. -/
theorem one_cup (f : X ⟶ S) (x : Carrier f) :
    cup f (one f) x = x := by
  sorry

/-- The canonical unit is a right unit for the even cup product. -/
theorem cup_one (f : X ⟶ S) (x : Carrier f) :
    cup f x (one f) = x := by
  sorry

/-- The even cup product is associative. -/
theorem cup_assoc (f : X ⟶ S) (x y z : Carrier f) :
    cup f (cup f x y) z = cup f x (cup f y z) := by
  sorry

/-- Even de Rham cup multiplication is commutative (all represented degrees are even). -/
theorem cup_comm (f : X ⟶ S) (x y : Carrier f) :
    cup f x y = cup f y x := by
  sorry

/-- The component of the canonical unit is the de Rham unit in degree zero and vanishes in
positive degree. -/
theorem one_component (f : X ⟶ S) (i : ℕ) :
    (one f) i = match i with
      | 0 => ClassAction.cohomologyOneCanonical f
      | _ + 1 => 0 := by
  cases i with
  | zero => exact DirectSum.of_eq_same _ _
  | succ i => exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- The component formula for canonical even pullback. -/
theorem pullback_of_of {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) (i : ℕ) (x : component h i) :
    pullback sq (DirectSum.of (component h) i x) =
      DirectSum.of (component h') i
        ((Cohomology.restrictedPullback sq (2 * (i : ℤ))
          (hPull := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived
            (Cohomology.coefficientHom sq))).hom x) := by
  classical
  exact DFinsupp.sum_single_index (by simp)

@[simp]
theorem pullback_zero {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) : pullback sq 0 = 0 := by
  classical
  exact DFinsupp.sum_zero_index

theorem pullback_add {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) (x y : Carrier h) :
    pullback sq (x + y) = pullback sq x + pullback sq y := by
  classical
  exact DFinsupp.sum_add_index (fun i ↦ by simp)
    (fun i a b ↦ by simp)

/-- Pullback preserves the even cup product. -/
theorem pullback_cup {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) (x y : Carrier h) :
    pullback sq (cup h x y) = cup h' (pullback sq x) (pullback sq y) := by
  sorry

/-- Pullback preserves the canonical even unit. -/
theorem pullback_one {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) :
    pullback sq (one h) = one h' := by
  sorry

/-- Pullback preserves the canonical first Chern class of an invertible module. -/
theorem pullback_firstChern {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) (L : X.Modules) [Scheme.Modules.Invertible L] :
    pullback sq (firstChern h L) =
      firstChern h' ((Scheme.Modules.pullback f).obj L) := by
  sorry

/-- Absolute pullback preserves the canonical first Chern class. -/
theorem absolutePullback_firstChern {X' X : Scheme.{u}} (f : X' ⟶ X)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    absolutePullback f (absoluteFirstChern X L) =
      absoluteFirstChern X' ((Scheme.Modules.pullback f).obj L) := by
  exact pullback_firstChern (integerBaseSquare f) L

/-- Absolute pullback preserves the canonical unit. -/
theorem absolutePullback_one {X' X : Scheme.{u}} (f : X' ⟶ X) :
    absolutePullback f (absoluteOne X) = absoluteOne X' := by
  exact pullback_one (integerBaseSquare f)

/-- Absolute pullback preserves cup multiplication. -/
theorem absolutePullback_cup {X' X : Scheme.{u}} (f : X' ⟶ X)
    (x y : absoluteCarrier X) :
    absolutePullback f (absoluteCup X x y) =
      absoluteCup X' (absolutePullback f x) (absolutePullback f y) := by
  exact pullback_cup (integerBaseSquare f) x y

/-- Cup powers in the even direct sum, including the zeroth power. -/
def power (f : X ⟶ S) (x : Carrier f) : ℕ → Carrier f
  | 0 => one f
  | n + 1 => cup f (power f x n) x

/-- The direct-sum power of a degree-two class is its actual homogeneous cup power. -/
theorem power_of (f : X ⟶ S) (x : component f 1) (n : ℕ) :
    power f (DirectSum.of (component f) 1 x) n =
      DirectSum.of (component f) n (CanonicalAction.evenPower f x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [power, ih, cup_of_of]
      rfl

/-- Degree transport as an additive map, with no choice of an isomorphism. -/
def degreeCast (f : X ⟶ S) {a b : ℤ} (h : a = b) :
    cohomology f a →+ cohomology f b :=
  (eqToHom (congrArg (cohomology f) h)).hom.toAddMonoidHom

@[simp]
theorem degreeCast_rfl (f : X ⟶ S) (a : ℤ) (x : cohomology f a) :
    degreeCast f (rfl : a = a) x = x := rfl

@[simp]
theorem degreeCast_trans (f : X ⟶ S) {a b c : ℤ} (h : a = b) (k : b = c)
    (x : cohomology f a) :
    degreeCast f k (degreeCast f h x) = degreeCast f (h.trans k) x := by
  subst b
  subst c
  rfl

/-- Cup multiplication commutes with transport of the right degree. -/
theorem degreeCast_cup_right (f : X ⟶ S) (a b c d : ℤ)
    (h : b = c) (k : a + c = d)
    (x : cohomology f a) (y : cohomology f b) :
    degreeCast f k ((CanonicalAction.cupMorphism f a c).hom
      (x ⊗ₜ degreeCast f h y)) =
    degreeCast f ((congrArg (fun t ↦ a + t) h).trans k)
      ((CanonicalAction.cupMorphism f a b).hom (x ⊗ₜ y)) := by
  subst c
  rfl

/-- Restricting scalars leaves the underlying degree transport unchanged. -/
theorem restricted_degreeCast {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) {a b : ℤ} (e : a = b) (x : cohomology h' a) :
    (eqToHom (congrArg (Cohomology.restricted sq) e)).hom x =
      degreeCast h' e x := by
  subst b
  rfl

/-- Canonical pullback commutes with transport of cohomological degree. -/
theorem degreeCast_pullback {X' X S' S : Scheme.{u}}
    {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq f h' h g) {a b : ℤ} (e : a = b) (x : cohomology h a) :
    (Cohomology.restrictedPullback sq b
      (hPull := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived
        (Cohomology.coefficientHom sq))).hom (degreeCast h e x) =
    degreeCast h' e ((Cohomology.restrictedPullback sq a
      (hPull := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived
        (Cohomology.coefficientHom sq))).hom x) := by
  subst b
  rfl

/-- Transporting the degree of a summand does not change its direct-sum class. -/
theorem of_degreeCast (f : X ⟶ S) {i j : ℕ} (h : i = j) (x : component f i) :
    DirectSum.of (component f) j
        (degreeCast f (congrArg (fun n : ℕ ↦ 2 * (n : ℤ)) h) x) =
      DirectSum.of (component f) i x := by
  subst j
  rfl

/-- The degree normalization from a base half-degree `j` to total half-degree `i+j`. -/
theorem shiftedDegree_add (i j : ℕ) :
    2 * (j : ℤ) = 2 * ((i + j : ℕ) : ℤ) - ((2 * i : ℕ) : ℤ) := by
  omega

/-- The reverse normalization, used only when the shifted degree is nonnegative. -/
theorem shiftedDegree_sub (n i : ℕ) (h : i ≤ n) :
    2 * (n : ℤ) - ((2 * i : ℕ) : ℤ) = 2 * ((n - i : ℕ) : ℤ) := by
  omega

/-- The source of the degree-`2n` projective-bundle formula. -/
abbrev shiftedComponent (f : X ⟶ S) (r n : ℕ) : Type u :=
  DirectSum (Fin r) fun i ↦ cohomology f (2 * (n : ℤ) - ((2 * (i : ℕ) : ℕ) : ℤ))

/-- Degree transport in both layers of the shifted direct sum. -/
theorem shiftedOf_degreeCast (f : X ⟶ S) (r : ℕ) (i : Fin r) {n m : ℕ}
    (h : n = m) (x : cohomology f (2 * (n : ℤ) - ((2 * (i : ℕ) : ℕ) : ℤ))) :
    DirectSum.of (shiftedComponent f r) m
        (DirectSum.of _ i (degreeCast f
          (congrArg (fun n : ℕ ↦ 2 * (n : ℤ) - ((2 * (i : ℕ) : ℕ) : ℤ)) h) x)) =
      DirectSum.of (shiftedComponent f r) n (DirectSum.of _ i x) := by
  subst m
  rfl

/-- Explicit regrading: the `(i,j)` summand is placed in total half-degree `i+j`. -/
def regrade (f : X ⟶ S) (r : ℕ) :
    (DirectSum (Fin r) fun _ ↦ Carrier f) →+ DirectSum ℕ (shiftedComponent f r) :=
  DirectSum.toAddMonoid fun i ↦ DirectSum.toAddMonoid fun j ↦
    (DirectSum.of (shiftedComponent f r) ((i : ℕ) + j)).comp
      ((DirectSum.of
        (fun k : Fin r ↦ cohomology f
          (2 * (((i : ℕ) + j : ℕ) : ℤ) - ((2 * (k : ℕ) : ℕ) : ℤ))) i).comp
        (degreeCast f (shiftedDegree_add i j)))

/-- The reverse regrading drops negative-degree terms and shifts the others back by `i`.
Both functions in the comparison are explicit; no inverse is selected from a Prop. -/
def ungrade (f : X ⟶ S) (r : ℕ) :
    DirectSum ℕ (shiftedComponent f r) →+ DirectSum (Fin r) (fun _ ↦ Carrier f) :=
  DirectSum.toAddMonoid fun n ↦ DirectSum.toAddMonoid fun i ↦
    if h : (i : ℕ) ≤ n then
      (DirectSum.of (fun _ : Fin r ↦ Carrier f) i).comp
        ((DirectSum.of (component f) (n - (i : ℕ))).comp
          (degreeCast f (shiftedDegree_sub n i h)))
    else 0

@[simp]
theorem regrade_of_of (f : X ⟶ S) (r : ℕ) (i : Fin r) (j : ℕ)
    (x : component f j) :
    regrade f r (DirectSum.of (fun _ : Fin r ↦ Carrier f) i
      (DirectSum.of (component f) j x)) =
      DirectSum.of (shiftedComponent f r) ((i : ℕ) + j)
        (DirectSum.of _ i (degreeCast f (shiftedDegree_add i j) x)) := by
  simp only [regrade, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

/-- The reverse regrading on a nonnegative shifted generator. -/
theorem ungrade_of_of (f : X ⟶ S) (r n : ℕ) (i : Fin r) (h : (i : ℕ) ≤ n)
    (x : cohomology f (2 * (n : ℤ) - ((2 * (i : ℕ) : ℕ) : ℤ))) :
    ungrade f r (DirectSum.of (shiftedComponent f r) n (DirectSum.of _ i x)) =
      DirectSum.of (fun _ : Fin r ↦ Carrier f) i
        (DirectSum.of (component f) (n - (i : ℕ))
          (degreeCast f (shiftedDegree_sub n i h) x)) := by
  simp only [ungrade, DirectSum.toAddMonoid_of, dif_pos h, AddMonoidHom.comp_apply]

/-- Regrading and then undoing the shift preserves every nonnegative summand. -/
theorem ungrade_regrade (f : X ⟶ S) (r : ℕ) :
    (ungrade f r).comp (regrade f r) = AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro i x
  suffices h : ((ungrade f r).comp (regrade f r)).comp
      (DirectSum.of (fun _ : Fin r ↦ Carrier f) i) =
      DirectSum.of (fun _ : Fin r ↦ Carrier f) i by
    exact DFunLike.congr_fun h x
  apply DirectSum.addHom_ext
  intro j y
  change ungrade f r (regrade f r
    (DirectSum.of (fun _ : Fin r ↦ Carrier f) i (DirectSum.of (component f) j y))) = _
  rw [regrade_of_of]
  rw [ungrade_of_of f r _ i (Nat.le_add_right _ _)]
  have hj : (i : ℕ) + j - (i : ℕ) = j := by omega
  simp only [degreeCast_trans]
  exact congrArg (DirectSum.of (fun _ : Fin r ↦ Carrier f) i)
    (of_degreeCast f hj.symm y)

/-- The de Rham complex and its right-derived global sections have no negative cohomology. -/
theorem cohomology_eq_zero_of_neg (f : X ⟶ S) (q : ℤ) (hq : q < 0)
    (x : cohomology f q) : x = 0 := by
  sorry

/-- Undoing the regrading loses only negative-degree groups, which vanish. -/
theorem regrade_ungrade (f : X ⟶ S) (r : ℕ) :
    (regrade f r).comp (ungrade f r) = AddMonoidHom.id _ := by
  apply DirectSum.addHom_ext
  intro n x
  suffices h : ((regrade f r).comp (ungrade f r)).comp
      (DirectSum.of (shiftedComponent f r) n) =
      DirectSum.of (shiftedComponent f r) n by
    exact DFunLike.congr_fun h x
  apply DirectSum.addHom_ext
  intro i y
  change regrade f r (ungrade f r
    (DirectSum.of (shiftedComponent f r) n (DirectSum.of _ i y))) = _
  by_cases h : (i : ℕ) ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ungrade_of_of f r _ i (Nat.le_add_right _ _)]
    rw [regrade_of_of]
    simp only [degreeCast_trans]
    have hn : (i : ℕ) + ((i : ℕ) + j - (i : ℕ)) = (i : ℕ) + j := by omega
    exact shiftedOf_degreeCast f r i hn.symm y
  · have hy : y = 0 := cohomology_eq_zero_of_neg f _ (by omega) y
    subst y
    simp only [map_zero]

/-- The direct-sum comparison with explicit forward and reverse regrading functions. -/
def regradeEquiv (f : X ⟶ S) (r : ℕ) :
    (DirectSum (Fin r) fun _ ↦ Carrier f) ≃+ DirectSum ℕ (shiftedComponent f r) :=
  { regrade f r with
    invFun := ungrade f r
    left_inv := fun x ↦ DFunLike.congr_fun (ungrade_regrade f r) x
    right_inv := fun x ↦ DFunLike.congr_fun (regrade_ungrade f r) x }

end AlgebraicGeometry.Scheme.DeRham.Cohomology.Even
