module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
# Frobenius on standard polynomial resolutions

For a prime vanishing in the base ring, the Frobenius square induces a map of standard
polynomial resolutions. This map is simplicially homotopic to degreewise Frobenius; both
maps take values in the resolution restricted along base Frobenius.
-/

@[expose] public section

open CommRingCat.Under.FreeAlgebra
open CategoryTheory
open Opposite
open Under

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

namespace Frobenius

variable (p : ℕ) [Fact p.Prime]

/-- The prime `p` vanishes in every algebra over a ring in which `p` vanishes. -/
theorem algebra_prime_eq_zero {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    (p : B.right) = 0 := by
  exact RingHom.natCast_eq_zero_of_eq_zero p B.hom.hom hp

/-- The prime `p` vanishes in every standard-resolution term over a ring in which `p` vanishes. -/
theorem standardSimplicial_prime_eq_zero {A : CommRingCat.{u}} (hp : (p : A) = 0)
    (B : Under A) (n : SimplexCategoryᵒᵖ) :
    (p : (standardSimplicial A B).obj n) = 0 := by
  exact algebra_prime_eq_zero p hp (((evaluation A).obj B).left.obj n)

/-- The Frobenius endomorphism of a commutative ring in which the prime `p` vanishes. -/
def hom {A : CommRingCat.{u}} (hp : (p : A) = 0) : A ⟶ A :=
  CommRingCat.ofHom (RingHom.frobeniusOfPrime p hp)

/-- The Frobenius morphism of a ring sends `x` to `x ^ p`. -/
theorem hom_apply {A : CommRingCat.{u}} (hp : (p : A) = 0) (x : A) :
    (hom p hp).hom x = x ^ p := by
  rfl

/-- The Frobenius endomorphism of the resolved algebra. -/
def homResolved {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    B.right ⟶ B.right :=
  hom p (algebra_prime_eq_zero p hp B)

/-- The resolved Frobenius morphism sends `x` to `x ^ p`. -/
theorem homResolved_apply {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (x : B.right) :
    (homResolved p hp B).hom x = x ^ p := by
  rfl

/-- The Frobenius maps of `A` and `B` form a commutative square with the structure map. -/
theorem w {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    hom p hp ≫ B.hom = B.hom ≫ homResolved p hp B := by
  apply CommRingCat.hom_ext
  exact RingHom.frobeniusOfPrime_naturality p B.hom.hom hp
    (algebra_prime_eq_zero p hp B)

/-- Frobenius of an `A`-algebra, as a morphism to the restriction along `F_A`. -/
def underHom {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    B ⟶ (Under.map (hom p hp)).obj B :=
  Under.homMk (homResolved p hp B) (w p hp B).symm

/-- The underlying ring map of `underHom` is resolved Frobenius. -/
theorem underHom_right {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    (underHom p hp B).right = homResolved p hp B := by
  rfl

/-- The map of standard resolutions induced by the Frobenius square of `A ⟶ B`. -/
def functoriality {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    ((evaluation A).obj B).left ⟶
      ((evaluation A).obj B).left ⋙ Under.map (hom p hp) :=
  functorialityMap (hom p hp) (homResolved p hp B) (w p hp B)

/-- Components of the Frobenius functoriality map are iterate maps along the Frobenius square. -/
theorem functoriality_app {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (functoriality p hp B).app n =
      iterateHom (hom p hp) (homResolved p hp B) (w p hp B) (n.unop.len + 1) := by
  rfl

/-- Underlying ring components of Frobenius functoriality are the iterate ring maps. -/
theorem functoriality_app_right {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    ((functoriality p hp B).app n).right =
      iterateRightHom (hom p hp) (homResolved p hp B) (n.unop.len + 1) := by
  exact functorialityMap_app_right _ _ _ n

/-- Frobenius functoriality commutes with the standard augmentations through `F_B`. -/
theorem functoriality_augmentation {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    CommSq ((functoriality p hp B).app n) (((evaluation A).obj B).hom.app n)
      ((Under.map (hom p hp)).map (((evaluation A).obj B).hom.app n))
      (underHom p hp B) := by
  exact functorialityMap_augmentation _ _ _ n

/-- The Frobenius morphism of the standard resolution, given by Frobenius on each term. -/
def degreewise {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    ((evaluation A).obj B).left ⟶
      ((evaluation A).obj B).left ⋙ Under.map (hom p hp) where
  app n := underHom p hp (((evaluation A).obj B).left.obj n)
  naturality m n f := by
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (map_pow ((((evaluation A).obj B).left.map f).right.hom) x p).symm

/-- A component of degreewise Frobenius is Frobenius of that standard-resolution term. -/
theorem degreewise_app {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (degreewise p hp B).app n = underHom p hp (((evaluation A).obj B).left.obj n) := by
  rfl

/-- The underlying ring map of a degreewise Frobenius component is Frobenius of that term. -/
theorem degreewise_app_right {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    ((degreewise p hp B).app n).right =
      hom p (algebra_prime_eq_zero p hp (((evaluation A).obj B).left.obj n)) := by
  rfl

/-- Degreewise Frobenius sends an element of a standard-resolution term to its `p`-th power. -/
theorem degreewise_apply {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) (x : (((evaluation A).obj B).left.obj n).right) :
    ((degreewise p hp B).app n).right.hom x = x ^ p := by
  rfl

/-- Degreewise Frobenius commutes with the standard augmentations through `F_B`. -/
theorem degreewise_augmentation {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    CommSq ((degreewise p hp B).app n) (((evaluation A).obj B).hom.app n)
      ((Under.map (hom p hp)).map (((evaluation A).obj B).hom.app n))
      (underHom p hp B) := by
  constructor
  apply Under.UnderMorphism.ext
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact map_pow ((((evaluation A).obj B).hom.app n).right.hom) x p

section HomotopyProof

-- Use the free-algebra adjunction to check the homotopy identities on generators.
set_option backward.isDefEq.respectTransparency false

omit [Fact p.Prime] in
private theorem ext_free {A : CommRingCat.{u}} {E : Type u} {B : Under A}
    (f g : algebraic A E ⟶ B)
    (h : ∀ x, f.right (generator A x) = g.right (generator A x)) : f = g := by
  apply ((CommRingCat.Under.FreeAlgebra.adjunction A).homEquiv E B).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext x
  exact h x

omit [Fact p.Prime] in
private theorem comparison_generator (A : CommRingCat.{u}) (E : Type u) (x : E) :
    (toPolynomial A E).right (generator A x) = MvPolynomial.X x := by
  have h := ((CommRingCat.Under.FreeAlgebra.adjunction A).homEquiv E
    (polynomial A E)).apply_symm_apply (polynomialGenerator A E)
  have hc : ((CommRingCat.Under.FreeAlgebra.adjunction A).homEquiv E
      (polynomial A E)).symm (polynomialGenerator A E) = toPolynomial A E := by
    change ((CommRingCat.adj.comp (Under.costarAdjForget A)).homEquiv E
      (polynomial A E)).symm (polynomialGenerator A E) = _
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [hc, Adjunction.homEquiv_unit] at h
  exact congrArg (fun f => f x) h

omit [Fact p.Prime] in
@[local simp] private theorem mixed_generator {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) (x : E) :
    (freeAlgebraHom α φ).right (generator A x) = generator A' (φ x) := by
  change (fromPolynomial A' F).right
    ((mvPolynomialRingHom α.hom φ) ((toPolynomial A E).right (generator A x))) = _
  rw [comparison_generator]
  change MvPolynomial.eval₂Hom _ _
    (MvPolynomial.rename φ (MvPolynomial.map α.hom (MvPolynomial.X x))) = _
  simp

omit [Fact p.Prime] in
@[local simp] private theorem mapped_generator (A : CommRingCat.{u}) {E F : Type u}
    (f : E ⟶ F) (x : E) :
    ((CommRingCat.Under.FreeAlgebra.functor A).map f).right (generator A x) =
      generator A (f x) := by
  exact (congrArg (fun k => k x)
    ((CommRingCat.Under.FreeAlgebra.adjunction A).unit.naturality f)).symm

omit [Fact p.Prime] in
@[local simp] private theorem counit_generator (A : CommRingCat.{u}) (B : Under A) (x : (carrier A).obj B) :
    ((counit A).app B).right (generator A x) = x := by
  exact congrArg (fun k => k x)
    ((CommRingCat.Under.FreeAlgebra.adjunction A).right_triangle_components B)

variable {A : CommRingCat.{u}} (hp : (p : A) = 0)

/-- Insert Frobenius after duplicating the selected free-algebra factor. At the
outermost position the generator formula is `[x] ↦ [[x]^p]`; at earlier positions
we apply the coefficient-changing free-algebra map to the preceding component. -/
private def component (B : Under A) : (n : ℕ) → (i : Fin (n + 1)) →
    (Endofunctor.iterate (functor A) (n + 1)).obj B ⟶
      (Under.map (hom p hp)).obj ((Endofunctor.iterate (functor A) (n + 2)).obj B)
  | 0, _ => freeAlgebraHom (hom p hp) (fun x : B.right => generator A x ^ p)
  | n + 1, i => Fin.lastCases
      (freeAlgebraHom (hom p hp)
        (fun x : ((Endofunctor.iterate (functor A) (n + 1)).obj B).right =>
          generator A x ^ p))
      (fun j => freeAlgebraHom (hom p hp) ((carrier A).map (component B n j))) i

-- Generator formulas reduce all homotopy identities to ring maps preserving powers.
private theorem c_last (B : Under A) (n : ℕ)
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) n).obj B)) :
    (component p hp B n (Fin.last n)).right (generator A x) =
      generator A (generator A x ^ p) := by
  cases n with
  | zero => exact mixed_generator _ _ x
  | succ n =>
    simp only [component, Fin.lastCases_last]
    exact mixed_generator _ _ x

private theorem c_cast (B : Under A) (n : ℕ) (i : Fin (n + 1))
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) (n + 1)).obj B)) :
    (component p hp B (n + 1) i.castSucc).right (generator A x) =
      generator A ((component p hp B n i).right x) := by
  simp only [component, Fin.lastCases_castSucc]
  exact mixed_generator _ _ x

omit [Fact p.Prime] in
private theorem f_last (B : Under A) (n : ℕ)
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) (n + 1)).obj B)) :
    ((face A n (Fin.last (n + 1))).app B).right (generator A x) = x := by
  cases n with
  | zero => change ((counit A).app ((functor A).obj B)).right (generator A x) = x
            exact counit_generator _ _ _
  | succ n =>
    change ((IteratedEndofunctor.face (counit A) (n + 1) (Fin.last (n + 2))).app B).right
      (generator A x) = x
    rw [IteratedEndofunctor.face.succ_last]
    change ((counit A).app ((Endofunctor.iterate (functor A) (n + 2)).obj B)).right
      (generator A x) = x
    exact counit_generator _ _ _

omit [Fact p.Prime] in
private theorem f_cast (B : Under A) (n : ℕ) (i : Fin (n + 2))
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) (n + 2)).obj B)) :
    ((face A (n + 1) i.castSucc).app B).right (generator A x) =
      generator A (((face A n i).app B).right x) := by
  change ((IteratedEndofunctor.face (counit A) (n + 1) i.castSucc).app B).right
    (generator A x) = _
  rw [IteratedEndofunctor.face.succ_castSucc]
  change ((CommRingCat.Under.FreeAlgebra.functor A).map
    ((carrier A).map ((face A n i).app B))).right (generator A x) = _
  exact mapped_generator _ _ _

omit [Fact p.Prime] in
private theorem f_zero (B : Under A) (x : (carrier A).obj ((functor A).obj B)) :
    ((face A 0 0).app B).right (generator A x) =
      generator A (((counit A).app B).right x) := by
  change ((CommRingCat.Under.FreeAlgebra.functor A).map
    ((carrier A).map ((counit A).app B))).right (generator A x) = _
  exact mapped_generator _ _ _

omit [Fact p.Prime] in
private theorem s_last (B : Under A) (n : ℕ)
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) n).obj B)) :
    ((degeneracy A n (Fin.last n)).app B).right (generator A x) =
      generator A (generator A x) := by
  cases n with
  | zero => exact mapped_generator _ _ _
  | succ n =>
    change ((IteratedEndofunctor.degeneracy (comultiplication A) (n + 1) (Fin.last (n + 1))).app B).right
      (generator A x) = _
    rw [IteratedEndofunctor.degeneracy.succ_last]
    change ((comultiplication A).app ((Endofunctor.iterate (functor A) (n + 1)).obj B)).right
      (generator A x) = _
    exact mapped_generator _ _ _

omit [Fact p.Prime] in
private theorem s_cast (B : Under A) (n : ℕ) (i : Fin (n + 1))
    (x : (carrier A).obj ((Endofunctor.iterate (functor A) (n + 1)).obj B)) :
    ((degeneracy A (n + 1) i.castSucc).app B).right (generator A x) =
      generator A (((degeneracy A n i).app B).right x) := by
  change ((IteratedEndofunctor.degeneracy (comultiplication A) (n + 1) i.castSucc).app B).right
    (generator A x) = _
  rw [IteratedEndofunctor.degeneracy.succ_castSucc]
  change ((CommRingCat.Under.FreeAlgebra.functor A).map
    ((carrier A).map ((degeneracy A n i).app B))).right (generator A x) = _
  exact mapped_generator _ _ _

omit [Fact p.Prime] in
private theorem resolution_face (B : Under A) {n : ℕ} (i : Fin (n + 2)) :
    ((evaluation A).obj B).left.δ i = (face A n i).app B := by
  change ((comonad A).simplicialResolution.δ i).app B = _
  rw [Comonad.simplicialResolution.face]

omit [Fact p.Prime] in
private theorem resolution_degeneracy (B : Under A) {n : ℕ} (i : Fin (n + 1)) :
    ((evaluation A).obj B).left.σ i = (degeneracy A n i).app B := by
  change ((comonad A).simplicialResolution.σ i).app B = _
  rw [Comonad.simplicialResolution.degeneracy]


omit [Fact p.Prime] in
private theorem under_comp_apply {R : CommRingCat.{u}} {B C D : Under R}
    (f : B ⟶ C) (g : C ⟶ D) (x : B.right) :
    (f ≫ g).right x = g.right (f.right x) := rfl

omit [Fact p.Prime] in
private theorem restrict_apply {R S : CommRingCat.{u}} (α : R ⟶ S) {B C : Under S}
    (f : B ⟶ C) (x : B.right) :
    ((Under.map α).map f).right x = f.right x := rfl



omit [Fact p.Prime] in
private theorem through {α β γ : Type*} {f : α → β} {g : β → γ}
    {x : α} {y : β} {z : γ} (h : f x = y) (h' : g y = z) : g (f x) = z :=
  (congrArg g h).trans h'

omit [Fact p.Prime] in
private theorem morphism_pow {R S : CommRingCat.{u}} (f : R ⟶ S)
    {x : R} {y : S} (h : f x = y) (k : ℕ) : f (x ^ k) = y ^ k :=
  (map_pow f.hom x k).trans (congrArg (fun z => z ^ k) h)

private theorem last_endpoint (B : Under A) (n : ℕ) :
    component p hp B n (Fin.last n) ≫
        (Under.map (hom p hp)).map ((face A n (Fin.last (n + 1))).app B) =
      underHom p hp ((Endofunctor.iterate
        (functor A) (n + 1)).obj B) := by
  apply ext_free
  intro x
  change ((face A n (Fin.last (n + 1))).app B).right
    ((component p hp B n (Fin.last n)).right (generator A x)) = generator A x ^ p
  exact (congrArg (((face A n (Fin.last (n + 1))).app B).right)
    (c_last p hp B n x)).trans (f_last B n (generator A x ^ p))

private theorem first_endpoint (B : Under A) (n : ℕ) :
    component p hp B n 0 ≫
        (Under.map (hom p hp)).map ((face A n 0).app B) =
      iterateHom (hom p hp) (homResolved p hp B) (w p hp B) (n + 1) := by
  induction n with
  | zero =>
    apply ext_free
    intro x
    change ((face A 0 0).app B).right
      ((component p hp B 0 (Fin.last 0)).right (generator A x)) =
      (freeAlgebraHom (hom p hp) ((carrier A).map (underHom p hp B))).right (generator A x)
    calc
      _ = ((face A 0 0).app B).right (generator A (generator A x ^ p)) :=
        congrArg (((face A 0 0).app B).right) (c_last p hp B 0 x)
      _ = generator A (((counit A).app B).right (generator A x ^ p)) :=
        f_zero B _
      _ = generator A ((((counit A).app B).right (generator A x)) ^ p) :=
        congrArg (generator A) (map_pow ((counit A).app B).right.hom _ p)
      _ = generator A (x ^ p) :=
        congrArg (fun y => generator A (y ^ p)) (counit_generator A B x)
      _ = _ := (mixed_generator (hom p hp) ((carrier A).map (underHom p hp B)) x).symm
  | succ n ih =>
    apply ext_free
    intro x
    have h := congrArg (fun f => f.right x) ih
    simp only [under_comp_apply, restrict_apply] at h
    change ((face A (n + 1) (0 : Fin (n + 2)).castSucc).app B).right
        ((component p hp B (n + 1) (0 : Fin (n + 1)).castSucc).right (generator A x)) =
      (freeAlgebraHom (hom p hp)
        ((carrier A).map (iterateHom (hom p hp) (homResolved p hp B) (w p hp B)
          (n + 1)))).right (generator A x)
    calc
      _ = ((face A (n + 1) (0 : Fin (n + 2)).castSucc).app B).right
          (generator A ((component p hp B n 0).right x)) :=
        congrArg (((face A (n + 1) (0 : Fin (n + 2)).castSucc).app B).right)
          (c_cast p hp B n 0 x)
      _ = generator A (((face A n 0).app B).right ((component p hp B n 0).right x)) :=
        f_cast B n 0 _
      _ = generator A ((iterateHom (hom p hp) (homResolved p hp B) (w p hp B)
          (n + 1)).right x) := congrArg (generator A) h
      _ = _ := (mixed_generator (hom p hp) _ x).symm


set_option maxHeartbeats 1600000 in
private theorem face_before (B : Under A) (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    component p hp B (n + 1) j.succ ≫
        (Under.map (hom p hp)).map ((face A (n + 1) i.castSucc).app B) =
      (face A n i).app B ≫ component p hp B n j := by
  induction n with
  | zero =>
    fin_cases i <;> fin_cases j
    · apply ext_free
      intro x
      simp only [under_comp_apply, restrict_apply]
      exact ((through (c_last p hp B 1 x) (f_cast B 0 0 _)).trans
        (congrArg (generator A)
          (morphism_pow ((face A 0 0).app B).right (f_zero B x) p))).trans
        (through (f_zero B x) (c_last p hp B 0 _)).symm
    · change (1 : ℕ) ≤ 0 at hij
      omega
  | succ n ih =>
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last =>
        change n + 2 ≤ n + 1 at hij
        omega
      | cast i =>
        apply ext_free
        intro x
        simp only [under_comp_apply, restrict_apply]
        exact ((through (c_last p hp B (n + 2) x) (f_cast B (n + 1) i.castSucc _)).trans
          (congrArg (generator A)
            (morphism_pow ((face A (n + 1) i.castSucc).app B).right
              (f_cast B n i x) p))).trans
          (through (f_cast B n i x) (c_last p hp B (n + 1) _)).symm
    | cast j =>
      cases i using Fin.lastCases with
      | last =>
        have := j.isLt
        change n + 2 ≤ j.val at hij
        omega
      | cast i =>
        apply ext_free
        intro x
        have h := congrArg (fun f => f.right x) (ih i j hij)
        simp only [under_comp_apply, restrict_apply] at h ⊢
        exact (through (c_cast p hp B (n + 1) j.succ x)
          (f_cast B (n + 1) i.castSucc _)).trans
          ((congrArg (generator A) h).trans
            (through (f_cast B n i x) (c_cast p hp B n j _)).symm)

set_option maxHeartbeats 1600000 in
private theorem face_adjacent (B : Under A) (n : ℕ) (j : Fin (n + 1)) :
    component p hp B (n + 1) j.succ ≫
        (Under.map (hom p hp)).map ((face A (n + 1) j.castSucc.succ).app B) =
      component p hp B (n + 1) j.castSucc ≫
        (Under.map (hom p hp)).map ((face A (n + 1) j.castSucc.succ).app B) := by
  induction n with
  | zero =>
    fin_cases j
    apply ext_free
    intro x
    have h := congrArg (fun f => f.right x) (last_endpoint p hp B 0)
    simp only [under_comp_apply, restrict_apply] at h ⊢
    exact ((through (c_last p hp B 1 x) (f_cast B 0 (Fin.last 1) _)).trans
      (congrArg (generator A)
        (morphism_pow ((face A 0 (Fin.last 1)).app B).right (f_last B 0 x) p))).trans
      ((congrArg (generator A) h.symm).trans
        (through (c_cast p hp B 0 (Fin.last 0) x)
          (f_cast B 0 (Fin.last 1) _)).symm)
  | succ n ih =>
    cases j using Fin.lastCases with
    | last =>
      apply ext_free
      intro x
      have h := congrArg (fun f => f.right x) (last_endpoint p hp B (n + 1))
      simp only [under_comp_apply, restrict_apply] at h ⊢
      exact ((through (c_last p hp B (n + 2) x)
        (f_cast B (n + 1) (Fin.last (n + 2)) _)).trans
        (congrArg (generator A)
          (morphism_pow ((face A (n + 1) (Fin.last (n + 2))).app B).right
            (f_last B (n + 1) x) p))).trans
        ((congrArg (generator A) h.symm).trans
          (through (c_cast p hp B (n + 1) (Fin.last (n + 1)) x)
            (f_cast B (n + 1) (Fin.last (n + 2)) _)).symm)
    | cast j =>
      apply ext_free
      intro x
      have h := congrArg (fun f => f.right x) (ih j)
      simp only [under_comp_apply, restrict_apply] at h ⊢
      exact (through (c_cast p hp B (n + 1) j.succ x)
        (f_cast B (n + 1) j.castSucc.succ _)).trans
        ((congrArg (generator A) h).trans
          (through (c_cast p hp B (n + 1) j.castSucc x)
            (f_cast B (n + 1) j.castSucc.succ _)).symm)

set_option maxHeartbeats 1600000 in
private theorem face_after (B : Under A) (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) :
    component p hp B (n + 1) j.castSucc ≫
        (Under.map (hom p hp)).map ((face A (n + 1) i.succ).app B) =
      (face A n i).app B ≫ component p hp B n j := by
  induction n with
  | zero =>
    fin_cases i <;> fin_cases j
    · change (0 : ℕ) < 0 at hji
      omega
    · apply ext_free
      intro x
      simp only [under_comp_apply, restrict_apply]
      exact (through (c_cast p hp B 0 0 x) (f_last B 1 _)).trans
        (congrArg ((component p hp B 0 0).right) (f_last B 0 x)).symm
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      apply ext_free
      intro x
      simp only [under_comp_apply, restrict_apply]
      exact (through (c_cast p hp B (n + 1) j x) (f_last B (n + 2) _)).trans
        (congrArg ((component p hp B (n + 1) j).right) (f_last B (n + 1) x)).symm
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have := i.isLt
        change n + 1 < i.val at hji
        omega
      | cast j =>
        apply ext_free
        intro x
        have h := congrArg (fun f => f.right x) (ih i j hji)
        simp only [under_comp_apply, restrict_apply] at h ⊢
        exact (through (c_cast p hp B (n + 1) j.castSucc x)
          (f_cast B (n + 1) i.succ _)).trans
          ((congrArg (generator A) h).trans
            (through (f_cast B n i x) (c_cast p hp B n j _)).symm)

set_option maxHeartbeats 1600000 in
private theorem degeneracy_before (B : Under A) (n : ℕ)
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    component p hp B n j ≫
        (Under.map (hom p hp)).map ((degeneracy A (n + 1) i.castSucc).app B) =
      (degeneracy A n i).app B ≫ component p hp B (n + 1) j.succ := by
  induction n with
  | zero =>
    fin_cases i <;> fin_cases j
    apply ext_free
    intro x
    simp only [under_comp_apply, restrict_apply]
    exact ((through (c_last p hp B 0 x) (s_cast B 0 0 _)).trans
      (congrArg (generator A)
        (morphism_pow ((degeneracy A 0 0).app B).right (s_last B 0 x) p))).trans
      (through (s_last B 0 x) (c_last p hp B 1 _)).symm
  | succ n ih =>
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last =>
        apply ext_free
        intro x
        simp only [under_comp_apply, restrict_apply]
        exact ((through (c_last p hp B (n + 1) x)
          (s_cast B (n + 1) (Fin.last (n + 1)) _)).trans
          (congrArg (generator A)
            (morphism_pow ((degeneracy A (n + 1) (Fin.last (n + 1))).app B).right
              (s_last B (n + 1) x) p))).trans
          (through (s_last B (n + 1) x) (c_last p hp B (n + 2) _)).symm
      | cast i =>
        apply ext_free
        intro x
        simp only [under_comp_apply, restrict_apply]
        exact ((through (c_last p hp B (n + 1) x) (s_cast B (n + 1) i.castSucc _)).trans
          (congrArg (generator A)
            (morphism_pow ((degeneracy A (n + 1) i.castSucc).app B).right
              (s_cast B n i x) p))).trans
          (through (s_cast B n i x) (c_last p hp B (n + 2) _)).symm
    | cast j =>
      cases i using Fin.lastCases with
      | last =>
        have := j.isLt
        change n + 1 ≤ j.val at hij
        omega
      | cast i =>
        apply ext_free
        intro x
        have h := congrArg (fun f => f.right x) (ih i j hij)
        simp only [under_comp_apply, restrict_apply] at h ⊢
        exact (through (c_cast p hp B n j x) (s_cast B (n + 1) i.castSucc _)).trans
          ((congrArg (generator A) h).trans
            (through (s_cast B n i x) (c_cast p hp B (n + 1) j.succ _)).symm)

set_option maxHeartbeats 1600000 in
private theorem degeneracy_after (B : Under A) (n : ℕ)
    (i j : Fin (n + 1)) (hji : j ≤ i) :
    component p hp B n j ≫
        (Under.map (hom p hp)).map ((degeneracy A (n + 1) i.succ).app B) =
      (degeneracy A n i).app B ≫ component p hp B (n + 1) j.castSucc := by
  induction n with
  | zero =>
    fin_cases i <;> fin_cases j
    apply ext_free
    intro x
    simp only [under_comp_apply, restrict_apply]
    exact (through (c_last p hp B 0 x) (s_last B 1 _)).trans
      ((through (s_last B 0 x) (c_cast p hp B 0 (Fin.last 0) _)).trans
        (congrArg (generator A) (c_last p hp B 0 x))).symm
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        apply ext_free
        intro x
        simp only [under_comp_apply, restrict_apply]
        exact (through (c_last p hp B (n + 1) x) (s_last B (n + 2) _)).trans
          ((through (s_last B (n + 1) x) (c_cast p hp B (n + 1) (Fin.last (n + 1)) _)).trans
            (congrArg (generator A) (c_last p hp B (n + 1) x))).symm
      | cast j =>
        apply ext_free
        intro x
        simp only [under_comp_apply, restrict_apply]
        exact (through (c_cast p hp B n j x) (s_last B (n + 2) _)).trans
          ((through (s_last B (n + 1) x) (c_cast p hp B (n + 1) j.castSucc _)).trans
            (congrArg (generator A) (c_cast p hp B n j x))).symm
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have := i.isLt
        change n + 1 ≤ i.val at hji
        omega
      | cast j =>
        apply ext_free
        intro x
        have h := congrArg (fun f => f.right x) (ih i j hji)
        simp only [under_comp_apply, restrict_apply] at h ⊢
        exact (through (c_cast p hp B n j x) (s_cast B (n + 1) i.succ _)).trans
          ((congrArg (generator A) h).trans
            (through (s_cast B n i x) (c_cast p hp B (n + 1) j.castSucc _)).symm)

set_option maxHeartbeats 1600000 in
/-- The explicit before-after homotopy, with the endpoint convention of Mathlib. -/
private def explicitHomotopy (B : Under A) :
    SimplicialObject.Homotopy (degreewise p hp B) (functoriality p hp B) where
  h i := component p hp B _ i
  h_zero_comp_δ_zero n := by
    change component p hp B n 0 ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.δ 0) = _
    rw [resolution_face]
    exact first_endpoint p hp B n
  h_last_comp_δ_last n := by
    change component p hp B n (Fin.last n) ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.δ (Fin.last (n + 1))) = _
    rw [resolution_face]
    exact last_endpoint p hp B n
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change component p hp B _ j.succ ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.δ i.castSucc) =
        ((evaluation A).obj B).left.δ i ≫ component p hp B _ j
    rw [resolution_face, resolution_face]
    exact face_before p hp B _ i j hij
  h_succ_comp_δ_castSucc_succ j := by
    change component p hp B _ j.succ ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.δ j.castSucc.succ) =
        component p hp B _ j.castSucc ≫ (Under.map (hom p hp)).map
          (((evaluation A).obj B).left.δ j.castSucc.succ)
    rw [resolution_face]
    exact face_adjacent p hp B _ j
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change component p hp B _ j.castSucc ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.δ i.succ) =
        ((evaluation A).obj B).left.δ i ≫ component p hp B _ j
    rw [resolution_face, resolution_face]
    exact face_after p hp B _ i j hji
  h_comp_σ_castSucc_of_le i j hij := by
    change component p hp B _ j ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.σ i.castSucc) =
        ((evaluation A).obj B).left.σ i ≫ component p hp B _ j.succ
    rw [resolution_degeneracy, resolution_degeneracy]
    exact degeneracy_before p hp B _ i j hij
  h_comp_σ_succ_of_lt i j hji := by
    change component p hp B _ j ≫ (Under.map (hom p hp)).map
      (((evaluation A).obj B).left.σ i.succ) =
        ((evaluation A).obj B).left.σ i ≫ component p hp B _ j.castSucc
    rw [resolution_degeneracy, resolution_degeneracy]
    exact degeneracy_after p hp B _ i j hji

end HomotopyProof

/-- For a prime vanishing in the base ring, the standard-resolution map induced by the
Frobenius square is simplicially homotopic to Frobenius on each resolution term. -/
theorem functoriality_homotopic_degreewise
    (p : ℕ) [Fact p.Prime] {A : CommRingCat.{u}} (hp : (p : A) = 0) (B : Under A) :
    SimplicialObject.Homotopic (functoriality p hp B) (degreewise p hp B) := by
  exact (SimplicialObject.Homotopic.of_homotopy (explicitHomotopy p hp B)).symm

end Frobenius

end CategoryTheory.CommRingCat.Under.PolynomialResolution
