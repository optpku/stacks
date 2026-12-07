module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.CommSq

/-!
# Functoriality of standard polynomial resolutions

A commutative square of rings induces a map between their standard polynomial resolutions,
with the target restricted along the coefficient map. Its components are recursively defined
maps of iterated free algebras.
-/

@[expose] public section

open CommRingCat.Under.FreeAlgebra
open CategoryTheory
open Opposite
open Under

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

/-- The standard resolution of `B` over `A`, viewed as a simplicial object of commutative rings. -/
abbrev standardSimplicial (A : CommRingCat.{u}) (B : Under A) :
    SimplicialObject CommRingCat.{u} :=
  ((evaluation A).obj B).left ⋙ Under.forget A

/-- Degree `n` of `standardSimplicial` is the underlying ring of the corresponding standard term. -/
theorem standardSimplicial_obj (A : CommRingCat.{u}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (standardSimplicial A B).obj n =
      (((evaluation A).obj B).left.obj n).right := rfl

/-- The polynomial ring map induced by a coefficient homomorphism and a variable map. -/
def mvPolynomialRingHom {R S : Type u} [CommRing R] [CommRing S] {E F : Type u}
    (α : R →+* S) (φ : E → F) :
    MvPolynomial E R →+* MvPolynomial F S :=
  (AlgHom.toRingHom
      (MvPolynomial.rename φ : MvPolynomial E S →ₐ[S] MvPolynomial F S)).comp
    (MvPolynomial.map α)

/-- Unfolding of `mvPolynomialRingHom` as coefficient change followed by renaming. -/
theorem mvPolynomialRingHom_eq {R S : Type u} [CommRing R] [CommRing S] {E F : Type u}
    (α : R →+* S) (φ : E → F) :
    mvPolynomialRingHom α φ =
      (AlgHom.toRingHom
          (MvPolynomial.rename φ : MvPolynomial E S →ₐ[S] MvPolynomial F S)).comp
        (MvPolynomial.map α) := rfl

/-- The polynomial coefficient-and-rename map preserves structure maps after restriction along
the coefficient homomorphism. -/
theorem mvPolynomialHom_w {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    (polynomial A E).hom ≫ CommRingCat.ofHom (mvPolynomialRingHom α.hom φ) =
      ((Under.map α).obj (polynomial A' F)).hom := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.rename φ (MvPolynomial.map α.hom (MvPolynomial.C x)) =
    MvPolynomial.C (α.hom x)
  simp

/-- The map of polynomial algebras over a coefficient homomorphism, as a morphism in `Under A`. -/
def mvPolynomialHom {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    polynomial A E ⟶ (Under.map α).obj (polynomial A' F) :=
  Under.homMk (CommRingCat.ofHom (mvPolynomialRingHom α.hom φ)) (mvPolynomialHom_w α φ)

/-- The underlying ring map of `mvPolynomialHom` is `mvPolynomialRingHom`. -/
theorem mvPolynomialHom_right {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    (mvPolynomialHom α φ).right = CommRingCat.ofHom (mvPolynomialRingHom α.hom φ) := rfl

/-- The map of categorical free algebras induced by a coefficient map and a variable map. -/
def freeAlgebraRightHom {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    (algebraic A E).right ⟶ (algebraic A' F).right :=
  (toPolynomial A E).right ≫
    CommRingCat.ofHom (mvPolynomialRingHom α.hom φ) ≫
    (fromPolynomial A' F).right

/-- Unfolding of `freeAlgebraRightHom` through the polynomial model. -/
theorem freeAlgebraRightHom_eq {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    freeAlgebraRightHom α φ =
      (toPolynomial A E).right ≫
        CommRingCat.ofHom (mvPolynomialRingHom α.hom φ) ≫
        (fromPolynomial A' F).right := rfl

/-- The free-algebra map over a coefficient homomorphism, as a morphism in `Under A`. -/
def freeAlgebraHom {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    algebraic A E ⟶ (Under.map α).obj (algebraic A' F) :=
  toPolynomial A E ≫ mvPolynomialHom α φ ≫ (Under.map α).map (fromPolynomial A' F)

/-- The underlying ring map of `freeAlgebraHom` is `freeAlgebraRightHom`. -/
theorem freeAlgebraHom_right {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) :
    (freeAlgebraHom α φ).right = freeAlgebraRightHom α φ := rfl

section

set_option backward.isDefEq.respectTransparency false

-- Use the free-algebra adjunction to check maps on their generators.
private theorem ext_free {A : CommRingCat.{u}} {E : Type u} {B : Under A}
    (f g : algebraic A E ⟶ B)
    (h : ∀ x, f.right (generator A x) = g.right (generator A x)) : f = g := by
  apply ((CommRingCat.Under.FreeAlgebra.adjunction A).homEquiv E B).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext x
  exact h x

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

private theorem mapped_generator (A : CommRingCat.{u}) {E F : Type u}
    (f : E ⟶ F) (x : E) :
    ((CommRingCat.Under.FreeAlgebra.functor A).map f).right (generator A x) =
      generator A (f x) := by
  exact (congrArg (fun k => k x)
    ((CommRingCat.Under.FreeAlgebra.adjunction A).unit.naturality f)).symm

private theorem mixed_generator {A A' : CommRingCat.{u}} {E F : Type u}
    (α : A ⟶ A') (φ : E → F) (x : E) :
    (freeAlgebraHom α φ).right (generator A x) = generator A' (φ x) := by
  change (fromPolynomial A' F).right
    ((mvPolynomialRingHom α.hom φ) ((toPolynomial A E).right (generator A x))) = _
  rw [comparison_generator]
  change MvPolynomial.eval₂Hom _ _
    (MvPolynomial.rename φ (MvPolynomial.map α.hom (MvPolynomial.X x))) = _
  simp

private theorem counit_generator (A : CommRingCat.{u}) (B : Under A) (x : B.right) :
    ((counit A).app B).right (generator A x) = x := by
  exact congrArg (fun k => k x)
    ((CommRingCat.Under.FreeAlgebra.adjunction A).right_triangle_components B)

private theorem comultiplication_generator (A : CommRingCat.{u}) (B : Under A)
    (x : B.right) :
    ((comultiplication A).app B).right (generator A x) =
      generator A (generator A x) := by
  exact mapped_generator A _ x

set_option maxHeartbeats 1600000 in
private theorem mixed_counit {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (f : B ⟶ (Under.map α).obj B') :
    freeAlgebraHom α ((carrier A).map f) ≫ (Under.map α).map ((counit A').app B') =
      (counit A).app B ≫ f := by
  apply ext_free
  intro x
  change ((counit A').app B').right
      ((freeAlgebraHom α ((carrier A).map f)).right (generator A x)) =
    f.right (((counit A).app B).right (generator A x))
  erw [mixed_generator, counit_generator, counit_generator]
  rfl

private theorem mixed_comultiplication {A A' : CommRingCat.{u}}
    {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (f : B ⟶ (Under.map α).obj B') :
    (comultiplication A).app B ≫
        freeAlgebraHom α ((carrier A).map (freeAlgebraHom α ((carrier A).map f))) =
      freeAlgebraHom α ((carrier A).map f) ≫
        (Under.map α).map ((comultiplication A').app B') := by
  apply ext_free
  intro x
  change (freeAlgebraHom α ((carrier A).map
      (freeAlgebraHom α ((carrier A).map f)))).right
      (((comultiplication A).app B).right (generator A x)) =
    ((comultiplication A').app B').right
      ((freeAlgebraHom α ((carrier A).map f)).right (generator A x))
  erw [comultiplication_generator, mixed_generator, mixed_generator,
    comultiplication_generator]
  rfl

private theorem mixed_square {A A' : CommRingCat.{u}}
    {B C : Under A} {B' C' : Under A'}
    (α : A ⟶ A') (f : B ⟶ C) (g : B' ⟶ C')
    (b : B ⟶ (Under.map α).obj B') (c : C ⟶ (Under.map α).obj C')
    (h : f ≫ c = b ≫ (Under.map α).map g) :
    (functor A).map f ≫ freeAlgebraHom α ((carrier A).map c) =
      freeAlgebraHom α ((carrier A).map b) ≫ (Under.map α).map ((functor A').map g) := by
  apply ext_free
  intro x
  change (freeAlgebraHom α ((carrier A).map c)).right
      (((CommRingCat.Under.FreeAlgebra.functor A).map ((carrier A).map f)).right
        (generator A x)) =
    ((CommRingCat.Under.FreeAlgebra.functor A').map ((carrier A').map g)).right
      ((freeAlgebraHom α ((carrier A).map b)).right (generator A x))
  erw [mapped_generator, mixed_generator, mixed_generator, mapped_generator]
  exact congrArg (generator A') (congrArg (fun k => k.right x) h)

/-- The ring map of iterated polynomial-algebra resolutions induced by a map of under-objects
changing both the base ring and the resolved algebra. -/
def iterateRightHom {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right) :
    (n : ℕ) →
      ((Endofunctor.iterate (functor A) n).obj B).right ⟶
        ((Endofunctor.iterate (functor A') n).obj B').right
  | 0 => β
  | n + 1 =>
      freeAlgebraRightHom α
        ((forget CommRingCat).map (iterateRightHom α β n))

/-- The zeroth iterate ring map is the given map of resolved algebras. -/
theorem iterateRightHom_zero {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right) :
    iterateRightHom α β 0 = β := rfl

/-- The successor iterate ring map applies `freeAlgebraRightHom` to the previous iterate. -/
theorem iterateRightHom_succ {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right) (n : ℕ) :
    iterateRightHom α β (n + 1) =
      freeAlgebraRightHom α
        ((forget CommRingCat).map (iterateRightHom α β n)) := rfl

/-- The iterated polynomial-algebra map over a commutative square, as a morphism in `Under A`. -/
def iterateHom {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) :
    (n : ℕ) →
      (Endofunctor.iterate (functor A) n).obj B ⟶
        (Under.map α).obj ((Endofunctor.iterate (functor A') n).obj B')
  | 0 => Under.homMk β h_comm.symm
  | n + 1 =>
      freeAlgebraHom α ((carrier A).map (iterateHom α β h_comm n))

/-- The zeroth iterate in `Under A` is the given algebra map, using the commutative square. -/
theorem iterateHom_zero {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) :
    iterateHom α β h_comm 0 = Under.homMk β h_comm.symm := rfl

/-- The successor iterate in `Under A` applies `freeAlgebraHom` to the previous iterate. -/
theorem iterateHom_succ {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) (n : ℕ) :
    iterateHom α β h_comm (n + 1) =
      freeAlgebraHom α ((carrier A).map (iterateHom α β h_comm n)) := rfl

/-- The underlying ring map of `iterateHom` is `iterateRightHom`. -/
theorem iterateHom_right {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) (n : ℕ) :
    (iterateHom α β h_comm n).right = iterateRightHom α β n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change freeAlgebraRightHom α
        ((forget CommRingCat).map (iterateHom α β h_comm n).right) = _
      rw [ih]
      rfl

-- Compatibility with the counit and comultiplication extends to every generator word.
set_option maxHeartbeats 1600000 in
private theorem iterate_face {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h : α ≫ B'.hom = B.hom ≫ β) (n : ℕ) (i : Fin (n + 2)) :
    (face A n i).app B ≫ iterateHom α β h (n + 1) =
      iterateHom α β h (n + 2) ≫ (Under.map α).map ((face A' n i).app B') := by
  change (IteratedEndofunctor.face (counit A) n i).app B ≫ _ =
    _ ≫ (Under.map α).map ((IteratedEndofunctor.face (counit A') n i).app B')
  induction n with
  | zero =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        change (((counit A).app ((functor A).obj B)) ≫ 𝟙 _) ≫ _ =
          _ ≫ (Under.map α).map (((counit A').app ((functor A').obj B')) ≫ 𝟙 _)
        simp only [Category.comp_id]
        erw [mixed_counit α (iterateHom α β h 1)]
        rfl
      · simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc]
        change ((functor A).map ((counit A).app B) ≫ 𝟙 _) ≫ _ =
          _ ≫ (Under.map α).map ((functor A').map ((counit A').app B') ≫ 𝟙 _)
        simp only [Category.comp_id]
        erw [mixed_square α ((counit A).app B) ((counit A').app B')
          (iterateHom α β h 1) (iterateHom α β h 0)
          (mixed_counit α (iterateHom α β h 0)).symm]
        rfl
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        change (((counit A).app ((Endofunctor.iterate (functor A) (n + 2)).obj B)) ≫
            𝟙 _) ≫ _ =
          _ ≫ (Under.map α).map
            (((counit A').app ((Endofunctor.iterate (functor A') (n + 2)).obj B')) ≫ 𝟙 _)
        simp only [Category.comp_id]
        erw [mixed_counit α (iterateHom α β h (n + 2))]
      · simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc]
        exact mixed_square α ((face A n j).app B) ((face A' n j).app B')
          (iterateHom α β h (n + 2)) (iterateHom α β h (n + 1)) (ih j)

set_option maxHeartbeats 1600000 in
private theorem iterate_degeneracy {A A' : CommRingCat.{u}}
    {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h : α ≫ B'.hom = B.hom ≫ β) (n : ℕ) (i : Fin (n + 1)) :
    (degeneracy A n i).app B ≫ iterateHom α β h (n + 2) =
      iterateHom α β h (n + 1) ≫ (Under.map α).map ((degeneracy A' n i).app B') := by
  change (IteratedEndofunctor.degeneracy (comultiplication A) n i).app B ≫ _ =
    _ ≫ (Under.map α).map
      ((IteratedEndofunctor.degeneracy (comultiplication A') n i).app B')
  induction n with
  | zero => exact mixed_comultiplication α (iterateHom α β h 0)
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [IteratedEndofunctor.degeneracy, Fin.lastCases_last]
        change (((comultiplication A).app
            ((Endofunctor.iterate (functor A) (n + 1)).obj B)) ≫ 𝟙 _) ≫ _ =
          _ ≫ (Under.map α).map (((comultiplication A').app
            ((Endofunctor.iterate (functor A') (n + 1)).obj B')) ≫ 𝟙 _)
        simp only [Category.comp_id]
        erw [mixed_comultiplication α (iterateHom α β h (n + 1))]
        rfl
      · simp only [IteratedEndofunctor.degeneracy, Fin.lastCases_castSucc]
        exact mixed_square α ((degeneracy A n j).app B) ((degeneracy A' n j).app B')
          (iterateHom α β h (n + 1)) (iterateHom α β h (n + 2)) (ih j)

set_option maxHeartbeats 1600000 in
private theorem iterate_evalCode {A A' : CommRingCat.{u}}
    {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h : α ≫ B'.hom = B.hom ≫ β) {m n : ℕ} (code : SimplexCategory.HomCode m n) :
    (EndofunctorResolution.simplicial.evalCode (counit A) (comultiplication A) code).app B ≫
        iterateHom α β h (m + 1) =
      iterateHom α β h (n + 1) ≫ (Under.map α).map
        ((EndofunctorResolution.simplicial.evalCode
          (counit A') (comultiplication A') code).app B') := by
  induction code with
  | id n =>
      change 𝟙 _ ≫ _ = _ ≫ (Under.map α).map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
  | face i code ih =>
      dsimp only [EndofunctorResolution.simplicial.evalCode, NatTrans.comp_app]
      erw [CategoryTheory.Functor.map_comp, Category.assoc, ih, ← Category.assoc,
        iterate_face, Category.assoc]
  | degeneracy i code ih =>
      dsimp only [EndofunctorResolution.simplicial.evalCode, NatTrans.comp_app]
      erw [CategoryTheory.Functor.map_comp, Category.assoc, iterate_degeneracy, ← Category.assoc, ih,
        Category.assoc]

/-- The map of standard resolutions, as simplicial objects of `Under A`, induced by a
commutative square of ring maps. -/
def functorialityMap {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) :
    ((evaluation A).obj B).left ⟶
      ((evaluation A').obj B').left ⋙ Under.map α where
  app n := iterateHom α β h_comm (n.unop.len + 1)
  naturality m n θ := by
    change (EndofunctorResolution.simplicial.map
        (counit A) (comultiplication A) θ).app B ≫ _ =
      _ ≫ (Under.map α).map
        ((EndofunctorResolution.simplicial.map
          (counit A') (comultiplication A') θ).app B')
    exact iterate_evalCode α β h_comm
      (SimplexCategory.HomCode.ofHom n.unop.len m.unop.len (SimplexCategory.canonicalHom θ))

/-- Components of `functorialityMap` are the corresponding iterate maps in `Under A`. -/
theorem functorialityMap_app {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) (n : SimplexCategoryᵒᵖ) :
    (functorialityMap α β h_comm).app n = iterateHom α β h_comm (n.unop.len + 1) := rfl

/-- Underlying ring components of `functorialityMap` are the corresponding iterate ring maps. -/
theorem functorialityMap_app_right {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) (n : SimplexCategoryᵒᵖ) :
    ((functorialityMap α β h_comm).app n).right =
      iterateRightHom α β (n.unop.len + 1) :=
  iterateHom_right α β h_comm (n.unop.len + 1)

/-- `functorialityMap` is compatible with the standard augmentations through the given algebra
map. -/
theorem functorialityMap_augmentation {A A' : CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (h_comm : α ≫ B'.hom = B.hom ≫ β) (n : SimplexCategoryᵒᵖ) :
    CommSq ((functorialityMap α β h_comm).app n) (((evaluation A).obj B).hom.app n)
      ((Under.map α).map (((evaluation A').obj B').hom.app n))
      (Under.homMk β h_comm.symm) := by
  constructor
  let θ := (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op
  change iterateHom α β h_comm (n.unop.len + 1) ≫ (Under.map α).map
      (((evaluation A').obj B').left.map θ ≫ (counit A').app B') =
    (((evaluation A).obj B).left.map θ ≫ (counit A).app B) ≫ iterateHom α β h_comm 0
  erw [CategoryTheory.Functor.map_comp, ← Category.assoc,
    ← (functorialityMap α β h_comm).naturality θ, Category.assoc]
  erw [mixed_counit α (iterateHom α β h_comm 0)]
  simp only [Category.assoc]
  rfl

end

end CategoryTheory.CommRingCat.Under.PolynomialResolution
