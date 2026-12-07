module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Relative tensor and internal-Hom adjunctions

This file packages internal Hom from an arbitrary bundled left or right differential graded
module.  It exposes concrete currying and uncurrying before forming the two adjunctions with the
relative tensor complex.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- Postcompose a homogeneous cochain by a morphism of target complexes. -/
def postcomp (M : CochainComplex (ModuleCat.{v} R) ℤ)
    {N N' : CochainComplex (ModuleCat.{v} R) ℤ} (g : N ⟶ N') (k : ℤ) :
    Cochain M N k →ₗ[R] Cochain M N' k where
  toFun := fun f ↦ f.comp (Cochain.ofHom g) (add_zero k)
  map_add' := by
    intro f f'
    ext p q hpq
    simp [Cochain.comp_v]
  map_smul' := by
    intro r f
    ext p q hpq
    simp [Cochain.comp_v]

/-- Postcomposition commutes with transport of the homogeneous degree. -/
private theorem postcomp_cast (M : CochainComplex (ModuleCat.{v} R) ℤ)
    {N N' : CochainComplex (ModuleCat.{v} R) ℤ} (g : N ⟶ N')
    {i j : ℤ} (h : i = j) (f : Cochain M N i) :
    postcomp M g j (cast (congrArg (fun n ↦ Cochain M N n) h) f) =
      cast (congrArg (fun n ↦ Cochain M N' n) h) (postcomp M g i f) := by
  cases h
  rfl

namespace OfLeft

/-- The graded pieces of a bundled left DG module agree with those of its underlying complex. -/
theorem source_X_eq (M : LeftDifferentialGradedModule.{u, v} A) :
    M.X = fun n ↦ M.toCochainComplex.X n := by
  rfl

/-- Transporting the differential of a bundled left DG module along `source_X_eq` gives its
underlying-complex differential. -/
theorem source_d_eq (M : LeftDifferentialGradedModule.{u, v} A) :
    Eq.rec (motive := fun X _ ↦ (n : ℤ) → X n →ₗ[R] X (n + 1))
      M.d (source_X_eq M) = underlyingDifferential M.toCochainComplex := by
  funext n
  change M.d n = _
  exact (congrArg (fun f => f.hom) (M.toCochainComplex_d n)).symm

/-- A bundled left DG module in the fixed-underlying fiber used by internal Hom. -/
def source (M : LeftDifferentialGradedModule.{u, v} A) :
    LeftDifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.toCochainComplex.X n) (underlyingDifferential M.toCochainComplex) where
  toLeftDifferentialGradedModule := M
  X_eq := source_X_eq M
  d_eq := source_d_eq M

/-- The right DG `A`-module `Hom•(M, N)` induced by a left DG `A`-module `M`. -/
def obj (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) : DifferentialGradedModule.{u, v} A :=
  (rightWithFixedUnderlying N (source M)).toRightDifferentialGradedModule

/-- Regard an element of `Hom•(M, N)` as a cochain of the same degree. -/
abbrev asCochain (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) {k : ℤ} (f : (obj M N).X k) :
    Cochain M.toCochainComplex N k :=
  f

/-- The induced right action on internal Hom is unsigned precomposition (Stacks 0FQ4). -/
@[simp]
theorem obj_smul_cochain (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (p i : ℤ)
    (f : (obj M N).X p) (a : A.X i) :
    (obj M N).smul p i f a =
      cast (congrArg (fun n ↦ Cochain M.toCochainComplex N n) (add_comm i p))
        ((actionCochain (source M) i a).comp f rfl) := by
  change cast _ ((CochainDGAlgebra.oppositeSign R i p) •
    ((CochainDGAlgebra.oppositeSign R i p) •
      (actionCochain (source M) i a).comp f rfl)) = _
  rw [CochainDGAlgebra.oppositeSign_smul_oppositeSign]
  rfl

/-- Postcomposition gives the action of internal Hom on a target-complex morphism. -/
def map (M : LeftDifferentialGradedModule.{u, v} A)
    {N N' : CochainComplex (ModuleCat.{v} R) ℤ} (g : N ⟶ N') :
    obj M N ⟶ obj M N' where
  hom k := postcomp M.toCochainComplex g k
  comm_d := by
    intro n f
    change (postcomp M.toCochainComplex g (n + 1))
        (moduleDifferential R M.toCochainComplex N n f) =
      moduleDifferential R M.toCochainComplex N' n
        ((postcomp M.toCochainComplex g n) f)
    change (moduleDifferential R M.toCochainComplex N n f).comp
        (Cochain.ofHom g) (add_zero (n + 1)) =
      moduleDifferential R M.toCochainComplex N' n
        (f.comp (Cochain.ofHom g) (add_zero n))
    rw [moduleDifferential_apply, moduleDifferential_apply, δ_comp_ofHom]
  comm_smul := by
    intro p i f a
    change postcomp M.toCochainComplex g (p + i)
        ((obj M N).smul p i f a) =
      (obj M N').smul p i (postcomp M.toCochainComplex g p f) a
    change postcomp M.toCochainComplex g (p + i)
        (cast (congrArg (fun n ↦ Cochain M.toCochainComplex N n) (add_comm i p))
          ((CochainDGAlgebra.oppositeSign R i p) •
            (((i * p).negOnePow : R) • (actionCochain (source M) i a).comp f rfl))) =
      cast (congrArg (fun n ↦ Cochain M.toCochainComplex N' n) (add_comm i p))
        ((CochainDGAlgebra.oppositeSign R i p) •
          (((i * p).negOnePow : R) • (actionCochain (source M) i a).comp
            (f.comp (Cochain.ofHom g) (add_zero p)) rfl))
    rw [postcomp_cast M.toCochainComplex g (add_comm i p)]
    apply congrArg
    change (((CochainDGAlgebra.oppositeSign R i p) •
        (((i * p).negOnePow : R) • (actionCochain (source M) i a).comp f rfl)).comp
          (Cochain.ofHom g) (add_zero (i + p))) = _
    simp only [Cochain.smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain]

/-- Fixed-source internal Hom from a left DG module, functorial in the target complex. -/
def functor (M : LeftDifferentialGradedModule.{u, v} A) :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ DifferentialGradedModule.{u, v} A where
  obj := obj M
  map := map M
  map_id := by
    intro X
    apply DifferentialGradedModule.hom_ext
    intro n f
    change postcomp M.toCochainComplex (𝟙 X) n f = f
    apply Cochain.ext
    intro p q hpq
    change (f.comp (Cochain.ofHom (𝟙 X)) (add_zero n)).v p q hpq = f.v p q hpq
    simp
  map_comp := by
    intro X Y Z f g
    apply DifferentialGradedModule.hom_ext
    intro n z
    change (z.comp (Cochain.ofHom (f ≫ g)) (add_zero n)) =
      (z.comp (Cochain.ofHom f) (add_zero n)).comp
        (Cochain.ofHom g) (add_zero n)
    rw [Cochain.ofHom_comp]
    exact (Cochain.comp_assoc_of_third_is_zero_cochain
      z (Cochain.ofHom f) (Cochain.ofHom g) (add_zero n)).symm

/-- Reorder the degrees used when currying a tensor-complex morphism. -/
theorem curryDegree (p q r : ℤ) (h : q + p = r) : p + q = r := by
  rw [add_comm p q, h]

/-- The degree-`p` cochain obtained by fixing an element of the right tensor factor. -/
def curryCochain (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M' M ⟶ N)
    (p : ℤ) (m : M'.X p) : Cochain M.toCochainComplex N p :=
  Cochain.mk fun q r h ↦ ModuleCat.ofHom <|
    ModuleCat.castLinearMap (congrArg N.X (curryDegree p q r h))
      ((f.f (p + q)).hom.comp (TensorProduct.tmulRight M' M m))

/-- Currying in one homogeneous degree is linear in the fixed tensor input. -/
def curryComponent (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M' M ⟶ N)
    (p : ℤ) : M'.X p →ₗ[R] (obj M N).X p where
  toFun := curryCochain M' M N f p
  map_add' := by
    intro x y
    apply Cochain.ext
    intro q r hqr
    obtain rfl : r = p + q := by omega
    ext z
    change M.X q at z
    change (f.f (p + q)).hom (TensorProduct.tmul M' M (x + y) z) =
      (f.f (p + q)).hom (TensorProduct.tmul M' M x z) +
        (f.f (p + q)).hom (TensorProduct.tmul M' M y z)
    exact ((f.f (p + q)).hom.comp (TensorProduct.tmulLeft M' M z)).map_add x y
  map_smul' := by
    intro r x
    apply Cochain.ext
    intro q t hqt
    obtain rfl : t = p + q := by omega
    ext z
    change M.X q at z
    change (f.f (p + q)).hom (TensorProduct.tmul M' M (r • x) z) =
      r • (f.f (p + q)).hom (TensorProduct.tmul M' M x z)
    exact ((f.f (p + q)).hom.comp (TensorProduct.tmulLeft M' M z)).map_smul r x

/-- Curry a map from a relative tensor complex into a right-DG-module morphism. -/
def curry (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M' M ⟶ N) :
    M' ⟶ obj M N where
  hom := curryComponent M' M N f
  comm_d := sorry
  comm_smul := sorry

/- The left-source counterpart of `OfRight.curry_apply` exposes the same
  pure-tensor computation without unfolding the cochain construction. -/
/-- Evaluation of left-source currying on homogeneous elements. -/
@[simp, stacks 0FQ4 "left-source currying on pure tensors"]
theorem curry_apply (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ)
    (f : TensorProduct.complex M' M ⟶ N)
    (p q : ℤ) (m : M'.X p) (x : M.X q) :
    (asCochain M N ((curry M' M N f).hom p m)).v q (p + q)
        (add_comm q p) x =
      (f.f (p + q)) (TensorProduct.tmul M' M m x) := by
  rfl

/-- Reorder a bidegree decomposition for evaluation during uncurrying. -/
theorem uncurryDegree (p q n : ℤ) (h : p + q = n) : q + p = n := by
  rw [add_comm q p, h]

/-- Uncurrying on one homogeneous tensor summand. -/
def uncurryComponent (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N)
    (n p q : ℤ) (h : p + q = n) :
    TensorProduct.baseTensor (R := R) (M'.X p) (M.X q) ⟶ N.X n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun m x ↦ (asCochain M N (g.hom p m)).v q n (uncurryDegree p q n h) x)
    (by
      intro m₁ m₂ x
      change (Cochain.v (g.hom p (m₁ + m₂)) q n _) x = _
      rw [map_add]
      rfl)
    (by
      intro r m x
      change (Cochain.v (g.hom p (r • m)) q n _) x = _
      rw [map_smul]
      rfl)
    (by
      intro m x₁ x₂
      change (Cochain.v (g.hom p m) q n _).hom (x₁ + x₂) = _
      exact (Cochain.v (g.hom p m) q n _).hom.map_add _ _)
    (by
      intro r m x
      change (Cochain.v (g.hom p m) q n _).hom (r • x) = _
      exact (Cochain.v (g.hom p m) q n _).hom.map_smul r x)

/-- The homogeneous pairing underlying left-source uncurrying. -/
def uncurryPairing (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.Pairing M' M N :=
  fun p q ↦ uncurryComponent M' M N g (p + q) p q rfl

/-- The raw uncurrying map before imposing the `A`-balancing quotient. -/
def uncurryRaw (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) (n : ℤ) :
    TensorProduct.rawTerm M' M n →ₗ[R] N.X n :=
  TensorProduct.rawDesc M' M (uncurryPairing M' M N g) n

/-- The left-source uncurrying pairing is balanced over `A`. -/
theorem uncurry_balanced (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.IsBalanced M' M (uncurryPairing M' M N g) := sorry

/-- The uncurrying map descended to one degree of the relative tensor quotient. -/
def uncurryLinear (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) (n : ℤ) :
    TensorProduct.family M' M n →ₗ[R] N.X n :=
  TensorProduct.descLinear M' M (uncurryPairing M' M N g)
    (uncurry_balanced M' M N g) n

/-- The descended left-source uncurrying pairing commutes with the differentials. -/
theorem uncurry_comm (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.IsDifferentialCompatible M' M (uncurryPairing M' M N g) := sorry

/-- Uncurry a right-DG-module morphism into a map from the relative tensor complex. -/
def uncurry (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.complex M' M ⟶ N :=
  TensorProduct.lift M' M (uncurryPairing M' M N g)
    (uncurry_balanced M' M N g) (uncurry_comm M' M N g)

/-- Evaluation of left-source uncurrying on a pure tensor. -/
theorem uncurry_tmul (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N)
    (p q : ℤ) (m : M'.X p) (x : M.X q) :
    (uncurry M' M N g).f (p + q) (TensorProduct.tmul M' M m x) =
      (asCochain M N (g.hom p m)).v q (p + q) (add_comm q p) x := by
  exact TensorProduct.lift_tmul M' M (uncurryPairing M' M N g)
    (uncurry_balanced M' M N g) (uncurry_comm M' M N g) p q m x

/-- Lemma 22.13.2 (0FQ4): maps into `Hom•(M, N)` are naturally equivalent to maps
`M' ⊗_A M ⟶ N`. -/
@[stacks 0FQ4 "relative tensor and internal Hom adjunction for a left DG source"]
def homEquiv (M' : DifferentialGradedModule.{u, v} A)
    (M : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) :
    (M' ⟶ obj M N) ≃ (TensorProduct.complex M' M ⟶ N) where
  toFun := uncurry M' M N
  invFun := curry M' M N
  left_inv := by
    intro g
    apply DifferentialGradedModule.hom_ext
    intro p m
    apply Cochain.ext
    intro q r hqr
    obtain rfl : r = p + q := by omega
    ext x
    exact (curry_apply M' M N (uncurry M' M N g) p q m x).trans
      (uncurry_tmul M' M N g p q m x)
  right_inv := by
    intro f
    apply TensorProduct.hom_ext M' M
    intro p q m x
    rw [uncurry_tmul, curry_apply]

/-- Relative tensoring with a fixed left DG module is left adjoint to its internal Hom. -/
def adjunction (M : LeftDifferentialGradedModule.{u, v} A) :
    TensorProduct.rightModuleFunctor M ⊣ functor M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M' N ↦ (homEquiv M' M N).symm
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply TensorProduct.hom_ext X' M
        intro p q m x
        change (uncurry X' M Y (f ≫ g)).f _ (TensorProduct.tmul X' M m x) =
          (uncurry X M Y g).f _
            ((TensorProduct.mapRight M f).f _ (TensorProduct.tmul X' M m x))
        rw [uncurry_tmul, TensorProduct.mapRight_tmul, uncurry_tmul]
        rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply DifferentialGradedModule.hom_ext
        intro p m
        apply Cochain.ext
        intro q r hqr
        obtain rfl : r = p + q := by omega
        ext x
        change (asCochain M Y' ((curry X M Y' (f ≫ g)).hom p m)).v
            q (p + q) (add_comm q p) x =
          ((asCochain M Y ((curry X M Y f).hom p m)).comp
            (Cochain.ofHom g) (add_zero p)).v q (p + q) (add_comm q p) x
        rw [curry_apply, Cochain.comp_zero_cochain_v]
        change (g.f _) ((f.f _) (TensorProduct.tmul X M m x)) =
          (g.f _) ((asCochain M Y ((curry X M Y f).hom p m)).v
            q (p + q) (add_comm q p) x)
        rw [curry_apply]
        rfl }

end OfLeft

namespace OfRight

/-- The graded pieces of a bundled right DG module agree with those of its underlying complex. -/
theorem source_X_eq (M : DifferentialGradedModule.{u, v} A) :
    M.X = fun n ↦ M.toCochainComplex.X n := by
  rfl

/-- Transporting the differential of a bundled right DG module along `source_X_eq` gives its
underlying-complex differential. -/
theorem source_d_eq (M : DifferentialGradedModule.{u, v} A) :
    Eq.rec (motive := fun X _ ↦ (n : ℤ) → X n →ₗ[R] X (n + 1))
      M.d (source_X_eq M) = underlyingDifferential M.toCochainComplex := by
  funext n
  change M.d n = _
  exact (congrArg (fun f => f.hom) (M.toCochainComplex_d n)).symm

/-- A bundled right DG module in the fixed-underlying fiber used by internal Hom. -/
def source (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.WithFixedUnderlying A
      (fun n ↦ M.toCochainComplex.X n) (underlyingDifferential M.toCochainComplex) where
  toRightDifferentialGradedModule := M
  X_eq := source_X_eq M
  d_eq := source_d_eq M

/-- The left DG `A`-module `Hom•(M, N)` induced by a right DG `A`-module `M`. -/
def obj (M : DifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) : LeftDifferentialGradedModule.{u, v} A :=
  (leftWithFixedUnderlying N (source M)).toLeftDifferentialGradedModule

/-- Regard an element of `Hom•(M, N)` as a cochain of the same degree. -/
abbrev asCochain (M : DifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) {k : ℤ} (f : (obj M N).X k) :
    Cochain M.toCochainComplex N k :=
  f

/-- The induced left action exchanges the algebra element with the Hom cochain.
Together with the sign in `actionCochain`, this is the sign of Stacks 0FQ6. -/
@[simp]
theorem obj_smul_cochain (M : DifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (i p : ℤ)
    (a : A.X i) (f : (obj M N).X p) :
    (obj M N).smul i p a f =
      ((i * p).negOnePow : R) • (actionCochain (source M) i a).comp f rfl := rfl

/-- Postcomposition gives the action of right-source internal Hom on a target morphism. -/
def map (M : DifferentialGradedModule.{u, v} A)
    {N N' : CochainComplex (ModuleCat.{v} R) ℤ} (g : N ⟶ N') :
    obj M N ⟶ obj M N' where
  hom k := postcomp M.toCochainComplex g k
  comm_d := by
    intro n f
    change (postcomp M.toCochainComplex g (n + 1))
        (moduleDifferential R M.toCochainComplex N n f) =
      moduleDifferential R M.toCochainComplex N' n
        ((postcomp M.toCochainComplex g n) f)
    change (moduleDifferential R M.toCochainComplex N n f).comp
        (Cochain.ofHom g) (add_zero (n + 1)) =
      moduleDifferential R M.toCochainComplex N' n
        (f.comp (Cochain.ofHom g) (add_zero n))
    rw [moduleDifferential_apply, moduleDifferential_apply, δ_comp_ofHom]
  comm_smul := by
    intro i p a f
    change (((i * p).negOnePow : R) • (actionCochain (source M) i a).comp f rfl).comp
        (Cochain.ofHom g) (add_zero (i + p)) =
      ((i * p).negOnePow : R) • (actionCochain (source M) i a).comp
        (f.comp (Cochain.ofHom g) (add_zero p)) rfl
    rw [Cochain.smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain]

/-- Fixed-source internal Hom from a right DG module, functorial in the target complex. -/
def functor (M : DifferentialGradedModule.{u, v} A) :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ LeftDifferentialGradedModule.{u, v} A where
  obj := obj M
  map := map M
  map_id := by
    intro X
    apply LeftDifferentialGradedModule.hom_ext
    intro n f
    change postcomp M.toCochainComplex (𝟙 X) n f = f
    apply Cochain.ext
    intro p q hpq
    change (f.comp (Cochain.ofHom (𝟙 X)) (add_zero n)).v p q hpq = f.v p q hpq
    simp
  map_comp := by
    intro X Y Z f g
    apply LeftDifferentialGradedModule.hom_ext
    intro n z
    change (z.comp (Cochain.ofHom (f ≫ g)) (add_zero n)) =
      (z.comp (Cochain.ofHom f) (add_zero n)).comp
        (Cochain.ofHom g) (add_zero n)
    rw [Cochain.ofHom_comp]
    exact (Cochain.comp_assoc_of_third_is_zero_cochain
      z (Cochain.ofHom f) (Cochain.ofHom g) (add_zero n)).symm

/-- The degree-`q` cochain obtained by fixing an element of the left tensor factor, including
the Koszul sign which exchanges the two homogeneous inputs. -/
def curryCochain (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M M' ⟶ N)
    (q : ℤ) (x : M'.X q) : Cochain M.toCochainComplex N q :=
  Cochain.mk fun p r h ↦ ModuleCat.ofHom <|
    ((p * q).negOnePow : R) • ModuleCat.castLinearMap (congrArg N.X h)
      ((f.f (p + q)).hom.comp (TensorProduct.tmulLeft M M' x))

/-- Right-source currying in one degree is linear in the fixed left-module input. -/
def curryComponent (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M M' ⟶ N)
    (q : ℤ) : M'.X q →ₗ[R] (obj M N).X q where
  toFun := curryCochain M M' N f q
  map_add' := by
    intro x y
    apply Cochain.ext
    intro p r hpr
    subst r
    ext z
    change M.X p at z
    change ((p * q).negOnePow : R) •
      (f.f (p + q)).hom (TensorProduct.tmul M M' z (x + y)) =
      ((p * q).negOnePow : R) • (f.f (p + q)).hom (TensorProduct.tmul M M' z x) +
        ((p * q).negOnePow : R) • (f.f (p + q)).hom (TensorProduct.tmul M M' z y)
    exact (((p * q).negOnePow : R) •
      ((f.f (p + q)).hom.comp (TensorProduct.tmulRight M M' z))).map_add x y
  map_smul' := by
    intro r x
    apply Cochain.ext
    intro p t hpt
    subst t
    ext z
    change M.X p at z
    change ((p * q).negOnePow : R) •
      (f.f (p + q)).hom (TensorProduct.tmul M M' z (r • x)) =
      r • (((p * q).negOnePow : R) •
        (f.f (p + q)).hom (TensorProduct.tmul M M' z x))
    exact (((p * q).negOnePow : R) •
      ((f.f (p + q)).hom.comp (TensorProduct.tmulRight M M' z))).map_smul r x

/-- Curry a map from `M ⊗_A M'` into a left-DG-module morphism, using the Koszul-signed
tensor-order comparison. -/
def curry (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M M' ⟶ N) :
    M' ⟶ obj M N where
  hom := curryComponent M M' N f
  comm_d := sorry
  comm_smul := sorry

/-- Evaluation of right-source currying on homogeneous elements. -/
@[simp, stacks 0FQ6 "right-source currying on pure tensors"]
theorem curry_apply (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (f : TensorProduct.complex M M' ⟶ N)
    (p q : ℤ) (m : M.X p) (x : M'.X q) :
    (asCochain M N ((curry M M' N f).hom q x)).v p (p + q) rfl m =
      ((p * q).negOnePow : R) •
        (f.f (p + q)) (TensorProduct.tmul M M' m x) := by
  rfl

/-- Koszul-signed uncurrying on one homogeneous summand of `M ⊗_A M'`. -/
def uncurryComponent (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N)
    (n p q : ℤ) (h : p + q = n) :
    TensorProduct.baseTensor (R := R) (M.X p) (M'.X q) ⟶ N.X n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun m x ↦ ((p * q).negOnePow : R) •
      (asCochain M N (g.hom q x)).v p n h m)
    (by
      intro m₁ m₂ x
      change ((p * q).negOnePow : R) •
        (Cochain.v (g.hom q x) p n h).hom (m₁ + m₂) = _
      exact (congrArg (fun y ↦ ((p * q).negOnePow : R) • y)
        (((asCochain M N (g.hom q x)).v p n h).hom.map_add m₁ m₂)).trans
          (smul_add _ _ _))
    (by
      intro r m x
      change ((p * q).negOnePow : R) •
        (Cochain.v (g.hom q x) p n h).hom (r • m) = _
      exact (congrArg (fun y ↦ ((p * q).negOnePow : R) • y)
        (((asCochain M N (g.hom q x)).v p n h).hom.map_smul r m)).trans
          (smul_comm _ _ _))
    (by
      intro m x₁ x₂
      change ((p * q).negOnePow : R) •
        (Cochain.v (g.hom q (x₁ + x₂)) p n h) m = _
      rw [map_add]
      change ((p * q).negOnePow : R) •
        ((Cochain.v (g.hom q x₁) p n h) m +
          (Cochain.v (g.hom q x₂) p n h) m) = _
      rw [smul_add])
    (by
      intro r m x
      change ((p * q).negOnePow : R) •
        (Cochain.v (g.hom q (r • x)) p n h) m = _
      rw [map_smul]
      change ((p * q).negOnePow : R) •
        (r • (Cochain.v (g.hom q x) p n h) m) = _
      rw [smul_comm])

/-- The homogeneous pairing underlying right-source uncurrying. -/
def uncurryPairing (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.Pairing M M' N :=
  fun p q ↦ uncurryComponent M M' N g (p + q) p q rfl

/-- The raw right-source uncurrying map before imposing balancing. -/
def uncurryRaw (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) (n : ℤ) :
    TensorProduct.rawTerm M M' n →ₗ[R] N.X n :=
  TensorProduct.rawDesc M M' (uncurryPairing M M' N g) n

/-- The right-source uncurrying pairing is balanced over `A`. -/
theorem uncurry_balanced (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.IsBalanced M M' (uncurryPairing M M' N g) := sorry

/-- The right-source uncurrying map descended to the relative tensor quotient. -/
def uncurryLinear (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) (n : ℤ) :
    TensorProduct.family M M' n →ₗ[R] N.X n :=
  TensorProduct.descLinear M M' (uncurryPairing M M' N g)
    (uncurry_balanced M M' N g) n

/-- The descended right-source uncurrying pairing commutes with the differentials. -/
theorem uncurry_comm (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.IsDifferentialCompatible M M' (uncurryPairing M M' N g) := sorry

/-- Uncurry a left-DG-module morphism into a map from `M ⊗_A M'`. -/
def uncurry (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N) :
    TensorProduct.complex M M' ⟶ N :=
  TensorProduct.lift M M' (uncurryPairing M M' N g)
    (uncurry_balanced M M' N g) (uncurry_comm M M' N g)

/-- Evaluation of right-source uncurrying on a pure tensor. -/
theorem uncurry_tmul (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) (g : M' ⟶ obj M N)
    (p q : ℤ) (m : M.X p) (x : M'.X q) :
    (uncurry M M' N g).f (p + q) (TensorProduct.tmul M M' m x) =
      ((p * q).negOnePow : R) •
        (asCochain M N (g.hom q x)).v p (p + q) rfl m := by
  change (TensorProduct.lift M M' (uncurryPairing M M' N g)
      (uncurry_balanced M M' N g) (uncurry_comm M M' N g)).f (p + q)
      (TensorProduct.tmul M M' m x) = _
  rw [TensorProduct.lift_tmul]
  change ModuleCat.TensorProduct.liftOfBilinear R _ _ _ _ _ (m ⊗ₜ[R] x) = _
  rw [ModuleCat.TensorProduct.liftOfBilinear_tmul]

/-- Lemma 22.13.4 (0FQ6): after the Koszul tensor-order comparison, maps into
`Hom•(M, N)` are naturally equivalent to maps `M ⊗_A M' ⟶ N`. -/
@[stacks 0FQ6 "relative tensor and internal Hom adjunction for a right DG source"]
def homEquiv (M : DifferentialGradedModule.{u, v} A)
    (M' : LeftDifferentialGradedModule.{u, v} A)
    (N : CochainComplex (ModuleCat.{v} R) ℤ) :
    (M' ⟶ obj M N) ≃ (TensorProduct.complex M M' ⟶ N) where
  toFun := uncurry M M' N
  invFun := curry M M' N
  left_inv := by
    intro g
    apply LeftDifferentialGradedModule.hom_ext
    intro q x
    apply Cochain.ext
    intro p r hpr
    subst r
    ext m
    rw [curry_apply, uncurry_tmul]
    have h : ((p * q).negOnePow : R) * ((p * q).negOnePow : R) = (1 : R) := by
      simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using
        congrArg (fun z : ℤˣ ↦ ((z : ℤ) : R)) (Int.units_mul_self (p * q).negOnePow)
    rw [smul_smul, h, one_smul]
  right_inv := by
    intro f
    apply TensorProduct.hom_ext M M'
    intro p q m x
    rw [uncurry_tmul, curry_apply]
    have h : ((p * q).negOnePow : R) * ((p * q).negOnePow : R) = (1 : R) := by
      simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using
        congrArg (fun z : ℤˣ ↦ ((z : ℤ) : R)) (Int.units_mul_self (p * q).negOnePow)
    rw [smul_smul, h, one_smul]

/-- Relative tensoring with a fixed right DG module is left adjoint to its left internal Hom. -/
def adjunction (M : DifferentialGradedModule.{u, v} A) :
    TensorProduct.leftModuleFunctor M ⊣ functor M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M' N ↦ (homEquiv M M' N).symm
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply TensorProduct.hom_ext M X'
        intro p q m x
        change (uncurry M X' Y (f ≫ g)).f _ (TensorProduct.tmul M X' m x) =
          (uncurry M X Y g).f _
            ((TensorProduct.mapLeft M f).f _ (TensorProduct.tmul M X' m x))
        rw [uncurry_tmul, TensorProduct.mapLeft_tmul, uncurry_tmul]
        rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply LeftDifferentialGradedModule.hom_ext
        intro q x
        apply Cochain.ext
        intro p r hpr
        subst r
        ext m
        change (asCochain M Y' ((curry M X Y' (f ≫ g)).hom q x)).v
            p (p + q) rfl m =
          ((asCochain M Y ((curry M X Y f).hom q x)).comp
            (Cochain.ofHom g) (add_zero q)).v p (p + q) rfl m
        rw [curry_apply, Cochain.comp_zero_cochain_v]
        change ((p * q).negOnePow : R) •
            (g.f _) ((f.f _) (TensorProduct.tmul M X m x)) =
          (g.f _) ((asCochain M Y ((curry M X Y f).hom q x)).v
            p (p + q) rfl m)
        rw [curry_apply, map_smul]
        rfl }

end OfRight

end DifferentialGradedModule.InternalHom
