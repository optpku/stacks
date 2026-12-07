module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Tensor-Product Algebra Action on `Tor`

@stack 08HW

For commutative `R`-algebras `A` and `B`, functoriality of `Tor` in its two
arguments gives commuting actions of `A` and `B` on `Tor_n^R(A, B)`.  This
leaf combines them into the canonical `A ⊗[R] B`-module used by flat
base-change statements.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Tor.TensorAction

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

-- The chosen resolution functor preserves linear combinations because any two
-- lifts of the same morphism are homotopic. These instances are local to this file.
local instance resolutionAdditive : (projectiveResolutions (ModuleCat R)).Additive where
  map_add := by
    intro X Y f g
    dsimp only [projectiveResolutions]
    change (HomotopyCategory.quotient _ _).map (ProjectiveResolution.lift (f + g) _ _) =
      (HomotopyCategory.quotient _ _).map (ProjectiveResolution.lift f _ _) +
        (HomotopyCategory.quotient _ _).map (ProjectiveResolution.lift g _ _)
    calc
      _ = (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.down ℕ)).map
          (ProjectiveResolution.lift f (projectiveResolution X) (projectiveResolution Y) +
            ProjectiveResolution.lift g (projectiveResolution X) (projectiveResolution Y)) := by
        apply HomotopyCategory.eq_of_homotopy
        apply ProjectiveResolution.liftHomotopy (f + g)
        · simp
        · simp [Preadditive.add_comp, Preadditive.comp_add]
      _ = _ := Functor.map_add _
local instance resolutionLinear : (projectiveResolutions (ModuleCat R)).Linear R where
  map_smul := by
    intro X Y f r
    dsimp only [projectiveResolutions]
    change (HomotopyCategory.quotient _ _).map (ProjectiveResolution.lift (r • f) _ _) =
      r • (HomotopyCategory.quotient _ _).map (ProjectiveResolution.lift f _ _)
    rw [← Functor.map_smul]
    apply HomotopyCategory.eq_of_homotopy
    apply ProjectiveResolution.liftHomotopy (r • f)
    · simp
    · ext
      simp [Linear.smul_comp, Linear.comp_smul]
      rfl
-- Homology is linear, both on complexes and after passing to homotopy.
local instance complexHomologyLinear (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).Linear R where
  map_smul := by
    intro X Y f r
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.down ℕ) n).map (r • f)) =
      r • ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.down ℕ) n).map f)
    rw [show (HomologicalComplex.shortComplexFunctor _ _ n).map (r • f) =
      r • (HomologicalComplex.shortComplexFunctor _ _ n).map f by ext <;> rfl]
    rw [ShortComplex.homologyMap_smul]
local instance homotopyHomologyLinear (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) n).Linear R := by
  have := Functor.linear_of_iso R
    (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (ComplexShape.down ℕ) n).symm
  exact Functor.linear_of_full_essSurj_comp
    (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.down ℕ)) _
local instance derivedAdditive (F : ModuleCat R ⥤ ModuleCat R) [F.Additive] (n : ℕ) :
    (F.leftDerived n).Additive := by
  unfold Functor.leftDerived Functor.leftDerivedToHomotopyCategory
  infer_instance
local instance derivedLinear (F : ModuleCat R ⥤ ModuleCat R) [F.Additive] [F.Linear R] (n : ℕ) :
    (F.leftDerived n).Linear R := by
  unfold Functor.leftDerived Functor.leftDerivedToHomotopyCategory
  infer_instance
-- Computing on a fixed resolution also makes linearity in natural
-- transformations explicit.
private theorem derivedNatAdd {F G : ModuleCat R ⥤ ModuleCat R} [F.Additive] [G.Additive]
    (α β : F ⟶ G) (n : ℕ) :
    NatTrans.leftDerived (α + β) n = NatTrans.leftDerived α n + NatTrans.leftDerived β n := by
  apply NatTrans.ext
  funext X
  change (NatTrans.leftDerived (α + β) n).app X =
    (NatTrans.leftDerived α n).app X + (NatTrans.leftDerived β n).app X
  rw [(projectiveResolution X).leftDerived_app_eq (α + β) n,
    (projectiveResolution X).leftDerived_app_eq α n,
    (projectiveResolution X).leftDerived_app_eq β n]
  rw [show (NatTrans.mapHomologicalComplex (α + β) _).app (projectiveResolution X).complex =
    (NatTrans.mapHomologicalComplex α _).app (projectiveResolution X).complex +
    (NatTrans.mapHomologicalComplex β _).app (projectiveResolution X).complex by ext i; rfl]
  simp only [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]
private theorem derivedNatSmul {F G : ModuleCat R ⥤ ModuleCat R} [F.Additive] [G.Additive]
    (α : F ⟶ G) (r : R) (n : ℕ) :
    NatTrans.leftDerived (r • α) n = r • NatTrans.leftDerived α n := by
  apply NatTrans.ext
  funext X
  change (NatTrans.leftDerived (r • α) n).app X = r • (NatTrans.leftDerived α n).app X
  rw [(projectiveResolution X).leftDerived_app_eq (r • α) n,
    (projectiveResolution X).leftDerived_app_eq α n]
  rw [show (NatTrans.mapHomologicalComplex (r • α) _).app (projectiveResolution X).complex =
    r • (NatTrans.mapHomologicalComplex α _).app (projectiveResolution X).complex by ext i; rfl]
  simp only [Functor.map_smul, Linear.comp_smul, Linear.smul_comp]
local instance torAdditive (n : ℕ) : (CategoryTheory.Tor (ModuleCat R) n).Additive where
  map_add := by
    intro X Y f g
    change NatTrans.leftDerived ((MonoidalCategory.tensoringLeft (ModuleCat R)).map (f+g)) n = _
    rw [Functor.map_add, derivedNatAdd]
    rfl
local instance torLinear (n : ℕ) : (CategoryTheory.Tor (ModuleCat R) n).Linear R where
  map_smul := by
    intro X Y f r
    change NatTrans.leftDerived ((MonoidalCategory.tensoringLeft (ModuleCat R)).map (r • f)) n = _
    rw [show (MonoidalCategory.tensoringLeft (ModuleCat R)).map (r • f) =
      r • (MonoidalCategory.tensoringLeft (ModuleCat R)).map f by
        apply NatTrans.ext
        funext Z
        exact MonoidalLinear.smul_whiskerRight r f Z, derivedNatSmul]
    rfl

/-- The underlying `R`-module of `Tor_n^R(A, B)`. -/
abbrev underlying (n : ℕ) : ModuleCat R :=
  ((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).obj (ModuleCat.of R B)

/-- Multiplication by `a : A` on the first argument induces an endomorphism of
`Tor_n^R(A, B)`. -/
noncomputable def leftScalar (n : ℕ) (a : A) :
    Module.End R (underlying (R := R) (A := A) (B := B) n) :=
  (((CategoryTheory.Tor (ModuleCat R) n).map
    (ModuleCat.ofHom ((Algebra.lmul R A) a))).app (ModuleCat.of R B)).hom

/-- The first-variable scalar action preserves zero. -/
theorem leftScalar_zero (n : ℕ) :
    leftScalar (R := R) (A := A) (B := B) n 0 = 0 := by
  unfold leftScalar
  rw [map_zero, ModuleCat.ofHom_zero, Functor.map_zero]
  rfl

/-- The first-variable scalar action preserves one. -/
theorem leftScalar_one (n : ℕ) :
    leftScalar (R := R) (A := A) (B := B) n 1 = 1 := by
  unfold leftScalar
  rw [map_one]
  change (((CategoryTheory.Tor (ModuleCat R) n).map (𝟙 (ModuleCat.of R A))).app
    (ModuleCat.of R B)).hom = 1
  simp
  rfl

/-- The first-variable scalar action preserves addition. -/
theorem leftScalar_add (n : ℕ) (a b : A) :
    leftScalar (R := R) (A := A) (B := B) n (a + b) =
      leftScalar n a + leftScalar n b := by
  unfold leftScalar
  rw [map_add, ModuleCat.ofHom_add, Functor.map_add]
  rfl

/-- The first-variable scalar action preserves multiplication. -/
theorem leftScalar_mul (n : ℕ) (a b : A) :
    leftScalar (R := R) (A := A) (B := B) n (a * b) =
      leftScalar n a * leftScalar n b := by
  unfold leftScalar
  rw [map_mul]
  change (((CategoryTheory.Tor (ModuleCat R) n).map
    (ModuleCat.ofHom ((Algebra.lmul R A) b) ≫
      ModuleCat.ofHom ((Algebra.lmul R A) a))).app (ModuleCat.of R B)).hom = _
  rw [Functor.map_comp, NatTrans.comp_app, ModuleCat.hom_comp]
  rfl

/-- The first-variable action restricts to the original `R`-module action. -/
theorem leftScalar_algebraMap (n : ℕ) (r : R) :
    leftScalar (R := R) (A := A) (B := B) n ((algebraMap R A) r) =
      (algebraMap R (Module.End R (underlying (R := R) (A := A) (B := B) n))) r := by
  unfold leftScalar
  rw [(Algebra.lmul R A).commutes]
  change (((CategoryTheory.Tor (ModuleCat R) n).map (r • 𝟙 (ModuleCat.of R A))).app _).hom = _
  rw [Functor.map_smul]
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- The algebra action on `Tor_n^R(A, B)` induced from its first argument. -/
noncomputable def leftAction (n : ℕ) :
    A →ₐ[R] Module.End R (underlying (R := R) (A := A) (B := B) n) where
  toFun := leftScalar (R := R) (A := A) (B := B) n
  map_zero' := leftScalar_zero n
  map_one' := leftScalar_one n
  map_add' := leftScalar_add n
  map_mul' := leftScalar_mul n
  commutes' := leftScalar_algebraMap n

/-- Multiplication by `b : B` on the second argument induces an endomorphism
of `Tor_n^R(A, B)`. -/
noncomputable def rightScalar (n : ℕ) (b : B) :
    Module.End R (underlying (R := R) (A := A) (B := B) n) :=
  (((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).map
    (ModuleCat.ofHom ((Algebra.lmul R B) b))).hom

/-- The second-variable scalar action preserves zero. -/
theorem rightScalar_zero (n : ℕ) :
    rightScalar (R := R) (A := A) (B := B) n 0 = 0 := by
  unfold rightScalar
  rw [map_zero, ModuleCat.ofHom_zero]
  change ((((MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R A)).leftDerived n).map 0).hom = 0
  rw [Functor.map_zero, ModuleCat.hom_zero]

/-- The second-variable scalar action preserves one. -/
theorem rightScalar_one (n : ℕ) :
    rightScalar (R := R) (A := A) (B := B) n 1 = 1 := by
  unfold rightScalar
  rw [map_one]
  change (((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).map
    (𝟙 (ModuleCat.of R B))).hom = 1
  simp
  rfl

/-- The second-variable scalar action preserves addition. -/
theorem rightScalar_add (n : ℕ) (a b : B) :
    rightScalar (R := R) (A := A) (B := B) n (a + b) =
      rightScalar n a + rightScalar n b := by
  unfold rightScalar
  rw [map_add, ModuleCat.ofHom_add]
  change ((((MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R A)).leftDerived n).map
    (ModuleCat.ofHom ((Algebra.lmul R B) a) + ModuleCat.ofHom ((Algebra.lmul R B) b))).hom = _
  rw [Functor.map_add, ModuleCat.hom_add]
  rfl

/-- The second-variable scalar action preserves multiplication. -/
theorem rightScalar_mul (n : ℕ) (a b : B) :
    rightScalar (R := R) (A := A) (B := B) n (a * b) =
      rightScalar n a * rightScalar n b := by
  unfold rightScalar
  rw [map_mul]
  change (((CategoryTheory.Tor (ModuleCat R) n).obj (ModuleCat.of R A)).map
    (ModuleCat.ofHom ((Algebra.lmul R B) b) ≫
      ModuleCat.ofHom ((Algebra.lmul R B) a))).hom = _
  rw [Functor.map_comp, ModuleCat.hom_comp]
  rfl

/-- The second-variable action restricts to the original `R`-module action. -/
theorem rightScalar_algebraMap (n : ℕ) (r : R) :
    rightScalar (R := R) (A := A) (B := B) n ((algebraMap R B) r) =
      (algebraMap R (Module.End R (underlying (R := R) (A := A) (B := B) n))) r := by
  unfold rightScalar
  rw [(Algebra.lmul R B).commutes]
  change ((((MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R A)).leftDerived n).map
    (r • 𝟙 (ModuleCat.of R B))).hom = _
  rw [Functor.map_smul]
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- The algebra action on `Tor_n^R(A, B)` induced from its second argument. -/
noncomputable def rightAction (n : ℕ) :
    B →ₐ[R] Module.End R (underlying (R := R) (A := A) (B := B) n) where
  toFun := rightScalar (R := R) (A := A) (B := B) n
  map_zero' := rightScalar_zero n
  map_one' := rightScalar_one n
  map_add' := rightScalar_add n
  map_mul' := rightScalar_mul n
  commutes' := rightScalar_algebraMap n

/-- The two functorial scalar actions on `Tor_n^R(A, B)` commute. -/
theorem leftAction_commute_rightAction (n : ℕ) (a : A) (b : B) :
    Commute ((leftAction (R := R) (A := A) (B := B) n) a)
      ((rightAction (R := R) (A := A) (B := B) n) b) := by
  exact congrArg ModuleCat.Hom.hom
    (((CategoryTheory.Tor (ModuleCat R) n).map
      (ModuleCat.ofHom ((Algebra.lmul R A) a))).naturality
        (ModuleCat.ofHom ((Algebra.lmul R B) b)))

/-- The canonical `A ⊗[R] B`-action on `Tor_n^R(A, B)`. -/
@[stacks 08HW "tensor-product algebra action on Tor"]
noncomputable def tensorAction (n : ℕ) :
    A ⊗[R] B →ₐ[R] Module.End R (underlying (R := R) (A := A) (B := B) n) :=
  Algebra.TensorProduct.lift
    (leftAction (R := R) (A := A) (B := B) n)
    (rightAction (R := R) (A := A) (B := B) n)
    (leftAction_commute_rightAction (R := R) (A := A) (B := B) n)

/-- On a pure tensor, the tensor-product action is the composite of the two
argument actions. -/
@[stacks 08HW "pure-tensor action on Tor"]
theorem tensorAction_tmul (n : ℕ) (a : A) (b : B) :
    tensorAction (R := R) (A := A) (B := B) n (a ⊗ₜ[R] b) =
      leftScalar n a * rightScalar n b := by
  rfl

/-- The module structure obtained from the canonical tensor-product action. -/
noncomputable abbrev module (n : ℕ) :
    Module (A ⊗[R] B) (underlying (R := R) (A := A) (B := B) n) :=
  Module.compHom _ (tensorAction (R := R) (A := A) (B := B) n).toRingHom

/-- `Tor_n^R(A, B)` bundled as a module over `A ⊗[R] B`. -/
@[stacks 08HW "Tor as a tensor-product algebra module"]
noncomputable abbrev obj (n : ℕ) : ModuleCat (A ⊗[R] B) :=
  letI : Module (A ⊗[R] B) (underlying (R := R) (A := A) (B := B) n) :=
    module (R := R) (A := A) (B := B) n
  ModuleCat.of (A ⊗[R] B) (underlying (R := R) (A := A) (B := B) n)

end CategoryTheory.ModuleCat.Tor.TensorAction
