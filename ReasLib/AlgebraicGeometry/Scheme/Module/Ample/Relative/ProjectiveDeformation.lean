module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Graded
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.InvertibleMap
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.FinitePresentation

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.ProjectiveDeformation

open Scheme.Modules.Invertible

universe u

/-- The explicit zero module used for omitted components: every section is `PUnit`.
Its zero-object interface is `omittedSectionPiece_isZero`; no zero object is selected from
an existence proof. -/
def omittedSectionPiece (S : Scheme.{u}) : S.Modules where
  val :=
    { obj := fun U ↦ ModuleCat.of (S.ringCatSheaf.obj.obj U) PUnit
      map := fun _ ↦ 0
      map_id := fun _ ↦ by ext; exact @Subsingleton.elim PUnit _ _ _
      map_comp := fun _ _ ↦ by ext; exact @Subsingleton.elim PUnit _ _ _ }
  isSheaf := by
    change CategoryTheory.Presheaf.IsSheaf _
      ((Functor.const _).obj (AddCommGrpCat.of PUnit))
    exact CategoryTheory.Presheaf.isSheaf_of_isTerminal _
      (AddCommGrpCat.isZero_of_subsingleton _).isTerminal

/-- The actual components of the truncated section algebra of Stacks 0D4F.
Degree zero is the base structure module, even when the cutoff is zero. -/
def truncatedSectionPiece (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) (d : ℕ) : S.Modules :=
  if d = 0 then SheafOfModules.unit S.ringCatSheaf
  else if d₀ ≤ d then
    (Scheme.Modules.pushforward f).obj (RingedSpace.TensorPower.sheaf L d)
  else omittedSectionPiece S

/-- The specified inclusion of a truncated component into the full section algebra.
It is the structure map in degree zero, the identity on retained tensor-power sections,
and zero on an omitted component. No component can be rescaled. -/
def truncatedSectionInclusion (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) (hL : Scheme.Modules.Invertible L) (d : ℕ) :
    truncatedSectionPiece d₀ f L d ⟶
      (Scheme.Modules.pushforward f).obj
        ((@RingedSpace.InvertiblePower.gradedAlgebra _ L
          (ringedSpaceIsInvertible hL)) d) := by
  classical
  unfold truncatedSectionPiece
  split
  · next hd =>
      subst d
      exact SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map
          (@RingedSpace.InvertiblePower.zeroIso _ L
            (ringedSpaceIsInvertible hL)).inv
  · split
    · exact (Scheme.Modules.pushforward f).map
        (@RingedSpace.InvertiblePower.natIso _ L
          (ringedSpaceIsInvertible hL) d).hom
    · exact 0


/-- The omitted component is a zero object, not merely a chosen module. -/
theorem omittedSectionPiece_isZero (S : Scheme.{u}) : IsZero (omittedSectionPiece S) := by
  constructor
  · intro M
    refine ⟨{ default := 0, uniq := ?_ }⟩
    intro g
    ext U x
    have hx : x = 0 := @Subsingleton.elim PUnit _ _ _
    simp [hx]
  · intro M
    refine ⟨{ default := 0, uniq := ?_ }⟩
    intro g
    ext
    exact @Subsingleton.elim PUnit _ _ _

/-- Integral extension of the specified pieces; zero has priority even at cutoff zero. -/
def truncatedSectionPieceInt (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) (d : ℤ) : S.Modules :=
  if 0 ≤ d then truncatedSectionPiece d₀ f L d.toNat else omittedSectionPiece S

@[simp] theorem truncatedSectionPieceInt_zero (d₀ : ℕ) {X S : Scheme.{u}}
    (f : X ⟶ S) (L : X.Modules) :
    truncatedSectionPieceInt d₀ f L 0 = SheafOfModules.unit S.ringCatSheaf := by
  simp [truncatedSectionPieceInt, truncatedSectionPiece]

@[simp] theorem truncatedSectionPieceInt_nat (d₀ d : ℕ) {X S : Scheme.{u}}
    (f : X ⟶ S) (L : X.Modules) :
    truncatedSectionPieceInt d₀ f L d = truncatedSectionPiece d₀ f L d := by
  simp [truncatedSectionPieceInt]

theorem truncatedSectionPieceInt_retained (d₀ : ℕ) {X S : Scheme.{u}}
    (f : X ⟶ S) (L : X.Modules) (d : ℤ) (hd : 0 < d) (hc : d₀ ≤ d.toNat) :
    truncatedSectionPieceInt d₀ f L d =
      (Scheme.Modules.pushforward f).obj (RingedSpace.TensorPower.sheaf L d.toNat) := by
  have hn : d.toNat ≠ 0 := by omega
  simp [truncatedSectionPieceInt, truncatedSectionPiece, le_of_lt hd, hn, hc]

theorem truncatedSectionPieceInt_omitted (d₀ : ℕ) {X S : Scheme.{u}}
    (f : X ⟶ S) (L : X.Modules) (d : ℤ) (hd : d ≠ 0)
    (hc : ¬ (0 < d ∧ d₀ ≤ d.toNat)) :
    truncatedSectionPieceInt d₀ f L d = omittedSectionPiece S := by
  by_cases h : 0 ≤ d
  · have hn : d.toNat ≠ 0 := by omega
    have hh : ¬ d₀ ≤ d.toNat := by omega
    simp [truncatedSectionPieceInt, truncatedSectionPiece, h, hn, hh]
  · simp [truncatedSectionPieceInt, h]

section TruncatedAlgebra

variable (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)

/-- The unit is literally the section `1` of the base structure sheaf. -/
def truncatedSectionOneInt (U : S.Opensᵒᵖ) :
    (truncatedSectionPieceInt d₀ f L 0).val.obj U :=
  ((eqToHom (truncatedSectionPieceInt_zero d₀ f L).symm).val.app U).hom
    (1 : S.sheaf.obj.obj U)

/-- Retained positive products use tensor concatenation over the inverse image open. -/
def truncatedSectionPositiveMulInt (U : S.Opensᵒᵖ) (i j : ℤ)
    (hi : 0 < i ∧ d₀ ≤ i.toNat) (hj : 0 < j ∧ d₀ ≤ j.toNat)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    (truncatedSectionPieceInt d₀ f L (i + j)).val.obj U := by
  have hs : 0 < i + j := by omega
  have hn : (i + j).toNat = i.toNat + j.toNat := by omega
  have hc : d₀ ≤ (i + j).toNat := by omega
  let x' := ((eqToHom (truncatedSectionPieceInt_retained d₀ f L i hi.1 hi.2)).val.app U).hom x
  let y' := ((eqToHom (truncatedSectionPieceInt_retained d₀ f L j hj.1 hj.2)).val.app U).hom y
  let z := SheafOfModules.RingedSite.TensorPower.mulSection X.sheaf L
    (Opposite.op (f ⁻¹ᵁ U.unop)) i.toNat j.toNat x' y'
  exact ((eqToHom ((truncatedSectionPieceInt_retained d₀ f L (i+j) hs hc).trans
    (congrArg (fun n ↦ (Scheme.Modules.pushforward f).obj
      (RingedSpace.TensorPower.sheaf L n)) hn)).symm).val.app U).hom z

/-- Explicit multiplication: scalar action at zero, tensor multiplication in retained positive
 degrees, zero whenever an input component is omitted. -/
def truncatedSectionMulInt (U : S.Opensᵒᵖ) (i j : ℤ)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    (truncatedSectionPieceInt d₀ f L (i + j)).val.obj U := by
  classical
  by_cases hi : i = 0
  · subst i
    exact ((eqToHom (congrArg (truncatedSectionPieceInt d₀ f L) (zero_add j).symm)).val.app U).hom
      (((eqToHom (truncatedSectionPieceInt_zero d₀ f L)).val.app U).hom x • y)
  by_cases hj : j = 0
  · subst j
    exact ((eqToHom (congrArg (truncatedSectionPieceInt d₀ f L) (add_zero i).symm)).val.app U).hom
      (((eqToHom (truncatedSectionPieceInt_zero d₀ f L)).val.app U).hom y • x)
  by_cases hpi : 0 < i ∧ d₀ ≤ i.toNat
  · by_cases hpj : 0 < j ∧ d₀ ≤ j.toNat
    · exact truncatedSectionPositiveMulInt d₀ f L U i j hpi hpj x y
    · exact 0
  · exact 0

/-- Bilinearity of the explicit branch formula. -/
theorem truncatedSectionMulInt_bilinear (U : S.Opensᵒᵖ) (i j : ℤ) :
    (∀ x y z, truncatedSectionMulInt d₀ f L U i j x (y+z) =
      truncatedSectionMulInt d₀ f L U i j x y + truncatedSectionMulInt d₀ f L U i j x z) ∧
    (∀ x (r : S.sheaf.obj.obj U) y, truncatedSectionMulInt d₀ f L U i j x (r • y) =
      r • truncatedSectionMulInt d₀ f L U i j x y) ∧
    (∀ x y z, truncatedSectionMulInt d₀ f L U i j (x+y) z =
      truncatedSectionMulInt d₀ f L U i j x z + truncatedSectionMulInt d₀ f L U i j y z) ∧
    (∀ (r : S.sheaf.obj.obj U) x y, truncatedSectionMulInt d₀ f L U i j (r • x) y =
      r • truncatedSectionMulInt d₀ f L U i j x y) := by sorry

/-- The actual bilinear map, with the prescribed function as its data. -/
def truncatedSectionMulLinearInt (U : S.Opensᵒᵖ) (i j : ℤ) :
    (truncatedSectionPieceInt d₀ f L i).val.obj U →ₗ[S.sheaf.obj.obj U]
      (truncatedSectionPieceInt d₀ f L j).val.obj U →ₗ[S.sheaf.obj.obj U]
        (truncatedSectionPieceInt d₀ f L (i+j)).val.obj U where
  toFun x :=
    { toFun := truncatedSectionMulInt d₀ f L U i j x
      map_add' := (truncatedSectionMulInt_bilinear d₀ f L U i j).1 x
      map_smul' := (truncatedSectionMulInt_bilinear d₀ f L U i j).2.1 x }
  map_add' x y := by
    ext z
    exact (truncatedSectionMulInt_bilinear d₀ f L U i j).2.2.1 x y z
  map_smul' r x := by
    ext y
    exact (truncatedSectionMulInt_bilinear d₀ f L U i j).2.2.2 r x y

/-- Coherence of the explicit truncated multiplication: `map_one`. -/
theorem truncatedSectionInt_map_one :
    ∀ {U V : S.Opensᵒᵖ} (g : U ⟶ V),
      ((truncatedSectionPieceInt d₀ f L 0).val.map g).hom (truncatedSectionOneInt d₀ f L U) = truncatedSectionOneInt d₀ f L V := by sorry

/-- Coherence of the explicit truncated multiplication: `map_mul`. -/
theorem truncatedSectionInt_map_mul :
    ∀ {U V : S.Opensᵒᵖ} (g : U ⟶ V) (n m : ℤ)
      (a : (truncatedSectionPieceInt d₀ f L n).val.obj U) (b : (truncatedSectionPieceInt d₀ f L m).val.obj U),
      ((truncatedSectionPieceInt d₀ f L (n + m)).val.map g).hom (truncatedSectionMulInt d₀ f L U n m a b) =
        truncatedSectionMulInt d₀ f L V n m (((truncatedSectionPieceInt d₀ f L n).val.map g).hom a) (((truncatedSectionPieceInt d₀ f L m).val.map g).hom b) := by sorry

/-- Coherence of the explicit truncated multiplication: `mul_assoc`. -/
theorem truncatedSectionInt_mul_assoc :
    ∀ (U : S.Opensᵒᵖ) (i j k : ℤ)
      (a : (truncatedSectionPieceInt d₀ f L i).val.obj U) (b : (truncatedSectionPieceInt d₀ f L j).val.obj U) (c : (truncatedSectionPieceInt d₀ f L k).val.obj U),
      HEq (truncatedSectionMulInt d₀ f L U (i + j) k (truncatedSectionMulInt d₀ f L U i j a b) c)
        (truncatedSectionMulInt d₀ f L U i (j + k) a (truncatedSectionMulInt d₀ f L U j k b c)) := by sorry

/-- Coherence of the explicit truncated multiplication: `one_mul`. -/
theorem truncatedSectionInt_one_mul :
    ∀ (U : S.Opensᵒᵖ) (n : ℤ) (a : (truncatedSectionPieceInt d₀ f L n).val.obj U),
      HEq (truncatedSectionMulInt d₀ f L U 0 n (truncatedSectionOneInt d₀ f L U) a) a := by sorry

/-- Coherence of the explicit truncated multiplication: `mul_one`. -/
theorem truncatedSectionInt_mul_one :
    ∀ (U : S.Opensᵒᵖ) (n : ℤ) (a : (truncatedSectionPieceInt d₀ f L n).val.obj U),
      HEq (truncatedSectionMulInt d₀ f L U n 0 a (truncatedSectionOneInt d₀ f L U)) a := by sorry


/-- The actual integral graded algebra with structure-sheaf degree zero. -/
def truncatedSectionAlgebraInt : GradedAlgebraSheaf.{u,u} S.sheaf ℤ where
  obj := truncatedSectionPieceInt d₀ f L
  one := truncatedSectionOneInt d₀ f L
  mul := truncatedSectionMulLinearInt d₀ f L
  map_one := truncatedSectionInt_map_one d₀ f L
  map_mul := truncatedSectionInt_map_mul d₀ f L
  mul_assoc := truncatedSectionInt_mul_assoc d₀ f L
  one_mul := truncatedSectionInt_one_mul d₀ f L
  mul_one := truncatedSectionInt_mul_one d₀ f L

/-- Commutativity needs invertibility of `L`; arbitrary tensor algebras need not commute. -/
theorem truncatedSectionAlgebraInt_isCommutative (hL : Scheme.Modules.Invertible L) :
    (truncatedSectionAlgebraInt d₀ f L).IsCommutative := by sorry

end TruncatedAlgebra


/-- The specified inclusion in every integer degree. No injectivity at zero is asserted. -/
def truncatedSectionInclusionInt (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) (hL : Scheme.Modules.Invertible L) (d : ℤ) :
    truncatedSectionPieceInt d₀ f L d ⟶ (Scheme.Modules.pushforward f).obj
      ((@RingedSpace.InvertiblePower.gradedAlgebra _ L (ringedSpaceIsInvertible hL)) d) := by
  cases d with
  | ofNat n => exact eqToHom (truncatedSectionPieceInt_nat d₀ n f L) ≫
      truncatedSectionInclusion d₀ f L hL n
  | negSucc n => exact 0

section InclusionLaws
variable (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    (hL : Scheme.Modules.Invertible L)

/-- Integral inclusion preserves the unit, via the structure map of the base. -/
theorem truncatedSectionInclusionInt_one (U : S.Opensᵒᵖ) :
    ((truncatedSectionInclusionInt d₀ f L hL 0).val.app U).hom
      (truncatedSectionOneInt d₀ f L U) =
    (@RingedSpace.InvertiblePower.gradedAlgebra _ L (ringedSpaceIsInvertible hL)).one
      (Opposite.op (f ⁻¹ᵁ U.unop)) := by sorry

/-- Integral inclusion preserves products, including negative and omitted degrees. -/
theorem truncatedSectionInclusionInt_mul (U : S.Opensᵒᵖ) (i j : ℤ)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    ((truncatedSectionInclusionInt d₀ f L hL (i+j)).val.app U).hom
      (truncatedSectionMulInt d₀ f L U i j x y) =
    (@RingedSpace.InvertiblePower.gradedAlgebra _ L (ringedSpaceIsInvertible hL)).mul
      (Opposite.op (f ⁻¹ᵁ U.unop)) i j
      (((truncatedSectionInclusionInt d₀ f L hL i).val.app U).hom x)
      (((truncatedSectionInclusionInt d₀ f L hL j).val.app U).hom y) := by sorry

/-- Nonnegative multiplicative inclusion for the existing relative-Proj interface. -/
def truncatedSectionHomInt : Scheme.RelativeProjTwist.Hom
    (truncatedSectionAlgebraInt d₀ f L) f
    (@RingedSpace.InvertiblePower.gradedAlgebra _ L (ringedSpaceIsInvertible hL)) where
  hom n := truncatedSectionInclusionInt d₀ f L hL n
  map_one U := truncatedSectionInclusionInt_one d₀ f L hL (Opposite.op U)
  map_mul U i j x y := by
    dsimp only [Scheme.RelativeProjTwist.natMul, Scheme.RelativeProjTwist.pushforwardMul]
    simp only [Int.natCast_add]
    convert truncatedSectionInclusionInt_mul d₀ f L hL (Opposite.op U) (i : ℤ) (j : ℤ) x y using 1 <;>
      rfl

@[simp] theorem truncatedSectionHomInt_hom (n : ℕ) :
    (truncatedSectionHomInt d₀ f L hL).hom n =
      truncatedSectionInclusionInt d₀ f L hL n := rfl

end InclusionLaws

section ComputationRules
variable (d₀ : ℕ) {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)

@[simp] theorem truncatedSectionAlgebraInt_obj (d : ℤ) :
    truncatedSectionAlgebraInt d₀ f L d = truncatedSectionPieceInt d₀ f L d := rfl

@[simp] theorem truncatedSectionAlgebraInt_one (U : S.Opensᵒᵖ) :
    (truncatedSectionAlgebraInt d₀ f L).one U = truncatedSectionOneInt d₀ f L U := rfl

@[simp] theorem truncatedSectionAlgebraInt_mul (U : S.Opensᵒᵖ) (i j : ℤ)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    (truncatedSectionAlgebraInt d₀ f L).mul U i j x y =
      truncatedSectionMulInt d₀ f L U i j x y := rfl

theorem truncatedSectionMulInt_positive (U : S.Opensᵒᵖ) (i j : ℤ)
    (hi : 0 < i ∧ d₀ ≤ i.toNat) (hj : 0 < j ∧ d₀ ≤ j.toNat)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    truncatedSectionMulInt d₀ f L U i j x y =
      truncatedSectionPositiveMulInt d₀ f L U i j hi hj x y := by
  simp [truncatedSectionMulInt, ne_of_gt hi.1, ne_of_gt hj.1, hi, hj]

theorem truncatedSectionMulInt_omitted_left (U : S.Opensᵒᵖ) (i j : ℤ)
    (hi : i ≠ 0) (hc : ¬ (0 < i ∧ d₀ ≤ i.toNat))
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    truncatedSectionMulInt d₀ f L U i j x y = 0 := by
  have hz : x = 0 := by
    revert x
    rw [truncatedSectionPieceInt_omitted d₀ f L i hi hc]
    intro z
    exact @Subsingleton.elim PUnit _ _ _
  change truncatedSectionMulLinearInt d₀ f L U i j x y = 0
  rw [hz]
  simp



theorem truncatedSectionMulInt_zero_left (U : S.Opensᵒᵖ) (j : ℤ)
    (x : (truncatedSectionPieceInt d₀ f L 0).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    truncatedSectionMulInt d₀ f L U 0 j x y =
      ((eqToHom (congrArg (truncatedSectionPieceInt d₀ f L) (zero_add j).symm)).val.app U).hom
        (((eqToHom (truncatedSectionPieceInt_zero d₀ f L)).val.app U).hom x • y) := by
  simp [truncatedSectionMulInt]

theorem truncatedSectionMulInt_zero_right (U : S.Opensᵒᵖ) (i : ℤ) (hi : i ≠ 0)
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L 0).val.obj U) :
    truncatedSectionMulInt d₀ f L U i 0 x y =
      ((eqToHom (congrArg (truncatedSectionPieceInt d₀ f L) (add_zero i).symm)).val.app U).hom
        (((eqToHom (truncatedSectionPieceInt_zero d₀ f L)).val.app U).hom y • x) := by
  simp [truncatedSectionMulInt, hi]

/-- The right omitted-input branch, including a scalar as the other factor. -/
theorem truncatedSectionMulInt_omitted_right (U : S.Opensᵒᵖ) (i j : ℤ)
    (hj : j ≠ 0) (hc : ¬ (0 < j ∧ d₀ ≤ j.toNat))
    (x : (truncatedSectionPieceInt d₀ f L i).val.obj U)
    (y : (truncatedSectionPieceInt d₀ f L j).val.obj U) :
    truncatedSectionMulInt d₀ f L U i j x y = 0 := by
  have hz : y = 0 := by
    revert y
    rw [truncatedSectionPieceInt_omitted d₀ f L j hj hc]
    intro z
    exact @Subsingleton.elim PUnit _ _ _
  change truncatedSectionMulLinearInt d₀ f L U i j x y = 0
  rw [hz]
  simp


theorem truncatedSectionPieceInt_isZero (d : ℤ) (hd : d ≠ 0)
    (hc : ¬ (0 < d ∧ d₀ ≤ d.toNat)) : IsZero (truncatedSectionPieceInt d₀ f L d) := by
  rw [truncatedSectionPieceInt_omitted d₀ f L d hd hc]
  exact omittedSectionPiece_isZero S

@[simp] theorem truncatedSectionInclusionInt_nat (hL : Scheme.Modules.Invertible L) (n : ℕ) :
    truncatedSectionInclusionInt d₀ f L hL (n : ℤ) =
      eqToHom (truncatedSectionPieceInt_nat d₀ n f L) ≫
        truncatedSectionInclusion d₀ f L hL n := rfl

@[simp] theorem truncatedSectionInclusionInt_negative (hL : Scheme.Modules.Invertible L)
    (n : ℕ) : truncatedSectionInclusionInt d₀ f L hL (Int.negSucc n) = 0 := rfl

/-- The zero component is the base structure map followed by the zeroth-power identification. -/
theorem truncatedSectionInclusionInt_zero (hL : Scheme.Modules.Invertible L) :
    truncatedSectionInclusionInt d₀ f L hL 0 =
      eqToHom (truncatedSectionPieceInt_zero d₀ f L) ≫
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        (@RingedSpace.InvertiblePower.zeroIso _ L (ringedSpaceIsInvertible hL)).inv := by sorry


theorem truncatedSectionInclusionInt_retained (hL : Scheme.Modules.Invertible L)
    (n : ℕ) (hn : 0 < n) (hc : d₀ ≤ n) :
    truncatedSectionInclusionInt d₀ f L hL (n : ℤ) =
      eqToHom (truncatedSectionPieceInt_retained d₀ f L n (by omega) (by simpa using hc)) ≫
        (Scheme.Modules.pushforward f).map
          (@RingedSpace.InvertiblePower.natIso _ L (ringedSpaceIsInvertible hL) n).hom := by sorry

theorem truncatedSectionInclusionInt_omitted (hL : Scheme.Modules.Invertible L)
    (n : ℕ) (hn : 0 < n) (hc : n < d₀) :
    truncatedSectionInclusionInt d₀ f L hL (n : ℤ) = 0 := by sorry

end ComputationRules

/-- Transport of the specified inclusion to the defining algebra of a presentation.
The transport is an equality of actual modules, rather than an arbitrary module isomorphism. -/
def sectionComponent {d₀ : ℕ} {X S : Scheme.{u}} {f : X ⟶ S}
    {L : X.Modules} (hL : Scheme.Modules.Invertible L)
    (P : Scheme.Hom.RelativeProjPresentation f)
    (pieces : ∀ d : ℕ, P.degreePiece d = truncatedSectionPiece d₀ f L d) (d : ℕ) :
    P.degreePiece d ⟶ (Scheme.Modules.pushforward f).obj
      ((@RingedSpace.InvertiblePower.gradedAlgebra _ L
        (ringedSpaceIsInvertible hL)) d) :=
  eqToHom (pieces d) ≫ truncatedSectionInclusion d₀ f L hL d

/-- An explicit truncated section-algebra presentation of a morphism as a relative projective
spectrum, together with its twist identification, vanishing, and finiteness properties. -/
structure Presentation (d₀ : ℕ) {X' S' : Scheme.{u}} (f' : X' ⟶ S')
    (L' : X'.Modules) where
  /-- The lifted module is invertible. -/
  invertible : Scheme.Modules.Invertible L'
  /-- The presentation of `f′` as a relative projective spectrum. -/
  proj : Scheme.Hom.RelativeProjPresentation f'
  /-- The defining algebra has the actual truncated section modules as its components. -/
  degreePiece_eq : ∀ d : ℕ,
    proj.degreePiece d = truncatedSectionPiece d₀ f' L' d
  /-- The specified inclusion preserves the unit of the defining algebra. -/
  sectionHom_one : ∀ U : S'.Opens,
      (Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq 0) U).hom
          (proj.algebra.one (Opposite.op U)) =
        Scheme.RelativeProjTwist.pushforwardOne f'
          (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
            (ringedSpaceIsInvertible invertible)) U
  /-- The specified inclusion preserves multiplication of the defining algebra. -/
  sectionHom_mul : ∀ (U : S'.Opens) (i j : ℕ)
        (x : Γ(proj.algebra (i : ℤ), U)) (y : Γ(proj.algebra (j : ℤ), U)),
      (Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq (i + j)) U).hom
          (Scheme.RelativeProjTwist.natMul proj.algebra U i j x y) =
        Scheme.RelativeProjTwist.pushforwardMul f'
          (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
            (ringedSpaceIsInvertible invertible)) U i j
          ((Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq i) U).hom x)
          ((Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq j) U).hom y)
  /-- The comparison of all integral Serre twists with the powers of `L′`, preserving
  the actual graded multiplication. -/
  theta : proj.twistAlgebra ⟶
    (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
      (ringedSpaceIsInvertible invertible))
  /-- The defining section square of Stacks 01O9 in every nonnegative degree. In particular,
  this constrains the comparison even when the degree-one algebra piece vanishes. -/
  theta_commutes : ∀ d : ℕ,
    proj.psi d ≫ (Scheme.Modules.pushforward f').map (theta.hom d) =
      sectionComponent invertible proj degreePiece_eq d
  /-- The specified degree-one comparison is invertible. Its unique inverse is used below. -/
  twistOneIsIso : IsIso (theta.hom 1 ≫
    (@RingedSpace.InvertiblePower.natIso _ L'
      (ringedSpaceIsInvertible invertible) 1).inv ≫
        (RingedSpace.TensorPower.oneIso L').hom)
  /-- The degree-zero piece is the structure sheaf of the base. -/
  degreeZeroIso : proj.algebra 0 ≅ SheafOfModules.unit S'.ringCatSheaf
  /-- Every negative graded piece vanishes. -/
  negativeDegreeIsZero : ∀ d : ℤ, d < 0 → IsZero (proj.algebra d)
  /-- Every positive graded piece below the cutoff vanishes. -/
  omittedPositiveDegreeIsZero :
    ∀ d : ℕ, 0 < d → d < d₀ → IsZero (proj.degreePiece d)
  /-- The specified high-degree inclusion, expressed in tensor powers, is invertible. -/
  degreeHighIsIso : ∀ (d : ℕ), d₀ ≤ d →
    IsIso (sectionComponent invertible proj degreePiece_eq d ≫
      (Scheme.Modules.pushforward f').map
        (@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible invertible) d).inv)
  /-- All positive higher direct images of sufficiently high tensor powers vanish. -/
  higherDirectImageIsZero : ∀ (p d : ℕ), 0 < p → d₀ ≤ d →
    IsZero (RingedSpace.Hom.higherDirectImageModule f'.toShHom
      (RingedSpace.TensorPower.sheaf L' d) p)
  /-- The sufficiently high pushforwards are finite locally free. -/
  degreePieceIsFiniteLocallyFree : ∀ d : ℕ, d₀ ≤ d →
    SheafOfModules.IsFiniteLocallyFree
      ((Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d))
  /-- The defining graded algebra is degreewise quasi-coherent. -/
  algebraIsQuasicoherent : proj.algebra.IsQuasicoherent
  /-- Each verified affine chart presents the graded algebra by a finitely presented algebra. -/
  finitePresentationOnAffineCharts : ∀ s : S',
    (@AffineOpenSectionProj.sectionRingStructureMap S'
      (proj.affineChart s).affineAlgebra.ring (proj.affineChart s).affineAlgebra.grade
      (proj.affineChart s).affineAlgebra.ring.commRing
      (proj.affineChart s).affineAlgebra.gradeSetLike
      (proj.affineChart s).affineAlgebra.gradeAddSubgroupClass
      (proj.affineChart s).affineAlgebra.grading
      (proj.affineChart s).affineAlgebra.grading_inst proj.algebra
      (proj.affineChart s).baseOpen (proj.affineChart s).degreePieceSectionsIso
      (proj.affineChart s).isAffineOpenSectionModel).FinitePresentation

namespace Presentation

/-- The multiplicative section map is assembled from the specified truncated inclusion.
Only its unit and multiplication proofs are stored in the presentation. -/
def sectionHom {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') : Scheme.RelativeProjTwist.Hom Q.proj.algebra f'
      (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
        (ringedSpaceIsInvertible Q.invertible)) :=
  Scheme.RelativeProjTwist.Hom.ofComponents
    (sectionComponent Q.invertible Q.proj Q.degreePiece_eq)
    Q.sectionHom_one Q.sectionHom_mul

/-- Each component is the specified inclusion, independently of all proof fields. -/
@[simp]
theorem sectionHom_hom {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (d : ℕ) :
    Q.sectionHom.hom d = sectionComponent Q.invertible Q.proj Q.degreePiece_eq d := rfl

/-- Invertibility is a property of the already specified degree-one forward map. -/
theorem twistOneHom_isIso {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'}
    {L' : X'.Modules} (Q : Presentation d₀ f' L') :
    IsIso (Q.theta.hom 1 ≫
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
          (RingedSpace.TensorPower.oneIso L').hom) := Q.twistOneIsIso

/-- The unique inverse of the specified degree-one comparison (D1). -/
def twistOneIso {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') : Q.proj.twist 1 ≅ L' := by
  letI : IsIso ((Q.theta.hom 1 ≫
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
          (RingedSpace.TensorPower.oneIso L').hom) : Q.proj.twist 1 ⟶ L') :=
    Q.twistOneHom_isIso
  exact asIso (Q.theta.hom 1 ≫
    (@RingedSpace.InvertiblePower.natIso _ L'
      (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
        (RingedSpace.TensorPower.oneIso L').hom)

/-- Taking the unique inverse does not change the prescribed forward map. -/
@[simp]
theorem twistOneIso_hom {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') :
    Q.twistOneIso.hom = Q.theta.hom 1 ≫
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
          (RingedSpace.TensorPower.oneIso L').hom := rfl

/-- Invertibility of the specified high-degree inclusion, with its actual section map. -/
theorem degreeHighHom_isIso {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'}
    {L' : X'.Modules} (Q : Presentation d₀ f' L') (d : ℕ) (hd : d₀ ≤ d) :
    IsIso (Q.sectionHom.hom d ≫ (Scheme.Modules.pushforward f').map
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) d).inv) := Q.degreeHighIsIso d hd

/-- The high-degree isomorphism has the specified inclusion as its forward map (D1). -/
def degreeHighIso {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (d : ℕ) (hd : d₀ ≤ d) :
    Q.proj.degreePiece d ≅
      (Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d) := by
  letI : IsIso ((Q.sectionHom.hom d ≫ (Scheme.Modules.pushforward f').map
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) d).inv) : Q.proj.degreePiece d ⟶
          (Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d)) :=
    Q.degreeHighHom_isIso d hd
  exact asIso (Q.sectionHom.hom d ≫
    (Scheme.Modules.pushforward f').map
      (@RingedSpace.InvertiblePower.natIso _ L'
        (ringedSpaceIsInvertible Q.invertible) d).inv)

/-- The all-degree section map induces each high-degree identification. -/
@[simp]
theorem degreeHighIso_hom {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (d : ℕ) (hd : d₀ ≤ d) :
    (Q.degreeHighIso d hd).hom = Q.sectionHom.hom d ≫
      (Scheme.Modules.pushforward f').map
        (@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible Q.invertible) d).inv := rfl

/-- The twist algebra is the actual one of the relative-Proj presentation. -/
def twistAlgebra {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') : Scheme.Hom.RelativeProjTwistAlgebra Q.proj :=
  Q.proj.canonicalTwistAlgebra

/-- The Serre section map is inherited from the relative-Proj presentation. -/
def projSectionHom {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') : Scheme.RelativeProjTwist.Hom Q.proj.algebra f'
      Q.twistAlgebra.toGradedAlgebraSheaf :=
  Q.proj.canonicalSectionHom

/-- The all-degree comparison also describes the high-degree tensor-power identifications. -/
theorem degreeHighIso_eq_theta
    {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (d : ℕ) (hd : d₀ ≤ d) :
    (Q.degreeHighIso d hd).hom = Q.proj.psi d ≫
      (Scheme.Modules.pushforward f').map
        (Q.theta.hom d ≫ (@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible Q.invertible) d).inv) := by
  let F := Scheme.Modules.pushforward f'
  let c := (@RingedSpace.InvertiblePower.natIso _ L'
    (ringedSpaceIsInvertible Q.invertible) d).inv
  calc
    (Q.degreeHighIso d hd).hom = Q.sectionHom.hom d ≫ F.map c :=
      Q.degreeHighIso_hom d hd
    _ = (Q.proj.psi d ≫ F.map (Q.theta.hom d)) ≫ F.map c :=
      congrArg (fun k ↦ k ≫ F.map c) (Q.theta_commutes d).symm
    _ = Q.proj.psi d ≫ (F.map (Q.theta.hom d) ≫ F.map c) :=
      Category.assoc _ _ _
    _ = Q.proj.psi d ≫ F.map (Q.theta.hom d ≫ c) :=
      congrArg (fun k ↦ Q.proj.psi d ≫ k) (F.map_comp _ _).symm

/-- The old degree-one section square follows from the full graded comparison. -/
theorem twistOneIso_section
    {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') :
    Q.projSectionHom.hom 1 ≫ (Scheme.Modules.pushforward f').map Q.twistOneIso.hom =
      Q.sectionHom.hom 1 ≫ (Scheme.Modules.pushforward f').map
        ((@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
            (RingedSpace.TensorPower.oneIso L').hom) := by
  let F := Scheme.Modules.pushforward f'
  let c := (@RingedSpace.InvertiblePower.natIso _ L'
    (ringedSpaceIsInvertible Q.invertible) 1).inv ≫
      (RingedSpace.TensorPower.oneIso L').hom
  calc
    Q.projSectionHom.hom 1 ≫ F.map Q.twistOneIso.hom =
        Q.proj.psi 1 ≫ F.map (Q.theta.hom 1 ≫ c) :=
      congrArg (fun k ↦ Q.proj.psi 1 ≫ F.map k) Q.twistOneIso_hom
    _ = Q.proj.psi 1 ≫ (F.map (Q.theta.hom 1) ≫ F.map c) :=
      congrArg (fun k ↦ Q.proj.psi 1 ≫ k) (F.map_comp _ _)
    _ = (Q.proj.psi 1 ≫ F.map (Q.theta.hom 1)) ≫ F.map c :=
      (Category.assoc _ _ _).symm
    _ = Q.sectionHom.hom 1 ≫ F.map c :=
      congrArg (fun k ↦ k ≫ F.map c) (Q.theta_commutes 1)

/-- Construct a deformation presentation from an explicit relative-Proj presentation, its
actual truncated section components and full graded comparison with invertible powers.
The section map is constructed from the specified inclusion, and the twist-one and high-degree
isomorphisms are unique inverses of their specified forward maps (D1). -/
def ofRelativeProj {d₀ : ℕ} {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (invertible : Scheme.Modules.Invertible L')
    (proj : Scheme.Hom.RelativeProjPresentation f')
    (degreePiece_eq : ∀ d : ℕ,
      proj.degreePiece d = truncatedSectionPiece d₀ f' L' d)
    (sectionHom_one : ∀ U : S'.Opens,
      (Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq 0) U).hom
          (proj.algebra.one (Opposite.op U)) =
        Scheme.RelativeProjTwist.pushforwardOne f'
          (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
            (ringedSpaceIsInvertible invertible)) U)
    (sectionHom_mul : ∀ (U : S'.Opens) (i j : ℕ)
        (x : Γ(proj.algebra (i : ℤ), U)) (y : Γ(proj.algebra (j : ℤ), U)),
      (Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq (i + j)) U).hom
          (Scheme.RelativeProjTwist.natMul proj.algebra U i j x y) =
        Scheme.RelativeProjTwist.pushforwardMul f'
          (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
            (ringedSpaceIsInvertible invertible)) U i j
          ((Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq i) U).hom x)
          ((Scheme.Modules.Hom.app (sectionComponent invertible proj degreePiece_eq j) U).hom y))
    (theta : proj.twistAlgebra ⟶
      (@RingedSpace.InvertiblePower.gradedAlgebra _ L'
        (ringedSpaceIsInvertible invertible)))
    (theta_commutes : ∀ d : ℕ,
      proj.psi d ≫ (Scheme.Modules.pushforward f').map (theta.hom d) =
        sectionComponent invertible proj degreePiece_eq d)
    (twistOneIsIso : IsIso (theta.hom 1 ≫
        (@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible invertible) 1).inv ≫
            (RingedSpace.TensorPower.oneIso L').hom))
    (degreeZeroIso : proj.algebra 0 ≅ SheafOfModules.unit S'.ringCatSheaf)
    (negativeDegreeIsZero : ∀ d : ℤ, d < 0 → IsZero (proj.algebra d))
    (omittedPositiveDegreeIsZero :
      ∀ d : ℕ, 0 < d → d < d₀ → IsZero (proj.degreePiece d))
    (degreeHighIsIso : ∀ (d : ℕ), d₀ ≤ d →
      IsIso (sectionComponent invertible proj degreePiece_eq d ≫
        (Scheme.Modules.pushforward f').map
          (@RingedSpace.InvertiblePower.natIso _ L'
            (ringedSpaceIsInvertible invertible) d).inv))
    (higherDirectImageIsZero : ∀ (p d : ℕ), 0 < p → d₀ ≤ d →
      IsZero (RingedSpace.Hom.higherDirectImageModule f'.toShHom
        (RingedSpace.TensorPower.sheaf L' d) p))
    (degreePieceIsFiniteLocallyFree : ∀ d : ℕ, d₀ ≤ d →
      SheafOfModules.IsFiniteLocallyFree
        ((Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d)))
    (algebraIsQuasicoherent : proj.algebra.IsQuasicoherent)
    (finitePresentationOnAffineCharts : ∀ s : S',
      (@AffineOpenSectionProj.sectionRingStructureMap S'
        (proj.affineChart s).affineAlgebra.ring (proj.affineChart s).affineAlgebra.grade
        (proj.affineChart s).affineAlgebra.ring.commRing
        (proj.affineChart s).affineAlgebra.gradeSetLike
        (proj.affineChart s).affineAlgebra.gradeAddSubgroupClass
        (proj.affineChart s).affineAlgebra.grading
        (proj.affineChart s).affineAlgebra.grading_inst proj.algebra
        (proj.affineChart s).baseOpen (proj.affineChart s).degreePieceSectionsIso
        (proj.affineChart s).isAffineOpenSectionModel).FinitePresentation) :
    Presentation d₀ f' L' where
  invertible := invertible
  proj := proj
  degreePiece_eq := degreePiece_eq
  sectionHom_one := sectionHom_one
  sectionHom_mul := sectionHom_mul
  theta := theta
  theta_commutes := theta_commutes
  twistOneIsIso := twistOneIsIso
  degreeZeroIso := degreeZeroIso
  negativeDegreeIsZero := negativeDegreeIsZero
  omittedPositiveDegreeIsZero := omittedPositiveDegreeIsZero
  degreeHighIsIso := degreeHighIsIso
  higherDirectImageIsZero := higherDirectImageIsZero
  degreePieceIsFiniteLocallyFree := degreePieceIsFiniteLocallyFree
  algebraIsQuasicoherent := algebraIsQuasicoherent
  finitePresentationOnAffineCharts := finitePresentationOnAffineCharts

/-- The degree-one twist of a base-changed presentation is the pullback of the lifted module. -/
noncomputable def baseChangeTwistOneIso
    {d₀ : ℕ} {X' S' T : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (h : T ⟶ S')
    (B : Scheme.Hom.RelativeProjBaseChange Q.proj h) :
    B.presentation.twist 1 ≅
      (Scheme.Modules.pullback (pullback.fst f' h)).obj L' :=
  (B.theta.degreeIso 1).symm ≪≫
    (Scheme.Modules.pullback (pullback.fst f' h)).mapIso Q.twistOneIso

/-- Explicit functoriality data identifying the relative-Proj base change of a deformation
presentation with a presentation for the pulled-back lifted module. -/
structure BaseChange
    {d₀ : ℕ} {X' S' T : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (h : T ⟶ S') where
  /-- The relative-Proj algebra and twist comparison along `h`. -/
  relativeProj : Scheme.Hom.RelativeProjBaseChange Q.proj h
  /-- The presentation obtained for the base-changed morphism and pulled-back module. -/
  target : Presentation d₀ (pullback.snd f' h)
    ((Scheme.Modules.pullback (pullback.fst f' h)).obj L')
  /-- The relative-Proj presentation in the comparison is the target presentation. -/
  presentation_eq : relativeProj.presentation = target.proj
  /-- The source twist algebra is the one carried by the original presentation. -/
  sourceTwistAlgebra_eq : relativeProj.sourceTwistAlgebra = Q.twistAlgebra
  /-- The transported twist algebra is the one carried by the target presentation. -/
  targetTwistAlgebra_eq : HEq relativeProj.twistAlgebra target.twistAlgebra
  /-- In high degrees, pullback commutes with the pushed-forward tensor powers. -/
  pushforwardIso : ∀ (d : ℕ), d₀ ≤ d →
    ((Scheme.Modules.pullback h).obj
        ((Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d)) ≅
      (Scheme.Modules.pushforward (pullback.snd f' h)).obj
        (RingedSpace.TensorPower.sheaf
          ((Scheme.Modules.pullback (pullback.fst f' h)).obj L') d))
  /-- The high-degree base-change isomorphisms intertwine the canonical multiplicative section
  homomorphisms. -/
  sectionHom_comm : ∀ (d : ℕ) (hd : d₀ ≤ d),
    (Scheme.Modules.pullback h).map
          (Q.sectionHom.hom d ≫ (Scheme.Modules.pushforward f').map
            (@RingedSpace.InvertiblePower.natIso _ L'
              (ringedSpaceIsInvertible Q.invertible) d).inv) ≫
        (pushforwardIso d hd).hom =
      (relativeProj.algebraPullback.degreeIso (Int.ofNat d)).hom ≫
        eqToHom (congrArg (fun P : Scheme.Hom.RelativeProjPresentation
          (pullback.snd f' h) ↦ P.algebra (Int.ofNat d)) presentation_eq) ≫
        target.sectionHom.hom d ≫
          (Scheme.Modules.pushforward (pullback.snd f' h)).map
            (@RingedSpace.InvertiblePower.natIso _
              ((Scheme.Modules.pullback (pullback.fst f' h)).obj L')
              (ringedSpaceIsInvertible target.invertible) d).inv
  /-- Every nonnegative component of the graded comparison commutes with base change,
  using the canonical pullback comparison for tensor powers. -/
  thetaTensor_comm : ∀ d : ℕ,
    (Scheme.Modules.pullback (pullback.fst f' h)).map
        (Q.theta.hom d ≫ (@RingedSpace.InvertiblePower.natIso _ L'
          (ringedSpaceIsInvertible Q.invertible) d).inv) ≫
      (Scheme.Modules.pullbackTensorPowerIso (pullback.fst f' h) L' d).hom =
    (relativeProj.theta.degreeIso (Int.ofNat d)).hom ≫
      eqToHom (congrArg (fun P : Scheme.Hom.RelativeProjPresentation
        (pullback.snd f' h) ↦ P.twist (Int.ofNat d)) presentation_eq) ≫
      target.theta.hom d ≫
        (@RingedSpace.InvertiblePower.natIso _
          ((Scheme.Modules.pullback (pullback.fst f' h)).obj L')
          (ringedSpaceIsInvertible target.invertible) d).inv
  /-- The transported degree-one twist identification is the target identification. -/
  twistOneIso_eq : HEq (Q.baseChangeTwistOneIso h relativeProj) target.twistOneIso

namespace BaseChange

/-- Construct functoriality data from explicit relative-Proj, presentation, high-degree
pushforward, section-map, and twist comparisons. -/
def ofRelativeProj
    {d₀ : ℕ} {X' S' T : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    {Q : Presentation d₀ f' L'} {h : T ⟶ S'}
    (relativeProj : Scheme.Hom.RelativeProjBaseChange Q.proj h)
    (target : Presentation d₀ (pullback.snd f' h)
      ((Scheme.Modules.pullback (pullback.fst f' h)).obj L'))
    (presentation_eq : relativeProj.presentation = target.proj)
    (sourceTwistAlgebra_eq : relativeProj.sourceTwistAlgebra = Q.twistAlgebra)
    (targetTwistAlgebra_eq : HEq relativeProj.twistAlgebra target.twistAlgebra)
    (pushforwardIso : ∀ (d : ℕ), d₀ ≤ d →
      ((Scheme.Modules.pullback h).obj
          ((Scheme.Modules.pushforward f').obj (RingedSpace.TensorPower.sheaf L' d)) ≅
        (Scheme.Modules.pushforward (pullback.snd f' h)).obj
          (RingedSpace.TensorPower.sheaf
            ((Scheme.Modules.pullback (pullback.fst f' h)).obj L') d)))
    (sectionHom_comm : ∀ (d : ℕ) (hd : d₀ ≤ d),
      (Scheme.Modules.pullback h).map
            (Q.sectionHom.hom d ≫ (Scheme.Modules.pushforward f').map
              (@RingedSpace.InvertiblePower.natIso _ L'
                (ringedSpaceIsInvertible Q.invertible) d).inv) ≫
          (pushforwardIso d hd).hom =
        (relativeProj.algebraPullback.degreeIso (Int.ofNat d)).hom ≫
          eqToHom (congrArg (fun P : Scheme.Hom.RelativeProjPresentation
            (pullback.snd f' h) ↦ P.algebra (Int.ofNat d)) presentation_eq) ≫
          target.sectionHom.hom d ≫
            (Scheme.Modules.pushforward (pullback.snd f' h)).map
              (@RingedSpace.InvertiblePower.natIso _
                ((Scheme.Modules.pullback (pullback.fst f' h)).obj L')
                (ringedSpaceIsInvertible target.invertible) d).inv)
    (thetaTensor_comm : ∀ d : ℕ,
      (Scheme.Modules.pullback (pullback.fst f' h)).map
          (Q.theta.hom d ≫ (@RingedSpace.InvertiblePower.natIso _ L'
            (ringedSpaceIsInvertible Q.invertible) d).inv) ≫
        (Scheme.Modules.pullbackTensorPowerIso (pullback.fst f' h) L' d).hom =
      (relativeProj.theta.degreeIso (Int.ofNat d)).hom ≫
        eqToHom (congrArg (fun P : Scheme.Hom.RelativeProjPresentation
          (pullback.snd f' h) ↦ P.twist (Int.ofNat d)) presentation_eq) ≫
        target.theta.hom d ≫
          (@RingedSpace.InvertiblePower.natIso _
            ((Scheme.Modules.pullback (pullback.fst f' h)).obj L')
            (ringedSpaceIsInvertible target.invertible) d).inv)
    (twistOneIso_eq : HEq (Q.baseChangeTwistOneIso h relativeProj) target.twistOneIso) :
    BaseChange Q h where
  relativeProj := relativeProj
  target := target
  presentation_eq := presentation_eq
  sourceTwistAlgebra_eq := sourceTwistAlgebra_eq
  targetTwistAlgebra_eq := targetTwistAlgebra_eq
  pushforwardIso := pushforwardIso
  sectionHom_comm := sectionHom_comm
  thetaTensor_comm := thetaTensor_comm
  twistOneIso_eq := twistOneIso_eq

end BaseChange

/-- A presentation of a proper, flat, finitely presented morphism has compatible truncated
section-algebra, relative-Proj, and twist data after every base change. -/
theorem existsBaseChange {d₀ : ℕ} {X' S' T : Scheme.{u}} {f' : X' ⟶ S'}
    [IsProper f'] [Flat f'] [Scheme.Hom.FinitePresentation f']
    {L' : X'.Modules} (Q : Presentation d₀ f' L') (h : T ⟶ S') :
    Nonempty (BaseChange Q h) := sorry

/-- The base-changed degree-one identification is the twist comparison followed by pullback of
the original identification. -/
theorem baseChangeTwistOneIso_def
    {d₀ : ℕ} {X' S' T : Scheme.{u}} {f' : X' ⟶ S'} {L' : X'.Modules}
    (Q : Presentation d₀ f' L') (h : T ⟶ S')
    (B : Scheme.Hom.RelativeProjBaseChange Q.proj h) :
    Q.baseChangeTwistOneIso h B =
      (B.theta.degreeIso 1).symm ≪≫
        (Scheme.Modules.pullback (pullback.fst f' h)).mapIso Q.twistOneIso := rfl

end Presentation

/-- A proper, flat, finitely presented morphism carrying a relatively ample invertible module
over a quasi-compact base has a uniform cutoff for relative-Proj presentations of compatible
deformations, together with base-change comparison data for each presentation. -/
theorem existsPresentationBound
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f]
    [Scheme.Hom.FinitePresentation f] [CompactSpace S]
    (L : X.Modules) [RelativelyAmple f L] :
    ∃ d₀ : ℕ,
      ∀ {X' S' : Scheme.{u}} (iX : X ⟶ X') (f' : X' ⟶ S') (i : S ⟶ S')
        [IsThickening i] [IsProper f'] [Flat f'] [Scheme.Hom.FinitePresentation f'],
        (hcart : IsPullback f iX i f') →
          ∀ (L' : X'.Modules) [Scheme.Modules.Invertible L'],
            (liftIso : L ≅ (Scheme.Modules.pullback iX).obj L') →
              ∃ Q : Presentation d₀ f' L',
                ∀ {T : Scheme.{u}} (h : T ⟶ S'), Nonempty (Presentation.BaseChange Q h) := sorry

end AlgebraicGeometry.ProjectiveDeformation
