module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Category.ModuleCat.Free.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.FixedRight
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.Algebra.Category.ModuleCat.SquareZeroExtension.Kernel
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Bounded
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.BoundedAbove
import ReasLib.CategoryTheory.Iso.Explicit
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical obstruction class of a bounded-above derived module

Along a square-zero surjection `f : R' →+* R` with kernel `I`, every `K` in `D⁻(R)` has a
canonical morphism `ω(K) : K ⟶ K ⊗[R]^L I[2]` in `D(R)`, obtained from a bounded-above
termwise-free replacement by lifting matrix coefficients of the differentials along `f` and
factoring `d' ∘ d'` through `I`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open DerivedCategory
open HomologicalComplex
open scoped DerivedTensorProduct
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace ModuleCat.SquareZeroExtension

variable {R' R : Type u} [CommRing R'] [CommRing R]

/-- The coefficientwise lift of an element of `R` along a square-zero surjection, sending `0` to
`0`. -/
private def liftCoeff (f : R' →+* R) [f.IsSquareZeroExtension] (r : R) : R' :=
  have := Classical.decEq R
  if r = 0 then 0
  else Function.surjInv (RingHom.IsSquareZeroExtension.surjective (f := f)) r

/-- `liftCoeff` preserves zero. -/
private theorem liftCoeff_zero (f : R' →+* R) [f.IsSquareZeroExtension] :
    liftCoeff f 0 = 0 := by
  classical
  simp [liftCoeff]

/-- `liftCoeff` is a section of the square-zero surjection. -/
private theorem liftCoeff_spec (f : R' →+* R) [f.IsSquareZeroExtension] (r : R) :
    f (liftCoeff f r) = r := by
  classical
  by_cases hr : r = 0
  · simp [liftCoeff, hr]
  · simpa [liftCoeff, hr] using
      Function.surjInv_eq (RingHom.IsSquareZeroExtension.surjective (f := f)) r

/-- Restrict a coefficient in `R'` to the kernel of a square-zero surjection, sending
non-kernel coefficients to `0`. -/
private def coeffToKer (f : R' →+* R) [f.IsSquareZeroExtension] (r : R') : RingHom.ker f :=
  have := Classical.decEq R
  if h : f r = 0 then ⟨r, h⟩ else 0

/-- `coeffToKer` preserves zero. -/
private theorem coeffToKer_zero (f : R' →+* R) [f.IsSquareZeroExtension] :
    coeffToKer f 0 = 0 := by
  classical
  apply Subtype.ext
  simp [coeffToKer]

/-- Lift an `R`-linear map of free modules along a square-zero surjection by lifting matrix
coefficients of the images of basis vectors. -/
private def liftFreeLinearMap (f : R' →+* R) [f.IsSquareZeroExtension] {ι κ : Type u}
    (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ) :
    ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ :=
  ModuleCat.ofHom
    (Finsupp.lift (κ →₀ R') R' ι fun i ↦
      Finsupp.mapRange (liftCoeff f)
        (have := Classical.decEq R; dif_pos (rfl : (0 : R) = 0))
        (φ.hom (Finsupp.single i (1 : R))))

/-- `liftFreeLinearMap` on a basis vector lifts the finitely supported matrix column of `φ`. -/
private theorem liftFreeLinearMap_single (f : R' →+* R) [f.IsSquareZeroExtension] {ι κ : Type u}
    (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ) (i : ι) :
    (liftFreeLinearMap f φ).hom (Finsupp.single i (1 : R')) =
      Finsupp.mapRange (liftCoeff f)
        (have := Classical.decEq R; dif_pos (rfl : (0 : R) = 0))
        (φ.hom (Finsupp.single i (1 : R))) := by
  classical
  simp [liftFreeLinearMap, Finsupp.lift_apply]

/-- Reduction of the coefficients of a free module along the given ring map. -/
private def reduceFree (f : R' →+* R) (ι : Type u) :
    (ι →₀ R') →ₛₗ[f] (ι →₀ R) :=
  Finsupp.mapRange.linearMap f.toSemilinearMap

/-- The lifted matrix reduces to the specified matrix on every vector. -/
private theorem reduceFree_liftFreeLinearMap (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ : Type u} (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (x : ι →₀ R') :
    reduceFree f κ ((liftFreeLinearMap f φ).hom x) = φ.hom (reduceFree f ι x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i r =>
    have he : Finsupp.single i r = r • Finsupp.single i (1 : R') := by simp
    rw [he, map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    congr 1
    rw [liftFreeLinearMap_single]
    change Finsupp.mapRange f (map_zero f) (Finsupp.mapRange (liftCoeff f) (liftCoeff_zero f) _) = _
    ext j
    simp [reduceFree, liftCoeff_spec]

/-- The failure of a lifted square of free-module maps to commute.
For a cochain map this is `d'_L α' - α' d'_K`. -/
private def liftedMapDefect (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ) :
    ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' μ :=
  liftFreeLinearMap f α ≫ liftFreeLinearMap f dL -
    liftFreeLinearMap f dK ≫ liftFreeLinearMap f β

/-- A commuting square reduces the lifted defect to zero, so all of its coefficients
lie in the square-zero kernel. -/
private theorem reduceFree_liftedMapDefect (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (h : α ≫ dL = dK ≫ β) (x : ι →₀ R') :
    reduceFree f μ ((liftedMapDefect f dK dL α β).hom x) = 0 := by
  change reduceFree f μ
    ((liftFreeLinearMap f dL).hom ((liftFreeLinearMap f α).hom x) -
      (liftFreeLinearMap f β).hom ((liftFreeLinearMap f dK).hom x)) = 0
  rw [map_sub, reduceFree_liftFreeLinearMap, reduceFree_liftFreeLinearMap,
    reduceFree_liftFreeLinearMap, reduceFree_liftFreeLinearMap]
  exact sub_eq_zero.mpr (congrArg (fun φ ↦ φ.hom (reduceFree f ι x)) h)

/-- Kernel-valued columns of the lifted commutativity defect. -/
private def defectOnGens (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (x : ι) : μ →₀ RingHom.ker f :=
  Finsupp.mapRange (coeffToKer f) (coeffToKer_zero f)
    ((liftedMapDefect f dK dL α β).hom (Finsupp.single x (1 : R')))

/-- For a commuting square these are the actual defect coefficients, without the
fallback-to-zero branch of `coeffToKer`. -/
private theorem defectOnGens_spec (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (h : α ≫ dL = dK ≫ β) (x : ι) (y : μ) :
    (defectOnGens f dK dL α β x y).val =
      (liftedMapDefect f dK dL α β).hom (Finsupp.single x (1 : R')) y := by
  have hz := congrArg (fun z : μ →₀ R ↦ z y)
    (reduceFree_liftedMapDefect f dK dL α β h (Finsupp.single x (1 : R')))
  change f ((liftedMapDefect f dK dL α β).hom (Finsupp.single x (1 : R')) y) = 0 at hz
  simp [defectOnGens, coeffToKer, hz]

/-- The algebraic identity underlying the defect homotopy: the difference between
the two curvature maps is the differential of the lifted commutativity defect. -/
private theorem curvature_defect_identity {A B C D E F : ModuleCat.{u} R'}
    (dK : A ⟶ B) (eK : B ⟶ C) (dL : D ⟶ E) (eL : E ⟶ F)
    (α : A ⟶ D) (β : B ⟶ E) (γ : C ⟶ F) :
    α ≫ (dL ≫ eL) - (dK ≫ eK) ≫ γ =
      (α ≫ dL - dK ≫ β) ≫ eL + dK ≫ (β ≫ eL - eK ≫ γ) := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  abel

/-- The single complex `I[0]` associated to the kernel of a square-zero extension. -/
abbrev kernelSingle (f : R' →+* R) [f.IsSquareZeroExtension] :
    DerivedCategory (ModuleCat.{u} R) :=
  (singleFunctor (ModuleCat.{u} R) (0 : ℤ)).obj (kernelModule f)

/-- The cochain complex `I[0]` associated to the kernel of a square-zero extension. -/
private abbrev kernelSingleComplex (f : R' →+* R) [f.IsSquareZeroExtension] :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} R) (up ℤ) (0 : ℤ)).obj (kernelModule f)

/-- The shifted derived tensor `(K ⊗[R]^L I[0])⟦2⟧`. -/
abbrev tensorKernelShift (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (ModuleCat.{u} R) :=
  (K ⊗[R]^L kernelSingle f)⟦(2 : ℤ)⟧

/-- The map `(α ⊗ id_{I[0]})⟦2⟧` induced by a morphism of derived modules. -/
def tensorKernelShiftMap (f : R' →+* R) [f.IsSquareZeroExtension]
    {K L : DerivedCategory (ModuleCat.{u} R)} (α : K ⟶ L) :
    tensorKernelShift f K ⟶ tensorKernelShift f L :=
  (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
    ((DerivedTensor.Right.functor (kernelSingle f)).map α)

/-- A chosen integer witnessing that a derived object is cohomologically bounded above. -/
private def isBoundedAboveBound (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) : ℤ :=
  Classical.choose hK

/-- The chosen cohomological upper bound bounds the object. -/
private instance instIsLE_isBoundedAboveBound (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) :
    K.IsLE (isBoundedAboveBound K hK) :=
  Classical.choose_spec hK

/-- A cochain preimage inherits the derived object's cohomological upper bound. -/
private instance instObjPreimage_isLE (K : DerivedCategory (ModuleCat.{u} R)) {n : ℤ}
    [K.IsLE n] :
    (DerivedCategory.Q.objPreimage K).IsLE n :=
  (DerivedCategory.isLE_Q_obj_iff (DerivedCategory.Q.objPreimage K) n).mp
    (DerivedCategory.TStructure.t.isLE_of_iso
      (DerivedCategory.Q.objObjPreimageIso K).symm n)

/-- A bounded-above cochain representative of a derived object, obtained by truncating a
chosen preimage. -/
private def boundedRepresentative (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (DerivedCategory.Q.objPreimage K).truncLE (isBoundedAboveBound K hK)

/-- One degree of a bounded-above termwise-free replacement: free generators, the comparison
to the original complex, and the cochain differential as a map of free modules. -/
private abbrev FreeReplacementStage (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (k : ℕ) :=
  Σ ι : Type u, Σ κ : Type u,
    (ModuleCat.Free.obj.{u, u} R ι ⟶ K.X (a + 1 - k)) ×
      (ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)

/-- Degree identity used to compare `K.X a` with the `k = 1` stage target. -/
private theorem freeReplacement_stage1_deg (a : ℤ) : a = a + 1 - (1 : ℕ) := by omega

/-- Degree identity aligning the pullback target with the previous stage comparison. -/
private theorem freeReplacement_pullbackDeg (a : ℤ) (k : ℕ) :
    a + 1 - ((k + 1 : ℕ) : ℤ) = a - (k + 1 : ℕ) + 1 := by omega

/-- Degree identity aligning the new stage comparison with the pullback source. -/
private theorem freeReplacement_toKDeg (a : ℤ) (k : ℕ) :
    a - (k + 1 : ℕ) = a + 1 - ((k + 2 : ℕ) : ℤ) := by omega

/-- Construct the next lower free stage from the pullback of the original differential
against the comparison on the kernel of the previous stage's differential. -/
private def FreeReplacementStage.descend (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    {k : ℕ} (prev : FreeReplacementStage K a (k + 1)) : FreeReplacementStage K a (k + 2) :=
  let i : ℤ := a - (k + 1 : ℕ)
  let kerToK := kernel.ι prev.2.2.2 ≫ prev.2.2.1 ≫
    eqToHom (congrArg K.X (freeReplacement_pullbackDeg a k))
  let W := pullback (K.d i (i + 1)) kerToK
  ⟨(W : Type u), prev.1,
    ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun x : (W : Type u) ↦ x) ≫
      pullback.fst (K.d i (i + 1)) kerToK ≫
      eqToHom (congrArg K.X (freeReplacement_toKDeg a k)),
    ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun x : (W : Type u) ↦ x) ≫
      pullback.snd (K.d i (i + 1)) kerToK ≫ kernel.ι prev.2.2.2⟩

/-- Termwise-free replacement data in offset `k` below the bound, constructed by descending
induction so that each differential lands in the kernel of the next. -/
private def freeReplacementStage (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (k : ℕ) → FreeReplacementStage K a k
  | 0 =>
    ⟨PEmpty.{u + 1}, PEmpty.{u + 1}, 0, 0⟩
  | 1 =>
    ⟨(K.X a : Type u), PEmpty.{u + 1},
      ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun x : (K.X a : Type u) ↦ x) ≫
        eqToHom (congrArg K.X (freeReplacement_stage1_deg a)), 0⟩
  | k + 2 =>
    FreeReplacementStage.descend K a (freeReplacementStage K a (k + 1))

/-- The `ℕ`-offset of cohomological degree `n` relative to the bound `a`. -/
private def freeReplacementOffset (a n : ℤ) : ℕ :=
  Int.toNat (a + 1 - n)

/-- Generating type of the termwise-free replacement in degree `n`. -/
private def freeReplacementGens (K : CochainComplex (ModuleCat.{u} R) ℤ) (a n : ℤ) : Type u :=
  (freeReplacementStage K a (freeReplacementOffset a n)).1

/-- The generating type one degree higher in the free replacement agrees with the generating
type of the next cohomological degree. -/
private theorem freeReplacement_gensHigher_eq (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ)
    (hij : i + 1 = j) :
    (freeReplacementStage K a (freeReplacementOffset a i)).2.1 =
      freeReplacementGens K a j := by
  have ho : freeReplacementOffset a j + 1 = freeReplacementOffset a i ∨
      (freeReplacementOffset a i = 0 ∧ freeReplacementOffset a j = 0) := by
    dsimp [freeReplacementOffset]
    omega
  rcases ho with ho | ⟨hi, hj⟩
  · unfold freeReplacementGens
    rw [← ho]
    generalize freeReplacementOffset a j = k
    cases k with
    | zero => rfl
    | succ k => rfl
  · unfold freeReplacementGens
    rw [hi, hj]
    rfl

/-- Adjacent stage differentials compose to zero: a descended differential factors
through the kernel of the preceding one. The degree transports only identify free generators. -/
private theorem freeReplacementStage_d_comp_d (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (a : ℤ) (p q t : ℕ)
    (hpq : q + 1 = p ∨ (p = 0 ∧ q = 0))
    (hqt : t + 1 = q ∨ (q = 0 ∧ t = 0))
    (e : (freeReplacementStage K a p).2.1 = (freeReplacementStage K a q).1)
    (e' : (freeReplacementStage K a q).2.1 = (freeReplacementStage K a t).1) :
    ((freeReplacementStage K a p).2.2.2 ≫
      eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)) ≫
      (freeReplacementStage K a q).2.2.2 ≫
      eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e') = 0 := by
  rcases hpq with hpq | ⟨rfl, rfl⟩
  · subst p
    rcases hqt with hqt | ⟨rfl, rfl⟩
    · subst q
      simp [freeReplacementStage, FreeReplacementStage.descend, Category.assoc]
      rfl
    · simp [freeReplacementStage]
      rfl
  · simp [freeReplacementStage]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The bounded-above termwise-free cochain complex replacing `K`. -/
private def freeReplacement (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.Free.obj.{u, u} R (freeReplacementGens K a n)
  d i j :=
    if hij : i + 1 = j then
      (freeReplacementStage K a (freeReplacementOffset a i)).2.2.2 ≫
        eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι)
          (freeReplacement_gensHigher_eq K a i j hij))
    else 0
  shape i j hij := by
    exact dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    simp only [dif_pos hij, dif_pos hjk]
    apply freeReplacementStage_d_comp_d (e := freeReplacement_gensHigher_eq K a i j hij)
      (e' := freeReplacement_gensHigher_eq K a j k hjk)
    · dsimp [freeReplacementOffset]
      omega
    · dsimp [freeReplacementOffset]
      omega

/-- The offset description of degree `n` recovers `n` after subtracting from `a + 1`,
provided `n ≤ a + 1`. -/
private theorem freeReplacement_degree_eq (a n : ℤ) (hn : n ≤ a + 1) :
    a + 1 - freeReplacementOffset a n = n := by
  simp only [freeReplacementOffset, Int.toNat_of_nonneg (by omega : 0 ≤ a + 1 - n)]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- At a descended stage the comparison square is precisely the pullback square.
The equalities only transport the displayed cohomological degrees. -/
private theorem freeReplacementStage_comm
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (p q : ℕ)
    (hpq : p = q + 1) (hq : 0 < q) (i j : ℤ)
    (hi : a + 1 - (p : ℤ) = i) (hj : a + 1 - (q : ℤ) = j)
    (e : (freeReplacementStage K a p).2.1 = (freeReplacementStage K a q).1) :
    (freeReplacementStage K a p).2.2.2 ≫
        eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e) ≫
        (freeReplacementStage K a q).2.2.1 ≫ eqToHom (congrArg K.X hj) =
      (freeReplacementStage K a p).2.2.1 ≫ eqToHom (congrArg K.X hi) ≫
        K.d i j := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q = k + 1 := ⟨q - 1, by omega⟩
  subst hk
  subst hpq
  have hi' : i = a - (k + 1 : ℕ) := by omega
  have hj' : j = a - (k + 1 : ℕ) + 1 := by omega
  subst hi'
  subst hj'
  simp only [freeReplacementStage, FreeReplacementStage.descend,
    eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans_assoc]
  simpa only [Category.assoc] using congrArg
    (fun φ ↦ (show ModuleCat.Free.obj.{u, u} R _ ⟶ _ from
      ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun x ↦ x)) ≫ φ)
    (pullback.condition (f := K.d (a - (k + 1 : ℕ)) (a - (k + 1 : ℕ) + 1))
      (g := kernel.ι (freeReplacementStage K a (k + 1)).2.2.2 ≫
        (freeReplacementStage K a (k + 1)).2.2.1 ≫
        eqToHom (congrArg K.X (freeReplacement_pullbackDeg a k)))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Comparison from the termwise-free replacement to the original bounded-above complex.
In degrees `n > a + 1` both sides vanish, so the component is the zero map. -/
private def freeReplacementComparison (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    [hbound : K.IsStrictlyLE a] :
    freeReplacement K a ⟶ K where
  f n :=
    if hn : n ≤ a + 1 then
      (freeReplacementStage K a (freeReplacementOffset a n)).2.2.1 ≫
        eqToHom (congrArg K.X (freeReplacement_degree_eq a n hn))
    else
      0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hj : j ≤ a
    · have hi : i ≤ a + 1 := by omega
      have hj' : j ≤ a + 1 := by omega
      have ho : 0 < freeReplacementOffset a j := by
        dsimp [freeReplacementOffset]
        omega
      have hstep : freeReplacementOffset a i = freeReplacementOffset a j + 1 := by
        dsimp [freeReplacementOffset]
        omega
      dsimp only [freeReplacement]
      rw [dif_pos hij, dif_pos hj', dif_pos hi]
      have e := freeReplacement_gensHigher_eq K a i j hij
      unfold freeReplacementGens at e
      simpa only [Category.assoc] using
        (freeReplacementStage_comm K a _ _ hstep ho i j
          (freeReplacement_degree_eq a i hi) (freeReplacement_degree_eq a j hj') e).symm
    · exact (K.isZero_of_isStrictlyLE a j (by omega)).eq_of_tgt _ _

/-- The free cover evaluates a basis vector at its label. This uses the explicit
`Finsupp` map, independently of the free functor's adjunction laws. -/
private theorem freeReplacement_cover_single (M : ModuleCat.{u} R) (x : M) :
    (ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun y : M ↦ y)).hom
      (Finsupp.single x 1) = x := by
  classical
  change (Finsupp.lift M R M fun y ↦ y) (Finsupp.single x 1) = x
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- A compatible vector and kernel element lift through the free cover of their pullback. -/
private theorem freeReplacement_pullback_lift {A B P Q : ModuleCat.{u} R}
    (δ : A ⟶ B) (π : P ⟶ B) (d : P ⟶ Q) (x : A) (z : P)
    (hz : d.hom z = 0) (hx : δ.hom x = π.hom z) :
    let g := kernel.ι d ≫ π
    let W : ModuleCat.{u} R := pullback δ g
    let cover : ModuleCat.Free.obj.{u, u} R (W : Type u) ⟶ W :=
      ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun y : W ↦ y)
    ∃ y : ModuleCat.Free.obj.{u, u} R (W : Type u),
      (cover ≫ pullback.fst δ g).hom y = x ∧
      (cover ≫ pullback.snd δ g ≫ kernel.ι d).hom y = z := by
  let z' : (kernel d : ModuleCat.{u} R) := (ModuleCat.kernelIsoKer d).inv.hom ⟨z, hz⟩
  have hz' : (kernel.ι d).hom z' = z := by
    change ((ModuleCat.kernelIsoKer d).inv ≫ kernel.ι d).hom ⟨z, hz⟩ = z
    rw [ModuleCat.kernelIsoKer_inv_kernel_ι]
    rfl
  let g := kernel.ι d ≫ π
  have hx' : δ x = g z' := by
    change _ = π.hom ((kernel.ι d).hom z')
    rw [hz']
    exact hx
  let w := Concrete.pullbackMk δ g x z' hx'
  let W : ModuleCat.{u} R := pullback δ g
  let cover : ModuleCat.Free.obj.{u, u} R (W : Type u) ⟶ W :=
    ModuleCat.Free.desc.{u, u} R (TypeCat.ofHom fun y : W ↦ y)
  have hcover : cover.hom (Finsupp.single w 1) = w := freeReplacement_cover_single W w
  refine ⟨Finsupp.single w 1, ?_, ?_⟩
  · change (pullback.fst δ g).hom (cover.hom (Finsupp.single w 1)) = x
    rw [hcover]
    exact Concrete.pullbackMk_fst _ _ x z' hx'
  · change (kernel.ι d).hom
      ((pullback.snd δ g).hom (cover.hom (Finsupp.single w 1))) = z
    rw [hcover, Concrete.pullbackMk_snd]
    exact hz'

set_option backward.isDefEq.respectTransparency false in
/-- A compatible pair consisting of an original vector and a cycle at the previous
stage lifts to a basis vector labelled by that pair in the descending pullback. -/
private theorem freeReplacementStage_lift
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (k : ℕ)
    (x : K.X (a - (k + 1 : ℕ)))
    (z : ModuleCat.Free.obj.{u, u} R (freeReplacementStage K a (k + 1)).1)
    (hz : (freeReplacementStage K a (k + 1)).2.2.2.hom z = 0)
    (hx : (K.d (a - (k + 1 : ℕ)) (a - (k + 1 : ℕ) + 1)).hom x =
      ((freeReplacementStage K a (k + 1)).2.2.1 ≫
        eqToHom (congrArg K.X (freeReplacement_pullbackDeg a k))).hom z) :
    ∃ y : ModuleCat.Free.obj.{u, u} R (freeReplacementStage K a (k + 2)).1,
      ((freeReplacementStage K a (k + 2)).2.2.1 ≫
        eqToHom (congrArg K.X (freeReplacement_toKDeg a k).symm)).hom y = x ∧
      (freeReplacementStage K a (k + 2)).2.2.2.hom y = z := by
  simpa only [freeReplacementStage, FreeReplacementStage.descend, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id] using
    freeReplacement_pullback_lift
      (K.d (a - (k + 1 : ℕ)) (a - (k + 1 : ℕ) + 1))
      ((freeReplacementStage K a (k + 1)).2.2.1 ≫
        eqToHom (congrArg K.X (freeReplacement_pullbackDeg a k)))
      (freeReplacementStage K a (k + 1)).2.2.2 x z hz hx

/-- A homology class of a module short complex vanishes exactly when its cycle is
a boundary. -/
private theorem freeReplacement_homologyπ_eq_zero_iff
    (S : ShortComplex (ModuleCat.{u} R)) (x : S.cycles) :
    S.homologyπ x = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles x := by
  have hι := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  calc
    S.homologyπ x = 0 ↔ S.homologyι (S.homologyπ x) = 0 := by
      rw [← map_zero S.homologyι.hom]
      exact hι.eq_iff.symm
    _ ↔ S.pOpcycles (S.iCycles x) = 0 := by
      change (S.homologyπ ≫ S.homologyι) x = 0 ↔ _
      rw [S.homology_π_ι]
      rfl
    _ ↔ ∃ y : S.X₁, S.f y = S.iCycles x :=
      S.moduleCat_pOpcycles_eq_zero_iff _

/-- Exact lifting of cycles and detection of boundaries imply an isomorphism on
the usual homology objects of module short complexes. -/
private theorem freeReplacement_quasiIso_of_lifts
    {S T : ShortComplex (ModuleCat.{u} R)} (φ : S ⟶ T)
    (hsurj : ∀ y : T.X₂, T.g y = 0 →
      ∃ x : S.X₂, S.g x = 0 ∧ φ.τ₂ x = y)
    (hinj : ∀ x : S.X₂, S.g x = 0 →
      (∃ y : T.X₁, T.f y = φ.τ₂ x) → ∃ z : S.X₁, S.f z = x) :
    ShortComplex.QuasiIso φ := by
  haveI : Mono (ShortComplex.homologyMap φ) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro h hh
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance h
    apply (freeReplacement_homologyπ_eq_zero_iff S x).mpr
    apply hinj (S.iCycles x)
    · change (S.iCycles ≫ S.g).hom x = 0
      rw [S.iCycles_g]
      rfl
    · have hnat := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) x
      obtain ⟨y, hy⟩ := (freeReplacement_homologyπ_eq_zero_iff T
        (ShortComplex.cyclesMap φ x)).mp (hnat.symm.trans hh)
      exact ⟨y, hy.trans (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) x)⟩
  haveI : Epi (ShortComplex.homologyMap φ) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro h
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance h
    obtain ⟨x, hx, hxy⟩ := hsurj (T.iCycles y)
      (by
        change (T.iCycles ≫ T.g).hom y = 0
        rw [T.iCycles_g]
        rfl)
    let x' := S.cyclesMk x hx
    have hx' : S.iCycles x' = x := S.i_cyclesMk x hx
    have hxy' : ShortComplex.cyclesMap φ x' = y := by
      apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
      change (ShortComplex.cyclesMap φ ≫ T.iCycles) x' = T.iCycles y
      rw [ShortComplex.cyclesMap_i]
      simpa only [ConcreteCategory.comp_apply, hx'] using hxy
    refine ⟨S.homologyπ x', ?_⟩
    change (S.homologyπ ≫ ShortComplex.homologyMap φ) x' = T.homologyπ y
    rw [ShortComplex.homologyπ_naturality]
    simpa only [ConcreteCategory.comp_apply, hxy']
  exact ⟨isIso_of_mono_of_epi _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pullback lifting property transported to any two adjacent stage degrees. -/
private theorem freeReplacementStage_lift_of_degrees
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (p q : ℕ)
    (hpq : p = q + 1) (hq : 0 < q) (i j : ℤ)
    (hi : a + 1 - (p : ℤ) = i) (hj : a + 1 - (q : ℤ) = j)
    (e : (freeReplacementStage K a p).2.1 = (freeReplacementStage K a q).1)
    (x : K.X i) (z : ModuleCat.Free.obj.{u, u} R (freeReplacementStage K a q).1)
    (hz : (freeReplacementStage K a q).2.2.2.hom z = 0)
    (hx : (K.d i j).hom x =
      ((freeReplacementStage K a q).2.2.1 ≫ eqToHom (congrArg K.X hj)).hom z) :
    ∃ y : ModuleCat.Free.obj.{u, u} R (freeReplacementStage K a p).1,
      ((freeReplacementStage K a p).2.2.1 ≫ eqToHom (congrArg K.X hi)).hom y = x ∧
      ((freeReplacementStage K a p).2.2.2 ≫
        eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)).hom y = z := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q = k + 1 := ⟨q - 1, by omega⟩
  subst hk
  have hp : p = k + 2 := by omega
  subst hp
  have hi' : i = a - (k + 1 : ℕ) := by omega
  have hj' : j = a - (k + 1 : ℕ) + 1 := by omega
  subst hi'
  subst hj'
  obtain ⟨y, hy, hy'⟩ := freeReplacementStage_lift K a k x z hz hx
  refine ⟨y, hy, ?_⟩
  change (freeReplacementStage K a (k + 2)).2.2.2.hom y = z
  exact hy'

set_option backward.isDefEq.respectTransparency false in
/-- Below the top degree, the free replacement lifts every compatible pair of
an original vector and a cycle one degree higher. -/
private theorem freeReplacement_lift
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ) [K.IsStrictlyLE a]
    (hij : i + 1 = j) (hi : i < a) (x : K.X i) (z : (freeReplacement K a).X j)
    (hz : ((freeReplacement K a).d j (j + 1)).hom z = 0)
    (hx : (K.d i j).hom x = ((freeReplacementComparison K a).f j).hom z) :
    ∃ y : (freeReplacement K a).X i,
      ((freeReplacementComparison K a).f i).hom y = x ∧
      ((freeReplacement K a).d i j).hom y = z := by
  have hz' : (freeReplacementStage K a (freeReplacementOffset a j)).2.2.2.hom z = 0 := by
    let e := freeReplacement_gensHigher_eq K a j (j + 1) rfl
    dsimp only [freeReplacement] at hz
    rw [dif_pos rfl] at hz
    change (eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)).hom
      ((freeReplacementStage K a (freeReplacementOffset a j)).2.2.2.hom z) = 0 at hz
    apply (ModuleCat.mono_iff_injective
      (eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e))).mp
      inferInstance
    change (eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)).hom
      ((freeReplacementStage K a (freeReplacementOffset a j)).2.2.2.hom z) =
        (eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)).hom 0
    rw [map_zero]
    exact hz
  have hi' : i ≤ a + 1 := by omega
  have hj' : j ≤ a + 1 := by omega
  have hq : 0 < freeReplacementOffset a j := by dsimp [freeReplacementOffset]; omega
  have hpq : freeReplacementOffset a i = freeReplacementOffset a j + 1 := by
    dsimp [freeReplacementOffset]
    omega
  dsimp only [freeReplacementComparison] at hx
  rw [dif_pos hj'] at hx
  dsimp only [freeReplacement, freeReplacementComparison]
  rw [dif_pos hi', dif_pos hij]
  have e := freeReplacement_gensHigher_eq K a i j hij
  unfold freeReplacementGens at e
  exact freeReplacementStage_lift_of_degrees K a _ _ hpq hq i j
    (freeReplacement_degree_eq a i hi') (freeReplacement_degree_eq a j hj') e x z hz' hx

/-- At stage one, the comparison is the free cover of the top original term. -/
private theorem freeReplacementStage_lift_top
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (p : ℕ) (hp : p = 1)
    (i : ℤ) (hi : a + 1 - (p : ℤ) = i) (x : K.X i) :
    ∃ y : ModuleCat.Free.obj.{u, u} R (freeReplacementStage K a p).1,
      (freeReplacementStage K a p).2.2.2.hom y = 0 ∧
      ((freeReplacementStage K a p).2.2.1 ≫ eqToHom (congrArg K.X hi)).hom y = x := by
  subst p
  have hi' : i = a := by omega
  subst hi'
  simp only [freeReplacementStage, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  exact ⟨Finsupp.single x 1, rfl, freeReplacement_cover_single _ x⟩

set_option backward.isDefEq.respectTransparency false in
/-- At the upper bound the free cover lifts every vector and its differential is zero. -/
private theorem freeReplacement_lift_top
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [K.IsStrictlyLE a] (x : K.X a) :
    ∃ y : (freeReplacement K a).X a,
      ((freeReplacement K a).d a (a + 1)).hom y = 0 ∧
      ((freeReplacementComparison K a).f a).hom y = x := by
  have h₀ : freeReplacementOffset a a = 1 := by dsimp [freeReplacementOffset]; omega
  have ha : a ≤ a + 1 := by omega
  obtain ⟨y, hy, hy'⟩ := freeReplacementStage_lift_top K a _ h₀ a
    (freeReplacement_degree_eq a a ha) x
  refine ⟨y, ?_, ?_⟩
  · dsimp only [freeReplacement]
    rw [dif_pos rfl]
    let e := freeReplacement_gensHigher_eq K a a (a + 1) rfl
    change (eqToHom (congrArg (fun ι : Type u ↦ ModuleCat.Free.obj.{u, u} R ι) e)).hom
      ((freeReplacementStage K a (freeReplacementOffset a a)).2.2.2.hom y) = 0
    rw [hy]
    exact map_zero _
  · dsimp only [freeReplacementComparison]
    rw [dif_pos ha]
    exact hy'

/-- The free comparison is a quasi-isomorphism for a strictly bounded-above input. -/
private theorem quasiIso_freeReplacementComparison
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [hbound : K.IsStrictlyLE a] :
    QuasiIso (freeReplacementComparison K a) := by
  constructor
  intro i
  rw [quasiIsoAt_iff' (freeReplacementComparison K a) (i - 1) i (i + 1)
    (by simp) (by simp)]
  apply freeReplacement_quasiIso_of_lifts
  · intro y hy
    change (K.d i (i + 1)).hom y = 0 at hy
    change ∃ x : (freeReplacement K a).X i,
      ((freeReplacement K a).d i (i + 1)).hom x = 0 ∧
      ((freeReplacementComparison K a).f i).hom x = y
    rcases lt_trichotomy i a with hi | rfl | hi
    · obtain ⟨x, hx, hx'⟩ := freeReplacement_lift K a i (i + 1) rfl hi y 0
        (by simp) (by simpa using hy)
      exact ⟨x, hx', hx⟩
    · exact freeReplacement_lift_top K _ y
    · haveI : Subsingleton (K.X i) :=
        ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE a i hi)
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
  · intro x hx ⟨y, hy⟩
    change ((freeReplacement K a).d i (i + 1)).hom x = 0 at hx
    change (K.d (i - 1) i).hom y = ((freeReplacementComparison K a).f i).hom x at hy
    change ∃ z : (freeReplacement K a).X (i - 1),
      ((freeReplacement K a).d (i - 1) i).hom z = x
    by_cases hi : i ≤ a
    · obtain ⟨z, _, hz⟩ := freeReplacement_lift K a (i - 1) i (by omega) (by omega)
        y x hx hy
      exact ⟨z, hz⟩
    · have ho : freeReplacementOffset a i = 0 := by dsimp [freeReplacementOffset]; omega
      haveI : Subsingleton ((freeReplacement K a).X i) := by
        change Subsingleton (freeReplacementGens K a i →₀ R)
        unfold freeReplacementGens
        rw [ho]
        change Subsingleton (PEmpty.{u + 1} →₀ R)
        infer_instance
      exact ⟨0, Subsingleton.elim _ _⟩

/-- Reverse the localization of the actual free comparison. -/
private def freeReplacementComparisonDerivedInv
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) [hbound : K.IsStrictlyLE a] :
    DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (freeReplacement K a) :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    (freeReplacementComparison K a) (quasiIso_freeReplacementComparison K a)).inv

/-- The displayed free replacement vanishes above the chosen bound, without any
boundedness assumption on the input complex. -/
private theorem freeReplacement_isStrictlyLE
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (freeReplacement K a).IsStrictlyLE a := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have ho : freeReplacementOffset a i = 0 := by
    dsimp [freeReplacementOffset]
    omega
  change IsZero (ModuleCat.Free.obj.{u, u} R (freeReplacementGens K a i))
  have hg : freeReplacementGens K a i = PEmpty.{u + 1} := by
    unfold freeReplacementGens
    rw [ho]
    rfl
  rw [hg]
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

/-- Every term is free on the explicitly constructed generating type.
There is no finite-rank condition on the generators. -/
private theorem freeReplacement_termwiseFree
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    Module.Free R ((freeReplacement K a).X i) := by
  change Module.Free R (freeReplacementGens K a i →₀ R)
  infer_instance

/-- Algebraic freeness supplies the categorical termwise-flatness predicate. -/
private theorem freeReplacement_isTermwiseFlat
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    HomologicalComplex.IsTermwiseFlat (freeReplacement K a) := by
  intro i
  haveI := freeReplacement_termwiseFree K a i
  exact ModuleCat.isFlat_of_moduleFlat ((freeReplacement K a).X i)

/-- The displayed bounded-above termwise-free replacement is K-flat. -/
private theorem freeReplacement_isKFlat (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (freeReplacement K a).IsKFlat := by
  exact CochainComplex.isKFlat_of_boundedAbove_of_flat _
    ⟨a, freeReplacement_isStrictlyLE K a⟩ (freeReplacement_isTermwiseFlat K a)

set_option backward.isDefEq.respectTransparency false in
/-- Bounded-above termwise freeness also makes the displayed replacement K-projective. -/
private theorem freeReplacement_isKProjective
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (freeReplacement K a).IsKProjective := by
  letI := freeReplacement_isStrictlyLE K a
  letI : ∀ i, Module.Free R ((freeReplacement K a).X i) := freeReplacement_termwiseFree K a
  letI : ∀ i, CategoryTheory.Projective ((freeReplacement K a).X i) := fun i ↦ by infer_instance
  exact CochainComplex.isKProjective_of_projective (freeReplacement K a) a

set_option backward.isDefEq.respectTransparency false in
/-- Every derived morphism out of the displayed bounded-above free model is represented
by an actual cochain map. The representatives are obtained only inside this Prop proof. -/
private theorem freeReplacement_hom_surjective
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    Function.Surjective (DerivedCategory.Q.map :
      (freeReplacement K a ⟶ L) →
        (DerivedCategory.Q.obj (freeReplacement K a) ⟶ DerivedCategory.Q.obj L)) := by
  letI := freeReplacement_isKProjective K a
  intro α
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (freeReplacement K a)
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj L)).surjective
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (freeReplacement K a) ≫ α ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app L)
  obtain ⟨γ, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map_surjective β
  refine ⟨γ, ?_⟩
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app L)).1
  rw [DerivedCategory.quotientCompQhIso_inv_naturality, hβ]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor extension of the free replacement, in the original (possibly infinite) bases. -/
private def freeReplacementBaseChange {S : Type u} [CommRing S] (σ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    CochainComplex (ModuleCat.{u} S) ℤ where
  X i := ModuleCat.Free.obj.{u, u} S (freeReplacementGens K a i)
  d i j := freeBaseChangeMap σ ((freeReplacement K a).d i j)
  shape i j hij := by
    rw [(freeReplacement K a).shape i j hij, freeBaseChangeMap_zero]
  d_comp_d' i j k _ _ := by
    rw [← freeBaseChangeMap_comp, (freeReplacement K a).d_comp_d, freeBaseChangeMap_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The displayed base-changed complex is the actual tensor extension of `P`,
via the explicit tensor/Finsupp isomorphisms in every degree. -/
private def freeReplacementBaseChangeIso {S : Type u} [CommRing S] (σ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    ((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj (freeReplacement K a) ≅
      freeReplacementBaseChange σ K a :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ freeBaseChangeIso σ (freeReplacementGens K a i))
    (fun i j _ ↦ (freeBaseChangeIso_naturality σ ((freeReplacement K a).d i j)).symm)

/-- The tensor-extended model is still termwise free in the same arbitrary bases. -/
private theorem freeReplacementBaseChange_termwiseFree {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    Module.Free S ((freeReplacementBaseChange σ K a).X i) := by
  change Module.Free S (freeReplacementGens K a i →₀ S)
  infer_instance

/-- Tensor extension preserves the displayed upper bound without requiring flatness. -/
private theorem freeReplacementBaseChange_isStrictlyLE {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (freeReplacementBaseChange σ K a).IsStrictlyLE a := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have ho : freeReplacementOffset a i = 0 := by
    dsimp [freeReplacementOffset]
    omega
  change IsZero (ModuleCat.Free.obj.{u, u} S (freeReplacementGens K a i))
  have hg : freeReplacementGens K a i = PEmpty.{u + 1} := by
    unfold freeReplacementGens
    rw [ho]
    rfl
  rw [hg]
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

/-- The tensor-extended free model is K-flat, with no finite-rank assumption. -/
private theorem freeReplacementBaseChange_isKFlat {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (freeReplacementBaseChange σ K a).IsKFlat := by
  apply CochainComplex.isKFlat_of_boundedAbove_of_flat _
    ⟨a, freeReplacementBaseChange_isStrictlyLE σ K a⟩
  intro i
  haveI := freeReplacementBaseChange_termwiseFree σ K a i
  exact ModuleCat.isFlat_of_moduleFlat ((freeReplacementBaseChange σ K a).X i)

set_option backward.isDefEq.respectTransparency false in
/-- The specified scalar-extension counit is invertible on the bounded-above
free replacement because it is K-projective. No finite-rank premise is used. -/
private theorem freeReplacement_scalarCounit_isIso {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    IsIso ((Functor.LeftDerived.Homotopy.cochainCounit
      (ModuleCat.extendScalars σ)).app (freeReplacement K a)) := by
  let F := ModuleCat.extendScalars σ
  have hcomp := @Functor.KProjective.computesAt _ _ _ _ _
    (Functor.Homotopy.toDerived F) (freeReplacement K a)
    (freeReplacement_isKProjective K a)
  have hiso := Functor.LeftDerived.ComputesAt.isIso_app
    (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))
    DerivedCategory.Qh (ModuleCat.derivedExtensionOfScalars σ)
    (Functor.LeftDerived.Homotopy.counit F)
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj (freeReplacement K a))
    hcomp (Functor.LeftDerived.Homotopy.isLeftDerived F)
  dsimp only [Functor.LeftDerived.Homotopy.cochainCounit, NatTrans.comp_app]
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact hiso

/-- The actual tensor model computes derived scalar extension via the specified
counit and the explicit degreewise tensor/Finsupp isomorphism. -/
private def freeReplacementDerivedBaseChangeIso {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (ModuleCat.derivedExtensionOfScalars σ).obj
        (DerivedCategory.Q.obj (freeReplacement K a)) ≅
      DerivedCategory.Q.obj (freeReplacementBaseChange σ K a) :=
  CategoryTheory.IsIso.toIso (freeReplacement_scalarCounit_isIso σ K a) ≪≫
    DerivedCategory.Q.mapIso (freeReplacementBaseChangeIso σ K a)

/-- Convert a finitely supported `ker f`-valued function into an elementary tensor. -/
private def finsuppKerToTensor (f : R' →+* R) [f.IsSquareZeroExtension] {ι : Type u}
    : (ι →₀ RingHom.ker f) →ₗ[R] TensorProduct R (ι →₀ R) (RingHom.ker f) :=
  Finsupp.lsum R fun a ↦
    TensorProduct.mk R (ι →₀ R) (RingHom.ker f) (Finsupp.single a (1 : R))

/-- Embed `R^(ι) ⊗ I` into the lifted free module, coefficient by coefficient.
This is the concrete inclusion `I(R'^(ι)) → R'^(ι)`. -/
private def tensorKernelEmbedding (f : R' →+* R) [f.IsSquareZeroExtension] (ι : Type u) :
    TensorProduct R (ι →₀ R) (RingHom.ker f) →+ (ι →₀ R') := by
  classical
  exact (Finsupp.mapRange.addMonoidHom
    ({ toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      RingHom.ker f →+ R')).comp
    (TensorProduct.finsuppScalarLeft R (RingHom.ker f) ι).toLinearMap.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
/-- Equality after the concrete kernel inclusion detects equality of tensors. -/
private theorem tensorKernelEmbedding_injective (f : R' →+* R) [f.IsSquareZeroExtension]
    (ι : Type u) : Function.Injective (tensorKernelEmbedding f ι) := by
  classical
  intro x y h
  apply (TensorProduct.finsuppScalarLeft R (RingHom.ker f) ι).injective
  ext i
  exact congrArg (fun z : ι →₀ R' ↦ z i) h

set_option backward.isDefEq.respectTransparency false in
/-- Coefficients of the inclusion of an elementary tensor. -/
private theorem tensorKernelEmbedding_tmul (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι : Type u} (x : ι →₀ R) (z : RingHom.ker f) (i : ι) :
    tensorKernelEmbedding f ι (x ⊗ₜ[R] z) i = (x i • z).val := by
  simp [tensorKernelEmbedding]

set_option backward.isDefEq.respectTransparency false in
/-- The target scalar action on tensors becomes the source scalar action after inclusion. -/
private theorem tensorKernelEmbedding_smul (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι : Type u} (r : R') (t : TensorProduct R (ι →₀ R) (RingHom.ker f)) :
    tensorKernelEmbedding f ι (f r • t) = r • tensorKernelEmbedding f ι t := by
  classical
  ext i
  change ((TensorProduct.finsuppScalarLeft R (RingHom.ker f) ι) (f r • t) i).val = _
  rw [map_smul]
  change (f r • ((TensorProduct.finsuppScalarLeft R (RingHom.ker f) ι) t i)).val =
    r * ((TensorProduct.finsuppScalarLeft R (RingHom.ker f) ι) t i).val
  rw [smul_kernelModule_image]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The column-to-tensor map is inverse to the usual tensor/finitely-supported-functions
comparison, so it does not lose any kernel coefficients. -/
private theorem tensorKernelEmbedding_finsuppKerToTensor (f : R' →+* R)
    [f.IsSquareZeroExtension] {ι : Type u} (x : ι →₀ RingHom.ker f) (i : ι) :
    tensorKernelEmbedding f ι (finsuppKerToTensor f x) i = (x i).val := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j z =>
    simp only [finsuppKerToTensor, Finsupp.lsum_single, TensorProduct.mk_apply,
      tensorKernelEmbedding_tmul]
    by_cases h : j = i
    · subst j; simp
    · simp [Ne.symm h]

set_option backward.isDefEq.respectTransparency false in
/-- On a tensor of a reduced lifted vector with a kernel element the inclusion is just
multiplication in the lifted free module. -/
private theorem tensorKernelEmbedding_reduce_tmul (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι : Type u} (x : ι →₀ R') (z : RingHom.ker f) :
    tensorKernelEmbedding f ι (reduceFree f ι x ⊗ₜ[R] z) = z.val • x := by
  ext i
  rw [tensorKernelEmbedding_tmul]
  change (f (x i) • z).val = z.val * x i
  rw [smul_kernelModule_image]
  exact mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring a reduced free-module map with the identity of `I` agrees, under the
kernel inclusion, with applying its actual lifted matrix. -/
private theorem tensorKernelEmbedding_map (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ : Type u}
    (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (t : TensorProduct R (ι →₀ R) (RingHom.ker f)) :
    tensorKernelEmbedding f κ ((φ ▷ kernelModule f).hom t) =
      (liftFreeLinearMap f φ).hom (tensorKernelEmbedding f ι t) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x z =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | single i r =>
      obtain ⟨r', rfl⟩ := RingHom.IsSquareZeroExtension.surjective (f := f) r
      have hx : Finsupp.single i (f r') = reduceFree f ι (Finsupp.single i r') := by
        ext j
        simp [reduceFree, Finsupp.single_apply]
      rw [hx, ModuleCat.MonoidalCategory.whiskerRight_apply,
        ← reduceFree_liftFreeLinearMap, tensorKernelEmbedding_reduce_tmul,
        tensorKernelEmbedding_reduce_tmul, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The action on the kernel tensor depends only on the reduced matrix, so one
may use the pushed lift rather than the chosen coefficientwise lift. -/
private theorem tensorKernelEmbedding_map_of_lift (f : R' →+* R)
    [f.IsSquareZeroExtension] {ι κ : Type u}
    (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (Φ : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (hΦ : ∀ x, reduceFree f κ (Φ.hom x) = φ.hom (reduceFree f ι x))
    (t : TensorProduct R (ι →₀ R) (RingHom.ker f)) :
    tensorKernelEmbedding f κ ((φ ▷ kernelModule f).hom t) =
      Φ.hom (tensorKernelEmbedding f ι t) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x z =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | single i r =>
      obtain ⟨r', rfl⟩ := RingHom.IsSquareZeroExtension.surjective (f := f) r
      have hx : Finsupp.single i (f r') = reduceFree f ι (Finsupp.single i r') := by
        ext j
        simp [reduceFree, Finsupp.single_apply]
      rw [hx, ModuleCat.MonoidalCategory.whiskerRight_apply, ← hΦ,
        tensorKernelEmbedding_reduce_tmul, tensorKernelEmbedding_reduce_tmul, map_smul]

/-- Descend a matrix whose reduction is zero to a map with values in `I`. -/
private def kernelComponent (f : R' →+* R) [f.IsSquareZeroExtension] {ι κ : Type u}
    (ψ : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ) :
    ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ ⊗ kernelModule f :=
  ModuleCat.ofHom ((finsuppKerToTensor f).comp
    (Finsupp.lift (κ →₀ RingHom.ker f) R ι fun i ↦
      Finsupp.mapRange (coeffToKer f) (coeffToKer_zero f)
        (ψ.hom (Finsupp.single i (1 : R')))))

set_option backward.isDefEq.respectTransparency false in
/-- The descended matrix is the specified lifted matrix, after reduction and inclusion.
The zero-reduction hypothesis is explicit; no choices of a factorization are used. -/
private theorem tensorKernelEmbedding_kernelComponent (f : R' →+* R)
    [f.IsSquareZeroExtension] {ι κ : Type u}
    (ψ : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (hψ : ∀ x, reduceFree f κ (ψ.hom x) = 0) (x : ι →₀ R') :
    tensorKernelEmbedding f κ ((kernelComponent f ψ).hom (reduceFree f ι x)) = ψ.hom x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i r =>
    have hx : Finsupp.single i r = r • Finsupp.single i (1 : R') := by simp
    rw [hx, map_smulₛₗ, map_smul, tensorKernelEmbedding_smul, map_smul]
    congr 1
    have hr : reduceFree f ι (Finsupp.single i (1 : R')) = Finsupp.single i (1 : R) := by
      ext j
      simp [reduceFree, Finsupp.single_apply]
    rw [hr]
    change tensorKernelEmbedding f κ
      (finsuppKerToTensor f ((Finsupp.lift (κ →₀ RingHom.ker f) R ι _)
        (Finsupp.single i (1 : R)))) = _
    rw [Finsupp.lift_apply]
    simp only [Finsupp.sum_single_index, zero_smul, one_smul]
    ext j
    rw [tensorKernelEmbedding_finsuppKerToTensor]
    have hz := congrArg (fun z : κ →₀ R ↦ z j) (hψ (Finsupp.single i 1))
    change f (ψ.hom (Finsupp.single i 1) j) = 0 at hz
    simp [coeffToKer, hz]

set_option backward.isDefEq.respectTransparency false in
/-- For arbitrary lifts `D,E`, the curvature changes by the two terms of the
homotopy obtained from their differences with the chosen lifts. -/
private theorem curvatureComponent_change_lifts (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (D : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (E : ModuleCat.Free.obj.{u, u} R' κ ⟶ ModuleCat.Free.obj.{u, u} R' ν)
    (hD : ∀ x, reduceFree f κ (D.hom x) = d.hom (reduceFree f ι x))
    (hE : ∀ x, reduceFree f ν (E.hom x) = e.hom (reduceFree f κ x))
    (hde : d ≫ e = 0) :
    kernelComponent f (D ≫ E) =
      kernelComponent f (liftFreeLinearMap f d ≫ liftFreeLinearMap f e) +
        kernelComponent f (D - liftFreeLinearMap f d) ≫ (e ▷ kernelModule f) +
        d ≫ kernelComponent f (E - liftFreeLinearMap f e) := by
  have hDz : ∀ x, reduceFree f κ ((D - liftFreeLinearMap f d).hom x) = 0 := by
    intro x
    change reduceFree f κ (D.hom x - (liftFreeLinearMap f d).hom x) = 0
    rw [map_sub, hD, reduceFree_liftFreeLinearMap, sub_self]
  have hEz : ∀ x, reduceFree f ν ((E - liftFreeLinearMap f e).hom x) = 0 := by
    intro x
    change reduceFree f ν (E.hom x - (liftFreeLinearMap f e).hom x) = 0
    rw [map_sub, hE, reduceFree_liftFreeLinearMap, sub_self]
  have hDEz : ∀ x, reduceFree f ν ((D ≫ E).hom x) = 0 := by
    intro x
    change reduceFree f ν (E.hom (D.hom x)) = 0
    rw [hE, hD]
    exact congrArg (fun φ ↦ φ.hom (reduceFree f ι x)) hde
  have hdez : ∀ x, reduceFree f ν
      ((liftFreeLinearMap f d ≫ liftFreeLinearMap f e).hom x) = 0 := by
    intro x
    change reduceFree f ν ((liftFreeLinearMap f e).hom ((liftFreeLinearMap f d).hom x)) = 0
    rw [reduceFree_liftFreeLinearMap, reduceFree_liftFreeLinearMap]
    exact congrArg (fun φ ↦ φ.hom (reduceFree f ι x)) hde
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply tensorKernelEmbedding_injective f ν
  let x := Finsupp.single i (1 : R')
  have hx : reduceFree f ι x = Finsupp.single i (1 : R) := by
    classical
    ext j
    simp [x, reduceFree, Finsupp.single_apply]
  change tensorKernelEmbedding f ν
    ((kernelComponent f (D ≫ E)).hom (Finsupp.single i 1)) = _
  change _ = tensorKernelEmbedding f ν
    (((kernelComponent f (liftFreeLinearMap f d ≫ liftFreeLinearMap f e)).hom
        (Finsupp.single i 1) +
      (e ▷ kernelModule f).hom
        ((kernelComponent f (D - liftFreeLinearMap f d)).hom (Finsupp.single i 1))) +
      (kernelComponent f (E - liftFreeLinearMap f e)).hom (d.hom (Finsupp.single i 1)))
  rw [map_add, map_add, tensorKernelEmbedding_map_of_lift f e E hE, ← hx,
    tensorKernelEmbedding_kernelComponent f _ hDEz,
    tensorKernelEmbedding_kernelComponent f _ hdez,
    tensorKernelEmbedding_kernelComponent f _ hDz,
    ← reduceFree_liftFreeLinearMap,
    tensorKernelEmbedding_kernelComponent f _ hEz]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply, map_sub]
  abel

/-- The `R`-linear defect component `hⁿ : Kⁿ → Lⁿ⁺¹ ⊗ I`, obtained from the
kernel-valued columns of `d'_L α' - α' d'_K`. -/
private def defectComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ) :
    ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R μ ⊗ kernelModule f :=
  ModuleCat.ofHom ((finsuppKerToTensor f).comp
    (Finsupp.lift (μ →₀ RingHom.ker f) R ι (defectOnGens f dK dL α β)))

set_option backward.isDefEq.respectTransparency false in
/-- Reduction of a basis vector with coefficient one. -/
private theorem reduceFree_single_one (f : R' →+* R) (ι : Type u) (i : ι) :
    reduceFree f ι (Finsupp.single i (1 : R')) = Finsupp.single i (1 : R) := by
  classical
  ext j
  simp [reduceFree, Finsupp.single_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A pushed lifted matrix reduces to the tensor extension of the original
matrix. This uses the tensor-pushout square, without a flatness assumption. -/
private theorem reduceFree_freeBaseChangeMap (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') {ι κ : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (D : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (hD : ∀ x, reduceFree f κ (D.hom x) = d.hom (reduceFree f ι x))
    (x : ι →₀ S') :
    reduceFree (tensorCodomainRingHom f g) κ ((freeBaseChangeMap g D).hom x) =
      (freeBaseChangeMap (tensorCodomainIncludeRight f g) d).hom
        (reduceFree (tensorCodomainRingHom f g) ι x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i s =>
    have hx : Finsupp.single i s = s • Finsupp.single i (1 : S') := by simp
    rw [hx, map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    congr 1
    rw [reduceFree_single_one]
    ext j
    change tensorCodomainRingHom f g
        ((freeBaseChangeMap g D).hom (Finsupp.single i 1) j) = _
    rw [freeBaseChangeMap_single, freeBaseChangeMap_single, tensorCodomain_commutes]
    have h := congrArg (fun z : κ →₀ R ↦ z j) (hD (Finsupp.single i 1))
    rw [reduceFree_single_one] at h
    exact congrArg (tensorCodomainIncludeRight f g) h

set_option backward.isDefEq.respectTransparency false in
/-- The pushed kernel-valued matrix has precisely the images of the original
kernel coefficients. This is the degreewise curvature base-change formula. -/
private theorem kernelComponent_baseChange_coeff (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') {ι κ : Type u}
    (ψ : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (hψ : ∀ x, reduceFree f κ (ψ.hom x) = 0) (i : ι) (j : κ) :
    tensorKernelEmbedding (tensorCodomainRingHom f g) κ
        ((kernelComponent (tensorCodomainRingHom f g) (freeBaseChangeMap g ψ)).hom
          (Finsupp.single i 1)) j =
      g (tensorKernelEmbedding f κ
        ((kernelComponent f ψ).hom (Finsupp.single i 1)) j) := by
  have hpush : ∀ x, reduceFree (tensorCodomainRingHom f g) κ
      ((freeBaseChangeMap g ψ).hom x) = 0 := by
    intro x
    have h := reduceFree_freeBaseChangeMap f g 0 ψ (by simpa using hψ) x
    simpa only [freeBaseChangeMap_zero, ModuleCat.hom_zero, LinearMap.zero_apply] using h
  have hs := tensorKernelEmbedding_kernelComponent f ψ hψ (Finsupp.single i 1)
  rw [reduceFree_single_one] at hs
  have ht := tensorKernelEmbedding_kernelComponent (tensorCodomainRingHom f g)
    (freeBaseChangeMap g ψ) hpush (Finsupp.single i 1)
  rw [reduceFree_single_one] at ht
  rw [ht, hs, freeBaseChangeMap_single]

/-- Curvature of two successive lifted differentials, descended into the kernel tensor. -/
private def curvatureComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν) :
    ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν ⊗ kernelModule f :=
  kernelComponent f (liftFreeLinearMap f d ≫ liftFreeLinearMap f e)

set_option backward.isDefEq.respectTransparency false in
/-- The curvature matrix reduces to zero because the original successive
differentials compose to zero. -/
private theorem reduceFree_curvature (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (h : d ≫ e = 0) (x : ι →₀ R') :
    reduceFree f ν ((liftFreeLinearMap f d ≫ liftFreeLinearMap f e).hom x) = 0 := by
  change reduceFree f ν ((liftFreeLinearMap f e).hom ((liftFreeLinearMap f d).hom x)) = 0
  rw [reduceFree_liftFreeLinearMap, reduceFree_liftFreeLinearMap]
  exact congrArg (fun φ ↦ φ.hom (reduceFree f ι x)) h

set_option backward.isDefEq.respectTransparency false in
/-- The curvature of the pushed differentials is the original curvature with
its kernel coefficients sent through the ring map. Both lifts are actual
scalar extensions in the specified arbitrary bases. -/
private theorem curvatureComponent_baseChange (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (hde : d ≫ e = 0) (i : ι) (j : ν) :
    tensorKernelEmbedding (tensorCodomainRingHom f g) ν
        ((kernelComponent (tensorCodomainRingHom f g)
          (freeBaseChangeMap g (liftFreeLinearMap f d) ≫
            freeBaseChangeMap g (liftFreeLinearMap f e))).hom (Finsupp.single i 1)) j =
      g (tensorKernelEmbedding f ν
        ((curvatureComponent f d e).hom (Finsupp.single i 1)) j) := by
  rw [← freeBaseChangeMap_comp]
  exact kernelComponent_baseChange_coeff f g _ (reduceFree_curvature f d e hde) i j

/-- The ordinary kernel tensor comparison in the specified free basis. -/
private def freeKernelBaseChange (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (ι : Type u) :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj
        (ModuleCat.Free.obj.{u, u} R ι ⊗ kernelModule f) ⟶
      ModuleCat.Free.obj.{u, u} (tensorCodomain f g) ι ⊗
        kernelModule (tensorCodomainRingHom f g) :=
  kernelTensorBaseChange f g _ ≫
    ((freeBaseChangeIso (tensorCodomainIncludeRight f g) ι).hom ▷
      kernelModule (tensorCodomainRingHom f g))

set_option backward.isDefEq.respectTransparency false in
private theorem freeKernelBaseChange_tmul (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (ι : Type u)
    (s : tensorCodomain f g) (x : ι →₀ R) (i : RingHom.ker f) :
    (freeKernelBaseChange f g ι).hom (s ⊗ₜ[R] (x ⊗ₜ[R] i)) =
      (freeBaseChangeIso (tensorCodomainIncludeRight f g) ι).hom.hom (s ⊗ₜ[R] x)
        ⊗ₜ[tensorCodomain f g] kernelToBaseChange f g i := by
  dsimp only [freeKernelBaseChange, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [kernelTensorBaseChange_tmul, ModuleCat.MonoidalCategory.whiskerRight_apply]

set_option backward.isDefEq.respectTransparency false in
/-- In the specified free basis the ordinary tensor comparison sends every
kernel coefficient through `g`. -/
private theorem tensorKernelEmbedding_freeKernelBaseChange (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (ι : Type u) (t : TensorProduct R (ι →₀ R) (RingHom.ker f)) (j : ι) :
    tensorKernelEmbedding (tensorCodomainRingHom f g) ι
        ((freeKernelBaseChange f g ι).hom ((1 : tensorCodomain f g) ⊗ₜ[R] t)) j =
      g (tensorKernelEmbedding f ι t j) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  | tmul x i =>
    rw [freeKernelBaseChange_tmul, tensorKernelEmbedding_tmul,
      freeBaseChangeIso_tmul, mul_one, tensorKernelEmbedding_tmul]
    change (x j • kernelToBaseChange f g i).val = g (x j • i).val
    rw [← map_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient formula is an equality of ordinary scalar-extension maps,
with the canonical tensorator and kernel comparison as the right edge. -/
private theorem curvatureComponent_baseChange_square (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (hde : d ≫ e = 0) :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map
        (curvatureComponent f d e) ≫ freeKernelBaseChange f g ν =
      (freeBaseChangeIso (tensorCodomainIncludeRight f g) ι).hom ≫
        kernelComponent (tensorCodomainRingHom f g)
          (freeBaseChangeMap g (liftFreeLinearMap f d) ≫
            freeBaseChangeMap g (liftFreeLinearMap f e)) := by
  let σ := tensorCodomainIncludeRight f g
  letI := σ.toAlgebra
  have hcol (i : ι) :
      (freeKernelBaseChange f g ν).hom
          ((1 : tensorCodomain f g) ⊗ₜ[R]
            (curvatureComponent f d e).hom (Finsupp.single i 1)) =
        (kernelComponent (tensorCodomainRingHom f g)
          (freeBaseChangeMap g (liftFreeLinearMap f d) ≫
            freeBaseChangeMap g (liftFreeLinearMap f e))).hom
              ((freeBaseChangeIso σ ι).hom.hom
                ((1 : tensorCodomain f g) ⊗ₜ[R] Finsupp.single i 1)) := by
    have hb : (freeBaseChangeIso σ ι).hom.hom
        ((1 : tensorCodomain f g) ⊗ₜ[R] Finsupp.single i (1 : R)) =
        Finsupp.single i (1 : tensorCodomain f g) := by
      classical
      ext j
      simpa [Finsupp.single_apply] using
        (freeBaseChangeIso_tmul σ ι (1 : tensorCodomain f g) (Finsupp.single i 1) j)
    rw [hb]
    apply tensorKernelEmbedding_injective (tensorCodomainRingHom f g) ν
    ext j
    rw [tensorKernelEmbedding_freeKernelBaseChange]
    exact (curvatureComponent_baseChange f g d e hde i j).symm
  apply ((ModuleCat.extendRestrictScalarsAdj
    (tensorCodomainIncludeRight f g)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  exact hcol i

set_option backward.isDefEq.respectTransparency false in
/-- The two explicit error matrices measure the difference between pushing the
original lifts and lifting the new coefficients. Their curvature correction is
the degreewise homotopy formula, with the actual pushed differentials. -/
private theorem curvatureComponent_baseChange_change_lifts
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') {ι κ ν : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (hde : d ≫ e = 0) :
    let F := tensorCodomainRingHom f g
    let dS := freeBaseChangeMap (tensorCodomainIncludeRight f g) d
    let eS := freeBaseChangeMap (tensorCodomainIncludeRight f g) e
    let D := freeBaseChangeMap g (liftFreeLinearMap f d)
    let E := freeBaseChangeMap g (liftFreeLinearMap f e)
    kernelComponent F (D ≫ E) =
      curvatureComponent F dS eS +
        kernelComponent F (D - liftFreeLinearMap F dS) ≫ (eS ▷ kernelModule F) +
        dS ≫ kernelComponent F (E - liftFreeLinearMap F eS) := by
  apply curvatureComponent_change_lifts
  · exact reduceFree_freeBaseChangeMap f g d (liftFreeLinearMap f d)
      (reduceFree_liftFreeLinearMap f d)
  · exact reduceFree_freeBaseChangeMap f g e (liftFreeLinearMap f e)
      (reduceFree_liftFreeLinearMap f e)
  · rw [← freeBaseChangeMap_comp, hde, freeBaseChangeMap_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity of three arbitrary lifted differentials gives the curvature
cochain identity. Only the specified reduction and zero-curvature conditions
are used, so this applies to the actual tensor-pushed lifts. -/
private theorem kernelComponent_comp_comm (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (g : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (D : ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ)
    (E : ModuleCat.Free.obj.{u, u} R' κ ⟶ ModuleCat.Free.obj.{u, u} R' ν)
    (G : ModuleCat.Free.obj.{u, u} R' ν ⟶ ModuleCat.Free.obj.{u, u} R' μ)
    (hD : ∀ x, reduceFree f κ (D.hom x) = d.hom (reduceFree f ι x))
    (hG : ∀ x, reduceFree f μ (G.hom x) = g.hom (reduceFree f ν x))
    (hDE : ∀ x, reduceFree f ν ((D ≫ E).hom x) = 0)
    (hEG : ∀ x, reduceFree f μ ((E ≫ G).hom x) = 0) :
    kernelComponent f (D ≫ E) ≫ (g ▷ kernelModule f) =
      d ≫ kernelComponent f (E ≫ G) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply tensorKernelEmbedding_injective f μ
  let x := Finsupp.single i (1 : R')
  have hx := reduceFree_single_one f ι i
  change reduceFree f ι x = _ at hx
  change tensorKernelEmbedding f μ ((g ▷ kernelModule f).hom
      ((kernelComponent f (D ≫ E)).hom (Finsupp.single i 1))) =
    tensorKernelEmbedding f μ
      ((kernelComponent f (E ≫ G)).hom (d.hom (Finsupp.single i 1)))
  rw [tensorKernelEmbedding_map_of_lift f g G hG, ← hx,
    tensorKernelEmbedding_kernelComponent f _ hDE, ← hD,
    tensorKernelEmbedding_kernelComponent f _ hEG]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor differential formula for the defect homotopy. This is the equality
in the proof of Stacks 0DYR, now in `L^{n+2} ⊗ I` rather than only after taking
coefficients in the lifted module. It applies to arbitrary free ranks. -/
private theorem curvatureComponent_defect (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ τ ν μ ξ : Type u}
    (dK : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (eK : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R τ)
    (dL : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (eL : ModuleCat.Free.obj.{u, u} R μ ⟶ ModuleCat.Free.obj.{u, u} R ξ)
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (β : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (γ : ModuleCat.Free.obj.{u, u} R τ ⟶ ModuleCat.Free.obj.{u, u} R ξ)
    (hK : dK ≫ eK = 0) (hL : dL ≫ eL = 0)
    (hα : α ≫ dL = dK ≫ β) (hβ : β ≫ eL = eK ≫ γ) :
    α ≫ curvatureComponent f dL eL =
      defectComponent f dK dL α β ≫ (eL ▷ kernelModule f) +
        dK ≫ defectComponent f eK eL β γ +
        curvatureComponent f dK eK ≫ (γ ▷ kernelModule f) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply tensorKernelEmbedding_injective f ξ
  let x := Finsupp.single i (1 : R')
  have hx := reduceFree_single_one f ι i
  change reduceFree f ι x = _ at hx
  change tensorKernelEmbedding f ξ
      ((curvatureComponent f dL eL).hom (α.hom (Finsupp.single i 1))) = _
  rw [← hx, ← reduceFree_liftFreeLinearMap]
  change tensorKernelEmbedding f ξ
      ((kernelComponent f _).hom (reduceFree f ν ((liftFreeLinearMap f α).hom x))) = _
  rw [tensorKernelEmbedding_kernelComponent f _ (reduceFree_curvature f dL eL hL)]
  change _ = tensorKernelEmbedding f ξ
    (((eL ▷ kernelModule f).hom ((kernelComponent f (liftedMapDefect f dK dL α β)).hom
        (Finsupp.single i 1)) +
      (kernelComponent f (liftedMapDefect f eK eL β γ)).hom
        (dK.hom (Finsupp.single i 1))) +
      (γ ▷ kernelModule f).hom
        ((kernelComponent f (liftFreeLinearMap f dK ≫ liftFreeLinearMap f eK)).hom
          (Finsupp.single i 1)))
  rw [map_add, map_add, tensorKernelEmbedding_map, tensorKernelEmbedding_map,
    ← hx, tensorKernelEmbedding_kernelComponent f _
      (reduceFree_liftedMapDefect f dK dL α β hα),
    ← reduceFree_liftFreeLinearMap,
    tensorKernelEmbedding_kernelComponent f _
      (reduceFree_liftedMapDefect f eK eL β γ hβ),
    tensorKernelEmbedding_kernelComponent f _ (reduceFree_curvature f dK eK hK)]
  have hid := congrArg (fun φ ↦ φ.hom x)
    (curvature_defect_identity (liftFreeLinearMap f dK) (liftFreeLinearMap f eK)
      (liftFreeLinearMap f dL) (liftFreeLinearMap f eL)
      (liftFreeLinearMap f α) (liftFreeLinearMap f β) (liftFreeLinearMap f γ))
  exact sub_eq_iff_eq_add.mp hid

set_option backward.isDefEq.respectTransparency false in
/-- Associativity of the lifted triple composite is the cochain identity for curvature. -/
private theorem curvatureComponent_comm (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν μ : Type u}
    (d : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (e : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν)
    (g : ModuleCat.Free.obj.{u, u} R ν ⟶ ModuleCat.Free.obj.{u, u} R μ)
    (hde : d ≫ e = 0) (heg : e ≫ g = 0) :
    curvatureComponent f d e ≫ (g ▷ kernelModule f) = d ≫ curvatureComponent f e g := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply tensorKernelEmbedding_injective f μ
  let x := Finsupp.single i (1 : R')
  have hx := reduceFree_single_one f ι i
  change reduceFree f ι x = _ at hx
  change tensorKernelEmbedding f μ ((g ▷ kernelModule f).hom
      ((kernelComponent f (liftFreeLinearMap f d ≫ liftFreeLinearMap f e)).hom
        (Finsupp.single i 1))) =
    tensorKernelEmbedding f μ
      ((kernelComponent f (liftFreeLinearMap f e ≫ liftFreeLinearMap f g)).hom
        (d.hom (Finsupp.single i 1)))
  rw [tensorKernelEmbedding_map, ← hx,
    tensorKernelEmbedding_kernelComponent f _ (reduceFree_curvature f d e hde),
    ← reduceFree_liftFreeLinearMap,
    tensorKernelEmbedding_kernelComponent f _ (reduceFree_curvature f e g heg)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient lifting commutes with transport of the target generating type. -/
private theorem liftFreeLinearMap_eqToHom (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν : Type u} (φ : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ)
    (h : κ = ν) :
    liftFreeLinearMap f (φ ≫ eqToHom (congrArg (fun τ ↦ ModuleCat.Free.obj.{u, u} R τ) h)) =
      liftFreeLinearMap f φ ≫ eqToHom (congrArg (fun τ ↦ ModuleCat.Free.obj.{u, u} R' τ) h) := by
  subst ν
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Transport of free generators is the explicit reindexing of finitely supported vectors. -/
private theorem eqToHom_free_apply {ι κ : Type u} (h : ι = κ) (x : ι →₀ R') :
    (eqToHom (congrArg (fun τ ↦ ModuleCat.Free.obj.{u, u} R' τ) h)).hom x =
      Finsupp.equivMapDomain (Equiv.cast h) x := by
  subst κ
  simp

/-- The obstruction coefficients of `d' ∘ d'` on a generator of the free replacement. -/
private def omegaOnGens (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ)
    (x : freeReplacementGens K a i) :
    freeReplacementGens K a (i + 2) →₀ RingHom.ker f :=
  let h₁ := freeReplacement_gensHigher_eq K a i (i + 1) rfl
  let h₂ := freeReplacement_gensHigher_eq K a (i + 1) (i + 2)
      ((add_assoc i (1 : ℤ) 1).trans
        (congrArg (HAdd.hAdd i) (one_add_one_eq_two : (1 : ℤ) + 1 = 2)))
  let y :=
    (liftFreeLinearMap f
        (freeReplacementStage K a (freeReplacementOffset a i)).2.2.2).hom
      (Finsupp.single x (1 : R'))
  let y' := Finsupp.equivMapDomain (Equiv.cast h₁) y
  let z :=
    (liftFreeLinearMap f
        (freeReplacementStage K a (freeReplacementOffset a (i + 1))).2.2.2).hom y'
  Finsupp.mapRange (coeffToKer f)
    (have := Classical.decEq R; dif_pos (RingHom.map_zero f))
    (Finsupp.equivMapDomain (Equiv.cast h₂) z)

/-- The cochain-level component of `ω` on the free replacement, with values in the termwise
tensor `P^{i+2} ⊗ I`. -/
private def canonicalClassComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    (freeReplacement K a).X i ⟶
      (freeReplacement K a).X (i + 2) ⊗ kernelModule f :=
  ModuleCat.ofHom
    ((finsuppKerToTensor f).comp
      (Finsupp.lift (freeReplacementGens K a (i + 2) →₀ RingHom.ker f) R
        (freeReplacementGens K a i) (fun g ↦ omegaOnGens f K a i g)))

set_option backward.isDefEq.respectTransparency false in
/-- The existing coefficient construction is the curvature of the actual differentials;
the generating-type transports in the descending replacement do not change the map. -/
private theorem canonicalClassComponent_eq_curvature (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    canonicalClassComponent f K a i =
      curvatureComponent f ((freeReplacement K a).d i (i + 1))
        ((freeReplacement K a).d (i + 1) (i + 2)) := by
  have hi : i + 1 + 1 = i + 2 := by omega
  unfold canonicalClassComponent curvatureComponent kernelComponent
  apply congrArg ModuleCat.ofHom
  apply congrArg (fun l ↦ (finsuppKerToTensor f).comp l)
  apply congrArg (Finsupp.lift (freeReplacementGens K a (i + 2) →₀ RingHom.ker f) R
    (freeReplacementGens K a i))
  funext x
  dsimp only [omegaOnGens, freeReplacement]
  rw [dif_pos rfl, dif_pos hi,
    liftFreeLinearMap_eqToHom f _ (freeReplacement_gensHigher_eq K a i (i + 1) rfl),
    liftFreeLinearMap_eqToHom f _ (freeReplacement_gensHigher_eq K a (i + 1) (i + 2) hi)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [eqToHom_free_apply (freeReplacement_gensHigher_eq K a (i + 1) (i + 2) hi),
    eqToHom_free_apply (freeReplacement_gensHigher_eq K a i (i + 1) rfl)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same curvature formula with an explicitly specified successor degree. -/
private theorem canonicalClassComponent_eq_curvature_of_eq (f : R' →+* R)
    [f.IsSquareZeroExtension] (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ)
    (hij : i + 1 = j) :
    canonicalClassComponent f K a i =
      curvatureComponent f ((freeReplacement K a).d i j)
        ((freeReplacement K a).d j (i + 2)) := by
  subst j
  exact canonicalClassComponent_eq_curvature f K a i

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise curvature maps satisfy the ordinary tensor cochain identity. -/
private theorem canonicalClassComponent_comm (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i : ℤ) :
    canonicalClassComponent f K a i ≫
        ((freeReplacement K a).d (i + 2) (i + 1 + 2) ▷ kernelModule f) =
      (freeReplacement K a).d i (i + 1) ≫ canonicalClassComponent f K a (i + 1) := by
  rw [canonicalClassComponent_eq_curvature, canonicalClassComponent_eq_curvature]
  convert! curvatureComponent_comm f
    ((freeReplacement K a).d i (i + 1)) ((freeReplacement K a).d (i + 1) (i + 2))
    ((freeReplacement K a).d (i + 2) (i + 1 + 2))
    ((freeReplacement K a).d_comp_d _ _ _) ((freeReplacement K a).d_comp_d _ _ _) using 1
  exact congrArg (fun n : ℤ ↦ (freeReplacement K a).d i (i + 1) ≫
    curvatureComponent f ((freeReplacement K a).d (i + 1) n)
      ((freeReplacement K a).d n (i + 1 + 2))) (by omega : i + 1 + 1 = i + 2)

/-- Termwise tensor of a cochain complex with the square-zero kernel. -/
private abbrev tensorKernelComplex (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  K ⊗ kernelSingleComplex f

set_option backward.isDefEq.respectTransparency false in
/-- In the degree-zero kernel summand the total tensor differential is the
ordinary differential tensored with `I`; its second summand is zero. -/
private theorem tensorKernelComplex_ι_d (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (i j : ℤ) (hij : i + 1 = j) :
    ιTensorObj K (kernelSingleComplex f) i 0 i (add_zero i) ≫
        (tensorKernelComplex f K).d i j =
      (K.d i j ▷ kernelModule f) ≫
        ιTensorObj K (kernelSingleComplex f) j 0 j (add_zero j) := by
  change ιMapBifunctor K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ)
      i 0 i (add_zero i) ≫
      (mapBifunctor K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ)).d i j = _
  rw [mapBifunctor.d_eq K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ),
    Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ) (show (up ℤ).Rel i j from hij) 0 j (by simpa),
    mapBifunctor.d₂_eq K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ) i (show (up ℤ).Rel 0 1 from rfl) j (by
      change i + 1 = j
      exact hij)]
  simp [kernelSingleComplex, ComplexShape.ε₁]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two actual choices of lifted differential on the tensor-extended model:
`false` pushes the original lift, and `true` lifts the new coefficients. -/
private def baseChangeDifferentialLift (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (rechoose : Bool)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ) :
    ModuleCat.Free.obj.{u, u} S' (freeReplacementGens K a i) ⟶
      ModuleCat.Free.obj.{u, u} S' (freeReplacementGens K a j) :=
  match rechoose with
  | false => freeBaseChangeMap g (liftFreeLinearMap f ((freeReplacement K a).d i j))
  | true => liftFreeLinearMap (tensorCodomainRingHom f g)
      ((freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).d i j)

set_option backward.isDefEq.respectTransparency false in
/-- Both choices reduce to the actual differential of `P ⊗ S`. -/
private theorem reduceFree_baseChangeDifferentialLift (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (b : Bool) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ)
    (x : freeReplacementGens K a i →₀ S') :
    reduceFree (tensorCodomainRingHom f g) (freeReplacementGens K a j)
        ((baseChangeDifferentialLift f g b K a i j).hom x) =
      ((freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).d i j).hom
        (reduceFree (tensorCodomainRingHom f g) (freeReplacementGens K a i) x) := by
  cases b with
  | false =>
    exact reduceFree_freeBaseChangeMap f g _ _
      (reduceFree_liftFreeLinearMap f ((freeReplacement K a).d i j)) x
  | true => exact reduceFree_liftFreeLinearMap (tensorCodomainRingHom f g) _ x

set_option backward.isDefEq.respectTransparency false in
/-- Both lifted composites have zero reduction, even without flatness of the ring map. -/
private theorem reduceFree_baseChangeDifferentialLift_comp (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (b : Bool) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j k : ℤ)
    (x : freeReplacementGens K a i →₀ S') :
    reduceFree (tensorCodomainRingHom f g) (freeReplacementGens K a k)
      ((baseChangeDifferentialLift f g b K a i j ≫
        baseChangeDifferentialLift f g b K a j k).hom x) = 0 := by
  change reduceFree (tensorCodomainRingHom f g) _
    ((baseChangeDifferentialLift f g b K a j k).hom
      ((baseChangeDifferentialLift f g b K a i j).hom x)) = 0
  rw [reduceFree_baseChangeDifferentialLift, reduceFree_baseChangeDifferentialLift]
  exact congrArg (fun φ ↦ φ.hom
    (reduceFree (tensorCodomainRingHom f g) (freeReplacementGens K a i) x))
    ((freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).d_comp_d i j k)

/-- Curvature on the tensor-extended model for either of the two specified lifts. -/
private def baseChangeCurvatureComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (b : Bool)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j k : ℤ) :
    (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).X i ⟶
      (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).X k ⊗
        kernelModule (tensorCodomainRingHom f g) :=
  kernelComponent (tensorCodomainRingHom f g)
    (baseChangeDifferentialLift f g b K a i j ≫ baseChangeDifferentialLift f g b K a j k)

set_option backward.isDefEq.respectTransparency false in
/-- The actual pushed curvature and the reselected curvature both satisfy the cochain identity. -/
private theorem baseChangeCurvatureComponent_comm (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (b : Bool)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j k l : ℤ) :
    baseChangeCurvatureComponent f g b K a i j k ≫
        ((freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).d k l ▷
          kernelModule (tensorCodomainRingHom f g)) =
      (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).d i j ≫
        baseChangeCurvatureComponent f g b K a j k l := by
  exact kernelComponent_comp_comm (tensorCodomainRingHom f g) _ _ _ _ _
    (reduceFree_baseChangeDifferentialLift f g b K a i j)
    (reduceFree_baseChangeDifferentialLift f g b K a k l)
    (reduceFree_baseChangeDifferentialLift_comp f g b K a i j k)
    (reduceFree_baseChangeDifferentialLift_comp f g b K a j k l)

set_option backward.isDefEq.respectTransparency false in
/-- The actual curvature cochain map on the tensor-extended free model. -/
private def baseChangeCurvatureCochain (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') (b : Bool)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a ⟶
      (tensorKernelComplex (tensorCodomainRingHom f g)
        (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a))⟦(2 : ℤ)⟧ where
  f i := baseChangeCurvatureComponent f g b K a i (i + 1) (i + 2) ≫
    ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
      (kernelSingleComplex (tensorCodomainRingHom f g)) (i + 2) 0 (i + 2) (add_zero _)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [CochainComplex.shiftFunctor_obj_d']
    simp only [Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d _ _ (i + 2) (i + 1 + 2) (by omega), ← Category.assoc]
    have hc := baseChangeCurvatureComponent_comm f g b K a i (i + 1) (i + 2) (i + 1 + 2)
    have hi : i + 1 + 1 = i + 2 := by omega
    simpa only [hi, Category.assoc] using congrArg (fun φ ↦ φ ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g))
        (i + 1 + 2) 0 (i + 1 + 2) (add_zero _)) hc

/-- The degree-minus-one correction given by the difference of the two actual lifts. -/
private def baseChangeLiftDifferenceHom (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a i j : ℤ) :
    (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a).X i ⟶
      ((tensorKernelComplex (tensorCodomainRingHom f g)
        (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a))⟦(2 : ℤ)⟧).X j :=
  if i = j + 1 then
    kernelComponent (tensorCodomainRingHom f g)
        (baseChangeDifferentialLift f g false K a i (j + 2) -
          baseChangeDifferentialLift f g true K a i (j + 2)) ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g)) (j + 2) 0 (j + 2) (add_zero _)
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- The explicit homotopy comparing the curvature of the pushed differentials
with the curvature obtained by reselecting coefficient lifts on `P ⊗ S`. -/
private def baseChangeLiftHomotopy (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    Homotopy (baseChangeCurvatureCochain f g false K a)
      (baseChangeCurvatureCochain f g true K a) where
  hom := baseChangeLiftDifferenceHom f g K a
  zero i j hij := by
    change ¬ j + 1 = i at hij
    simp only [baseChangeLiftDifferenceHom, if_neg (Ne.symm hij)]
  comm i := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (up ℤ).Rel (k + 1) (k + 2) from by change k + 1 + 1 = k + 2; omega),
      prevD_eq _ (show (up ℤ).Rel k (k + 1) from rfl)]
    simp only [baseChangeCurvatureCochain]
    simp only [baseChangeLiftDifferenceHom, if_pos (by omega : k + 2 = k + 1 + 1),
      if_true, CochainComplex.shiftFunctor_obj_d',
      Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d _ _ (k + 2) (k + 1 + 2) (by omega)]
    have hc := congrArg (fun φ ↦ φ ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g))
        (k + 1 + 2) 0 (k + 1 + 2) (add_zero _))
      (curvatureComponent_baseChange_change_lifts f g
        ((freeReplacement K a).d (k + 1) (k + 2))
        ((freeReplacement K a).d (k + 2) (k + 1 + 2))
        ((freeReplacement K a).d_comp_d _ _ _))
    have hi : k + 1 + 1 = k + 2 := by omega
    rw [congrArg (fun n ↦ baseChangeCurvatureComponent f g false K a
      (k + 1) n (k + 1 + 2)) hi,
      congrArg (fun n ↦ baseChangeCurvatureComponent f g true K a
        (k + 1) n (k + 1 + 2)) hi]
    simp only [baseChangeCurvatureComponent, baseChangeDifferentialLift, curvatureComponent,
      freeReplacementBaseChange, Preadditive.add_comp, Category.assoc] at hc ⊢
    rw [hc]
    abel

/-- Pushing the original lifts and reselecting coefficient lifts give the same
derived morphism on the actual tensor-extended free model. -/
private theorem baseChangeCurvatureCochain_eq (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    DerivedCategory.Q.map (baseChangeCurvatureCochain f g false K a) =
      DerivedCategory.Q.map (baseChangeCurvatureCochain f g true K a) :=
  DerivedCategory.Q_map_eq_of_homotopy (ModuleCat.{u} (tensorCodomain f g))
    (baseChangeLiftHomotopy f g K a)

set_option backward.isDefEq.respectTransparency false in
private theorem freeKernelBaseChange_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') {ι κ : Type u}
    (α : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ) :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map (α ▷ kernelModule f) ≫
        freeKernelBaseChange f g κ =
      freeKernelBaseChange f g ι ≫
        (freeBaseChangeMap (tensorCodomainIncludeRight f g) α ▷
          kernelModule (tensorCodomainRingHom f g)) := by
  dsimp only [freeKernelBaseChange]
  rw [← Category.assoc, kernelTensorBaseChange_natural]
  simp only [Category.assoc, ← comp_whiskerRight]
  rw [freeBaseChangeIso_naturality, comp_whiskerRight]

/-- The ordinary tensor functor applied degreewise, before inclusion into total tensor. -/
private abbrev termwiseKernelComplex (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (((tensoringRight (ModuleCat.{u} R)).obj (kernelModule f)).mapHomologicalComplex
    (up ℤ)).obj K

set_option backward.isDefEq.respectTransparency false in
/-- The zero-degree summand gives the ordinary tensor cochain comparison. -/
private def termwiseKernelInclusion (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    termwiseKernelComplex f K ⟶ tensorKernelComplex f K where
  f i := ιTensorObj K (kernelSingleComplex f) i 0 i (add_zero i)
  comm' i j hij := tensorKernelComplex_ι_d f K i j hij

set_option backward.isDefEq.respectTransparency false in
/-- Projection from total tensor onto its only nonzero summand. -/
private def termwiseKernelProjectionComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (tensorKernelComplex f K).X n ⟶ (termwiseKernelComplex f K).X n :=
  mapBifunctorDesc (K₁ := K) (K₂ := kernelSingleComplex f)
    (F := curriedTensor (ModuleCat.{u} R)) (c := up ℤ) fun i j hij ↦
      if h : j = 0 then by
        subst j
        exact eqToHom (congrArg (fun k ↦ K.X k ⊗ kernelModule f)
          (by simpa using hij))
      else 0

set_option backward.isDefEq.respectTransparency false in
private theorem termwiseKernelInclusion_projection (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (termwiseKernelInclusion f K).f n ≫ termwiseKernelProjectionComponent f K n = 𝟙 _ := by
  simp [termwiseKernelInclusion, termwiseKernelProjectionComponent]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem termwiseKernelProjection_inclusion (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    termwiseKernelProjectionComponent f K n ≫ (termwiseKernelInclusion f K).f n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro i j hij
  unfold termwiseKernelProjectionComponent
  rw [← Category.assoc, ι_mapBifunctorDesc]
  by_cases hj : j = 0
  · subst j
    have hi : i = n := by simpa using hij
    subst i
    simp [termwiseKernelInclusion, tensorKernelComplex]
    exact (Category.comp_id (ιMapBifunctor K (kernelSingleComplex f)
      (curriedTensor (ModuleCat.{u} R)) (up ℤ) n 0 n hij)).symm
  · have hz : 𝟙 ((kernelSingleComplex f).X j) = 0 :=
      (isZero_single_obj_X (up ℤ) 0 (kernelModule f) j hj).eq_of_src _ _
    have ht := congrArg (fun α ↦ (K.X i) ◁ α) hz
    simp only [whiskerLeft_id, MonoidalPreadditive.whiskerLeft_zero] at ht
    exact ((IsZero.iff_id_eq_zero _).mpr ht).eq_of_src _ _

/-- The specified summand inclusion, without a flatness assumption, is an isomorphism. -/
private theorem termwiseKernelInclusion_isIso (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) : IsIso (termwiseKernelInclusion f K) := by
  letI : ∀ n, IsIso ((termwiseKernelInclusion f K).f n) := fun n ↦
    ⟨⟨termwiseKernelProjectionComponent f K n,
      termwiseKernelInclusion_projection f K n, termwiseKernelProjection_inclusion f K n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical ordinary scalar-extension/kernel tensor comparison is a cochain map. -/
private def freeKernelBaseChangeCochain (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    ((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).mapHomologicalComplex
      (up ℤ)).obj (termwiseKernelComplex f (freeReplacement K a)) ⟶
    termwiseKernelComplex (tensorCodomainRingHom f g)
      (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a) where
  f i := freeKernelBaseChange f g (freeReplacementGens K a i)
  comm' i j _ := (freeKernelBaseChange_natural f g ((freeReplacement K a).d i j)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Curvature already defines a cochain map into ordinary degreewise tensor. -/
private def termwiseCurvatureCochain (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    freeReplacement K a ⟶ (termwiseKernelComplex f (freeReplacement K a))⟦(2 : ℤ)⟧ where
  f i := canonicalClassComponent f K a i
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [CochainComplex.shiftFunctor_obj_d']
    simp only [Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul]
    exact canonicalClassComponent_comm f K a i

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary scalar-extension/tensor curvature square, assembled from the
coefficient calculation. The lower curvature uses the actual pushed lifts. -/
private theorem curvatureCochain_baseChange_square (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let E := (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).mapHomologicalComplex
      (up ℤ)
    E.map (termwiseCurvatureCochain f K a) ≫
      (E.commShiftIso (2 : ℤ)).hom.app (termwiseKernelComplex f (freeReplacement K a)) ≫
      (shiftFunctor (CochainComplex (ModuleCat.{u} (tensorCodomain f g)) ℤ) (2 : ℤ)).map
        (freeKernelBaseChangeCochain f g K a ≫
          termwiseKernelInclusion (tensorCodomainRingHom f g)
            (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)) =
    (freeReplacementBaseChangeIso (tensorCodomainIncludeRight f g) K a).hom ≫
      baseChangeCurvatureCochain f g false K a := by
  dsimp only
  ext i : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    CochainComplex.shiftFunctor_map_f', Category.id_comp]
  change (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map
      (canonicalClassComponent f K a i) ≫
        freeKernelBaseChange f g (freeReplacementGens K a (i + 2)) ≫ _ = _
  rw [canonicalClassComponent_eq_curvature]
  change (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).map
      (curvatureComponent f ((freeReplacement K a).d i (i + 1))
        ((freeReplacement K a).d (i + 1) (i + 2))) ≫
      freeKernelBaseChange f g (freeReplacementGens K a (i + 2)) ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g)) (i + 2) 0 (i + 2) (add_zero _) =
    (freeBaseChangeIso (tensorCodomainIncludeRight f g) (freeReplacementGens K a i)).hom ≫
      kernelComponent (tensorCodomainRingHom f g)
        (freeBaseChangeMap g (liftFreeLinearMap f ((freeReplacement K a).d i (i + 1))) ≫
          freeBaseChangeMap g (liftFreeLinearMap f ((freeReplacement K a).d (i + 1) (i + 2)))) ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g)) (i + 2) 0 (i + 2) (add_zero _)
  simpa only [Category.assoc] using congrArg (fun φ ↦ φ ≫
    ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
      (kernelSingleComplex (tensorCodomainRingHom f g))
      (i + 2) 0 (i + 2) (add_zero _))
    (curvatureComponent_baseChange_square f g
      ((freeReplacement K a).d i (i + 1))
      ((freeReplacement K a).d (i + 1) (i + 2))
      ((freeReplacement K a).d_comp_d _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary curvature square remains the same after applying `Q`.  This
is the localized form used together with the fixed-right counit comparison. -/
private theorem curvatureCochain_baseChange_square_Q
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let E := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let PS := freeReplacementBaseChange σ K a
    let u := E.map (termwiseCurvatureCochain f K a) ≫
      (E.commShiftIso (2 : ℤ)).hom.app (termwiseKernelComplex f P) ≫
      (shiftFunctor (CochainComplex (ModuleCat.{u} (tensorCodomain f g)) ℤ) (2 : ℤ)).map
        (freeKernelBaseChangeCochain f g K a ≫
          termwiseKernelInclusion (tensorCodomainRingHom f g) PS)
    let v := (freeReplacementBaseChangeIso σ K a).hom ≫
      baseChangeCurvatureCochain f g false K a
    DerivedCategory.Q.map u = DerivedCategory.Q.map v := by
  dsimp only
  exact congrArg (DerivedCategory.Q.map) (curvatureCochain_baseChange_square f g K a)

set_option backward.isDefEq.respectTransparency false in
/-- The cochain map `P^• ⟶ (P^• ⊗ I[0])⟦2⟧` presenting `ω` on a termwise-free replacement. -/
private def canonicalClass_ofFree (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    freeReplacement K a ⟶ (tensorKernelComplex f (freeReplacement K a))⟦(2 : ℤ)⟧ where
  f i :=
    canonicalClassComponent f K a i ≫
      ιTensorObj (freeReplacement K a) (kernelSingleComplex f)
        (i + 2) 0 (i + 2) (add_zero (i + 2))
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [CochainComplex.shiftFunctor_obj_d']
    simp only [Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d f _ (i + 2) (i + 1 + 2) (by omega),
      ← Category.assoc, canonicalClassComponent_comm]
    simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of degreewise kernel tensor recovers the existing total-tensor
curvature map, with exactly its original components. -/
private theorem termwiseCurvatureCochain_comp (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    termwiseCurvatureCochain f K a ≫
      (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
        (termwiseKernelInclusion f (freeReplacement K a)) =
      canonicalClass_ofFree f K a := by
  ext i : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero inclusion is retained after applying the localization
functor; this is the form used by the derived comparison. -/
private theorem termwiseCurvatureCochain_comp_Q
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    DerivedCategory.Q.map
        (termwiseCurvatureCochain f K a ≫
          (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
            (termwiseKernelInclusion f (freeReplacement K a))) =
      DerivedCategory.Q.map (canonicalClass_ofFree f K a) := by
  exact congrArg (fun φ ↦ DerivedCategory.Q.map φ)
    (termwiseCurvatureCochain_comp f K a)

set_option backward.isDefEq.respectTransparency false in
/-- The tensor of a cochain map with `I[0]` acts on the degree-zero summand by
its indicated component tensored with the identity of `I`. -/
private theorem tensorKernelComplex_ι_map (f : R' →+* R) [f.IsSquareZeroExtension]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (α : K ⟶ L) (i : ℤ) :
    ιTensorObj K (kernelSingleComplex f) i 0 i (add_zero i) ≫
        (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f))).f i =
      (α.f i ▷ kernelModule f) ≫
        ιTensorObj L (kernelSingleComplex f) i 0 i (add_zero i) := by
  change ιMapBifunctor K (kernelSingleComplex f) (curriedTensor (ModuleCat.{u} R)) (up ℤ)
      i 0 i (add_zero i) ≫
      (mapBifunctorMap α (𝟙 (kernelSingleComplex f)) (curriedTensor (ModuleCat.{u} R)) (up ℤ)).f i = _
  rw [ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The lifted commutativity defect, viewed as degree-minus-one maps into the
shifted tensor complex. Its support condition is imposed explicitly. -/
private def defectHom (f : R' →+* R) [f.IsSquareZeroExtension]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (α : freeReplacement K a ⟶ freeReplacement L b) (i j : ℤ) :
    (freeReplacement K a).X i ⟶
      ((tensorKernelComplex f (freeReplacement L b))⟦(2 : ℤ)⟧).X j :=
  if i = j + 1 then
    defectComponent f ((freeReplacement K a).d i (j + 2))
        ((freeReplacement L b).d i (j + 2)) (α.f i) (α.f (j + 2)) ≫
      ιTensorObj (freeReplacement L b) (kernelSingleComplex f) (j + 2) 0 (j + 2) (add_zero _)
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- The explicit defect homotopy between the two cochain-level obstruction composites.
It uses the actual lifted matrices of the components of `α`, with arbitrary free ranks. -/
private def defectHomotopy (f : R' →+* R) [f.IsSquareZeroExtension]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (α : freeReplacement K a ⟶ freeReplacement L b) :
    Homotopy (α ≫ canonicalClass_ofFree f L b)
      (canonicalClass_ofFree f K a ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
          (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) where
  hom := defectHom f K L a b α
  zero i j hij := by
    change ¬ j + 1 = i at hij
    simp only [defectHom, if_neg (Ne.symm hij)]
  comm i := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (up ℤ).Rel (k + 1) (k + 2) from by change k + 1 + 1 = k + 2; omega),
      prevD_eq _ (show (up ℤ).Rel k (k + 1) from rfl)]
    dsimp only [HomologicalComplex.comp_f, canonicalClass_ofFree]
    simp only [defectHom, if_pos (by omega : k + 2 = k + 1 + 1), if_true,
      CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctor_map_f',
      Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d f _ (k + 2) (k + 1 + 2) (by omega),
      tensorKernelComplex_ι_map]
    rw [canonicalClassComponent_eq_curvature_of_eq f L b (k + 1) (k + 2) (by omega),
      canonicalClassComponent_eq_curvature_of_eq f K a (k + 1) (k + 2) (by omega)]
    have hc := congrArg
      (fun φ ↦ φ ≫ ιTensorObj (freeReplacement L b) (kernelSingleComplex f)
        (k + 1 + 2) 0 (k + 1 + 2) (add_zero _))
      (curvatureComponent_defect f
        ((freeReplacement K a).d (k + 1) (k + 2)) ((freeReplacement K a).d (k + 2) (k + 1 + 2))
        ((freeReplacement L b).d (k + 1) (k + 2)) ((freeReplacement L b).d (k + 2) (k + 1 + 2))
        (α.f (k + 1)) (α.f (k + 2)) (α.f (k + 1 + 2))
        ((freeReplacement K a).d_comp_d _ _ _) ((freeReplacement L b).d_comp_d _ _ _)
        (α.comm (k + 1) (k + 2)) (α.comm (k + 2) (k + 1 + 2)))
    simp only [Preadditive.add_comp, Category.assoc] at hc
    exact hc.trans (congrArg (fun φ ↦ φ + _) (add_comm _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality on the displayed free models after passage to the derived category,
as a consequence of the explicit defect homotopy. -/
private theorem canonicalClass_ofFree_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (α : freeReplacement K a ⟶ freeReplacement L b) :
    DerivedCategory.Q.map α ≫ DerivedCategory.Q.map (canonicalClass_ofFree f L b) =
      DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
        DerivedCategory.Q.map
          ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
            (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) := by
  simpa only [CategoryTheory.Functor.map_comp] using
    DerivedCategory.Q_map_eq_of_homotopy (ModuleCat.{u} R) (defectHomotopy f K L a b α)

/-- The tensor counit computes derived tensor on the displayed free replacement. -/
private def termwiseTensorComparisonIso (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj (freeReplacement K a))
        (DerivedCategory.Q.obj (kernelSingleComplex f)) ≅
      DerivedCategory.Q.obj (tensorKernelComplex f (freeReplacement K a)) :=
  ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft
    (freeReplacement K a) (kernelSingleComplex f) (freeReplacement_isKFlat K a)

/-- The canonical tensor counit on the displayed free replacement is invertible. -/
private instance instIsIso_counitAppOfQ_kernelSingle (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    IsIso (DerivedTensor.Bifunctor.counitAppOfQ
      (freeReplacement K a) (kernelSingleComplex f)) :=
  (termwiseTensorComparisonIso f K a).isIso_hom

/-- Compare ordinary tensor on the displayed free replacement with fixed-right derived tensor. -/
private def termwiseToDerivedTensor (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    DerivedCategory.Q.obj (tensorKernelComplex f (freeReplacement K a)) ⟶
      DerivedCategory.Q.obj (freeReplacement K a) ⊗[R]^L kernelSingle f :=
  (termwiseTensorComparisonIso f K a).inv ≫
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f)
      (DerivedCategory.Q.obj (freeReplacement K a))).inv

set_option backward.isDefEq.respectTransparency false in
private theorem tensorSourceObjIso_naturality
    {A A' B B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (a : A ⟶ A') (b : B ⟶ B') :
    (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)).map
        (Prod.mkHom ((HomotopyCategory.quotient _ _).map a)
          ((HomotopyCategory.quotient _ _).map b)) ≫
        (DerivedTensor.Bifunctor.sourceFunctorObjIso A' B').hom =
      (DerivedTensor.Bifunctor.sourceFunctorObjIso A B).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom a b) := by
  have hmap :
      (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)).map
          (Prod.mkHom ((HomotopyCategory.quotient _ _).map a)
            ((HomotopyCategory.quotient _ _).map b)) =
        DerivedCategory.Qh.map
          (((HomotopyCategory.quotient _ _).map a) ⊗ₘ
            ((HomotopyCategory.quotient _ _).map b)) := by
    simp only [tensorHom_def, Functor.map_comp]
    rfl
  rw [hmap]
  change DerivedCategory.Qh.map
      (((HomotopyCategory.quotient _ _).map a) ⊗ₘ
        ((HomotopyCategory.quotient _ _).map b)) ≫
      (DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)) A' B') ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (A' ⊗ B')) =
    (DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)) A B) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (A ⊗ B)) ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom a b)
  rw [← Category.assoc, ← Functor.map_comp,
    Functor.LaxMonoidal.μ_natural, Functor.map_comp, Category.assoc,
    DerivedCategory.quotientCompQhIso_hom_naturality]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical tensor counit on localized cochain complexes.
This is the natural transformation obtained by transporting the homotopy counit
along the two localization comparisons. -/
private theorem tensorCounit_natural
    {A B A' B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (α : A ⟶ A') (β : B ⟶ B') :
    DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (DerivedCategory.Q.map α) (DerivedCategory.Q.map β)) ≫
        DerivedTensor.Bifunctor.counitAppOfQ A' B' =
      DerivedTensor.Bifunctor.counitAppOfQ A B ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom α β) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let t := NatIso.prod (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R))
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R))
  let s : (q.prod q) ⋙ DerivedTensor.Bifunctor.sourceFunctor ≅
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun Z ↦ DerivedTensor.Bifunctor.sourceFunctorObjIso Z.1 Z.2)
      (fun φ ↦ tensorSourceObjIso_naturality φ.1 φ.2)
  let η := Functor.whiskerRight t.inv DerivedTensor.Bifunctor.functor ≫
    Functor.whiskerLeft (q.prod q) DerivedTensor.Bifunctor.counit ≫ s.hom
  exact η.naturality (Prod.mkHom α β)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary-to-derived tensor comparison is natural in a map of displayed
free models, with the right factor fixed to the actual kernel complex. -/
private theorem termwiseToDerivedTensor_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (α : freeReplacement K a ⟶ freeReplacement L b) :
    DerivedCategory.Q.map (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f))) ≫
        termwiseToDerivedTensor f L b =
      termwiseToDerivedTensor f K a ≫
        (DerivedTensor.Right.functor (kernelSingle f)).map (DerivedCategory.Q.map α) := by
  have hc := tensorCounit_natural α (𝟙 (kernelSingleComplex f))
  have hi := (DerivedTensor.Bifunctor.Right.iso (kernelSingle f)).inv.naturality
    (DerivedCategory.Q.map α)
  apply (cancel_epi (termwiseTensorComparisonIso f K a).hom).1
  dsimp only [termwiseToDerivedTensor]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change _ = (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f)
    (DerivedCategory.Q.obj (freeReplacement K a))).inv ≫ _
  rw [show (termwiseTensorComparisonIso f K a).hom =
    DerivedTensor.Bifunctor.counitAppOfQ (freeReplacement K a) (kernelSingleComplex f) from rfl]
  rw [← hc]
  simp only [DerivedCategory.Q.map_id, Category.assoc]
  change _ ≫ (termwiseTensorComparisonIso f L b).hom ≫
    (termwiseTensorComparisonIso f L b).inv ≫ _ = _
  simp only [Iso.hom_inv_id_assoc]
  exact hi

/-- Reverse the localized truncation comparison using its cohomological upper bound. -/
private def ιTruncLEDerivedInv (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K) ⟶
      DerivedCategory.Q.obj (boundedRepresentative K hK) :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    ((DerivedCategory.Q.objPreimage K).ιTruncLE (isBoundedAboveBound K hK))
    ((CochainComplex.quasiIso_ιTruncLE_iff _ _).mpr inferInstance)).inv

/-- The specified free comparison, truncation comparison and localization
representative identify the displayed free model with the original derived object. -/
private def freeModelIso (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    DerivedCategory.Q.obj
        (freeReplacement (boundedRepresentative K hK) (isBoundedAboveBound K hK)) ≅ K := by
  letI : (boundedRepresentative K hK).IsStrictlyLE (isBoundedAboveBound K hK) := by
    dsimp [boundedRepresentative]
    infer_instance
  exact Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    (freeReplacementComparison (boundedRepresentative K hK) (isBoundedAboveBound K hK))
    (quasiIso_freeReplacementComparison _ _) ≪≫
  Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    ((DerivedCategory.Q.objPreimage K).ιTruncLE (isBoundedAboveBound K hK))
    ((CochainComplex.quasiIso_ιTruncLE_iff _ _).mpr inferInstance) ≪≫
  DerivedCategory.Q.objObjPreimageIso K

set_option backward.isDefEq.respectTransparency false in
/-- Naturality on free models including the canonical comparison with derived tensor
and its shift. Both comparisons here are the actual natural transformations. -/
private theorem canonicalClass_freeModel_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (α : freeReplacement K a ⟶ freeReplacement L b) :
    DerivedCategory.Q.map α ≫ DerivedCategory.Q.map (canonicalClass_ofFree f L b) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f (freeReplacement L b)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (termwiseToDerivedTensor f L b) =
      DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f (freeReplacement K a)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (termwiseToDerivedTensor f K a) ≫ tensorKernelShiftMap f (DerivedCategory.Q.map α) := by
  have hω := canonicalClass_ofFree_natural f K L a b α
  have hs := (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.naturality
    (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))
  have ht := congrArg (fun φ ↦
    (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map φ)
    (termwiseToDerivedTensor_natural f K L a b α)
  simp only [Functor.comp_map] at hs
  simp only [Functor.map_comp] at ht
  dsimp only [tensorKernelShiftMap]
  calc
    _ = DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
        (DerivedCategory.Q.map
          ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
            (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) ≫
          (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
            (tensorKernelComplex f (freeReplacement L b))) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (termwiseToDerivedTensor f L b) := by
      simpa only [Category.assoc] using congrArg
        (fun φ ↦ φ ≫ (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f (freeReplacement L b)) ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
            (termwiseToDerivedTensor f L b)) hω
    _ = DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f (freeReplacement K a)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (DerivedCategory.Q.map (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (termwiseToDerivedTensor f L b) := by
      convert congrArg
        (fun φ ↦ DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫ φ ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
            (termwiseToDerivedTensor f L b)) hs using 1 <;>
        try simp only [Category.assoc]
      all_goals rfl
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun φ ↦ DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
          (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
            (tensorKernelComplex f (freeReplacement K a)) ≫ φ) ht

-- The public map uses private cochain machinery only in its implementation.
/-- The canonical morphism `ω(K) : K ⟶ K ⊗[R]^L I[2]` in `D(R)`. -/
@[no_expose] def canonicalClass (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    K ⟶ tensorKernelShift f K :=
  let a := isBoundedAboveBound K hK
  have hbound : (boundedRepresentative K hK).IsStrictlyLE a := by
    dsimp [boundedRepresentative, a]
    infer_instance
  let P := freeReplacement (boundedRepresentative K hK) a
  (DerivedCategory.Q.objObjPreimageIso K).inv ≫
    ιTruncLEDerivedInv K hK ≫
    freeReplacementComparisonDerivedInv (boundedRepresentative K hK) a (hbound := hbound) ≫
    DerivedCategory.Q.map (canonicalClass_ofFree f (boundedRepresentative K hK) a) ≫
      (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
        (tensorKernelComplex f P) ≫
      ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
        (termwiseToDerivedTensor f (boundedRepresentative K hK) a)) ≫
      ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
        ((DerivedTensor.Right.functor (kernelSingle f)).map
          (DerivedCategory.Q.map
              (freeReplacementComparison (boundedRepresentative K hK) a (hbound := hbound)) ≫
            DerivedCategory.Q.map
              ((DerivedCategory.Q.objPreimage K).ιTruncLE a) ≫
            (DerivedCategory.Q.objObjPreimageIso K).hom)))

set_option backward.isDefEq.respectTransparency false in
/-- The public obstruction is the free-model obstruction transported along the
specified comparison, rather than along an arbitrary identification. -/
private theorem canonicalClass_eq_freeModel (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    canonicalClass f K hK =
      (freeModelIso K hK).inv ≫
      DerivedCategory.Q.map (canonicalClass_ofFree f (boundedRepresentative K hK)
        (isBoundedAboveBound K hK)) ≫
      (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
        (tensorKernelComplex f
          (freeReplacement (boundedRepresentative K hK) (isBoundedAboveBound K hK))) ≫
      (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
        (termwiseToDerivedTensor f (boundedRepresentative K hK) (isBoundedAboveBound K hK)) ≫
      tensorKernelShiftMap f (freeModelIso K hK).hom := by
  simp only [canonicalClass, freeModelIso, Iso.trans_hom, Iso.trans_inv,
    Localization.isoOfHom_hom, tensorKernelShiftMap, ιTruncLEDerivedInv,
    freeReplacementComparisonDerivedInv, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the transported obstruction implies vanishing on the ordinary tensor model. -/
private theorem termwiseCurvatureCochain_Q_eq_zero_of_canonicalClass_eq_zero
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove)
    (hω : canonicalClass f K hK = 0) :
    DerivedCategory.Q.map (termwiseCurvatureCochain f (boundedRepresentative K hK)
      (isBoundedAboveBound K hK)) = 0 := by
  let A := boundedRepresentative K hK
  let a := isBoundedAboveBound K hK
  letI := termwiseKernelInclusion_isIso f (freeReplacement A a)
  letI : IsIso (termwiseToDerivedTensor f A a) := by
    dsimp [termwiseToDerivedTensor]
    infer_instance
  letI : IsIso (tensorKernelShiftMap f (freeModelIso K hK).hom) := by
    dsimp [tensorKernelShiftMap]
    infer_instance
  have hw : DerivedCategory.Q.map (canonicalClass_ofFree f A a) = 0 := by
    apply (cancel_epi (freeModelIso K hK).inv).mp
    apply (cancel_mono ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
      (tensorKernelComplex f (freeReplacement A a)))).mp
    apply (cancel_mono ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
      (termwiseToDerivedTensor f A a))).mp
    apply (cancel_mono (tensorKernelShiftMap f (freeModelIso K hK).hom)).mp
    simpa only [canonicalClass_eq_freeModel, comp_zero, zero_comp,
      Category.assoc] using hω
  have ht := termwiseCurvatureCochain_comp_Q f A a
  rw [Functor.map_comp, hw] at ht
  simpa using ht

set_option backward.isDefEq.respectTransparency false in
/-- A bounded-above projective source detects zero in the derived category up to homotopy.
No homotopy is selected from an unproved existence assertion. -/
private theorem termwiseCurvatureCochain_nullHomotopic_of_canonicalClass_eq_zero
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove)
    (hω : canonicalClass f K hK = 0) :
    Nonempty (Homotopy (termwiseCurvatureCochain f (boundedRepresentative K hK)
      (isBoundedAboveBound K hK)) 0) := by
  let A := boundedRepresentative K hK
  let a := isBoundedAboveBound K hK
  let P := freeReplacement A a
  let w := termwiseCurvatureCochain f A a
  letI := freeReplacement_isKProjective A a
  have hw : DerivedCategory.Q.map w = 0 :=
    termwiseCurvatureCochain_Q_eq_zero_of_canonicalClass_eq_zero f K hK hω
  refine ⟨HomotopyCategory.homotopyOfEq w 0 ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective P _).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app _)).mp
  rw [DerivedCategory.quotientCompQhIso_hom_naturality,
    DerivedCategory.quotientCompQhIso_hom_naturality]
  simp [hw]

/-- A homotopy component, expressed in ordinary tensor degrees. For `i = j + 1`
this is the degree-one correction `Pⁱ → Pⁱ⁺¹ ⊗ I`. -/
private def termwiseCurvatureHomotopyComponent
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j : ℤ) :
    (freeReplacement A a).X i ⟶ (freeReplacement A a).X (j + 2) ⊗ kernelModule f :=
  h.hom i j

set_option backward.isDefEq.respectTransparency false in
/-- The correction has degree one. The even shift gives two plus signs in `ω = dg + gd`. -/
private theorem termwiseCurvatureCochain_homotopy_components
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i : ℤ) :
    canonicalClassComponent f A a (i + 1) =
      termwiseCurvatureHomotopyComponent f A a h (i + 1) i ≫
        ((freeReplacement A a).d (i + 2) (i + 1 + 2) ▷ kernelModule f) +
      (freeReplacement A a).d (i + 1) (i + 2) ≫
        termwiseCurvatureHomotopyComponent f A a h (i + 2) (i + 1) := by
  have hc := h.comm (i + 1)
  rw [dNext_eq _ (show (up ℤ).Rel (i + 1) (i + 2) from by change i + 1 + 1 = i + 2; omega),
    prevD_eq _ (show (up ℤ).Rel i (i + 1) from rfl)] at hc
  simp only [termwiseCurvatureCochain, HomologicalComplex.zero_f,
    CochainComplex.shiftFunctor_obj_d', Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul,
    add_zero] at hc
  change canonicalClassComponent f A a (i + 1) =
    (freeReplacement A a).d (i + 1) (i + 2) ≫
        termwiseCurvatureHomotopyComponent f A a h (i + 2) (i + 1) +
      termwiseCurvatureHomotopyComponent f A a h (i + 1) i ≫
        ((freeReplacement A a).d (i + 2) (i + 1 + 2) ▷ kernelModule f) at hc
  simpa only [add_comm] using hc

/-- Realize a kernel-valued map on lifted free modules by reduction followed by inclusion.
The scalar identity for `tensorKernelEmbedding` uses the square-zero hypothesis. -/
private def kernelCorrection (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ : Type u}
    (g : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ ⊗ kernelModule f) :
    ModuleCat.Free.obj.{u, u} R' ι ⟶ ModuleCat.Free.obj.{u, u} R' κ :=
  ModuleCat.ofHom {
    toFun := fun x ↦ tensorKernelEmbedding f κ (g.hom (reduceFree f ι x))
    map_add' := by
      intro x y
      rw [map_add, map_add]
      exact (tensorKernelEmbedding f κ).map_add _ _
    map_smul' := by
      intro r x
      simp only [map_smulₛₗ, map_smul, RingHom.id_apply]
      exact tensorKernelEmbedding_smul f r _ }

set_option backward.isDefEq.respectTransparency false in
/-- The concrete kernel inclusion reduces to zero. -/
private theorem reduceFree_tensorKernelEmbedding (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι : Type u} (t : TensorProduct R (ι →₀ R) (RingHom.ker f)) :
    reduceFree f ι (tensorKernelEmbedding f ι t) = 0 := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x z =>
    ext i
    change f (tensorKernelEmbedding f ι (x ⊗ₜ[R] z) i) = 0
    rw [tensorKernelEmbedding_tmul]
    exact (x i • z).property

/-- Every correction reduces to zero. -/
private theorem reduceFree_kernelCorrection (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ : Type u}
    (g : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ ⊗ kernelModule f)
    (x : ι →₀ R') :
    reduceFree f κ ((kernelCorrection f g).hom x) = 0 :=
  reduceFree_tensorKernelEmbedding f _

/-- Two kernel corrections have zero product: the first has zero reduction and the
second factors through reduction. This is the square-zero calculation. -/
private theorem kernelCorrection_comp (f : R' →+* R) [f.IsSquareZeroExtension]
    {ι κ ν : Type u}
    (g : ModuleCat.Free.obj.{u, u} R ι ⟶ ModuleCat.Free.obj.{u, u} R κ ⊗ kernelModule f)
    (k : ModuleCat.Free.obj.{u, u} R κ ⟶ ModuleCat.Free.obj.{u, u} R ν ⊗ kernelModule f) :
    kernelCorrection f g ≫ kernelCorrection f k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change tensorKernelEmbedding f ν
    (k.hom (reduceFree f κ ((kernelCorrection f g).hom x))) = 0
  rw [reduceFree_kernelCorrection, map_zero]
  exact (tensorKernelEmbedding f ν).map_zero

/-- The supplied null homotopy in degree `i` with target the ordinary tensor degree `j`.
For adjacent `i,j` this is the degree-one correction. -/
private def correctionComponent (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j : ℤ) :
    (freeReplacement A a).X i ⟶ (freeReplacement A a).X j ⊗ kernelModule f :=
  h.hom i (j - 2) ≫ eqToHom (congrArg
    (fun n ↦ (freeReplacement A a).X n ⊗ kernelModule f)
    (show j - 2 + 2 = j by omega))

/-- The corrected differential is the chosen coefficient lift minus the supplied
kernel-valued correction, from degree `i` to degree `i+1`. -/
private def correctedFreeDifferential (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j : ℤ) :
    ModuleCat.Free.obj.{u, u} R' (freeReplacementGens A a i) ⟶
      ModuleCat.Free.obj.{u, u} R' (freeReplacementGens A a j) :=
  if i + 1 = j then liftFreeLinearMap f ((freeReplacement A a).d i j) -
    kernelCorrection f (correctionComponent f A a h i j) else 0

set_option backward.isDefEq.respectTransparency false in
/-- Reduction of the corrected differential recovers the specified original differential. -/
private theorem reduceFree_correctedFreeDifferential
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j : ℤ)
    (x : freeReplacementGens A a i →₀ R') :
    reduceFree f _ ((correctedFreeDifferential f A a h i j).hom x) =
      ((freeReplacement A a).d i j).hom (reduceFree f _ x) := by
  by_cases hij : i + 1 = j
  · simp only [correctedFreeDifferential, if_pos hij, ModuleCat.hom_sub,
      LinearMap.sub_apply, map_sub]
    exact (congrArg₂ (fun x y ↦ x - y)
      (reduceFree_liftFreeLinearMap f ((freeReplacement A a).d i j) x)
      (reduceFree_kernelCorrection f (correctionComponent f A a h i j) x)).trans
      (sub_zero _)
  · rw [(freeReplacement A a).shape i j hij]
    simp [correctedFreeDifferential, hij]

/-- Postcomposition with an equality transport preserves the underlying map heterogeneously. -/
private theorem correction_comp_eqToHom_heq {C : Type*} [Category C] {X Y Z : C}
    (φ : X ⟶ Y) (h : Y = Z) : HEq (φ ≫ eqToHom h) φ := by
  subst Z
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The null-homotopy equation cancels the curvature; the product of corrections is zero. -/
private theorem correctedFreeDifferential_comp
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j k : ℤ)
    (hij : (up ℤ).Rel i j) (hjk : (up ℤ).Rel j k) :
    correctedFreeDifferential f A a h i j ≫
      correctedFreeDifferential f A a h j k = 0 := by
  have hj : i + 1 = j := hij
  have hk : j + 1 = k := hjk
  subst j
  subst k
  have htwo : i + 1 + 1 = i + 2 := by omega
  rw [htwo]
  let P := freeReplacement A a
  let d := P.d i (i + 1)
  let e := P.d (i + 1) (i + 2)
  let g := correctionComponent f A a h i (i + 1)
  let l := correctionComponent f A a h (i + 1) (i + 2)
  have hc : curvatureComponent f d e = g ≫ (e ▷ kernelModule f) + d ≫ l := by
    dsimp only [d, e, P, g, l]
    rw [← canonicalClassComponent_eq_curvature f A a i]
    change canonicalClassComponent f A a i =
      correctionComponent f A a h i (i + 1) ≫
          ((freeReplacement A a).d (i + 1) (i + 2) ▷ kernelModule f) +
        (freeReplacement A a).d i (i + 1) ≫ correctionComponent f A a h (i + 1) (i + 2)
    have hc := termwiseCurvatureCochain_homotopy_components f A a h (i - 1)
    unfold correctionComponent termwiseCurvatureHomotopyComponent at *
    convert! hc using 1
    all_goals
      iterate 8
        all_goals first
        | omega
        | refine HEq.trans (correction_comp_eqToHom_heq _ _) ?_
        | congr! 1


  let D := liftFreeLinearMap f d
  let E := liftFreeLinearMap f e
  let G := kernelCorrection f g
  let L := kernelCorrection f l
  have hval (x : freeReplacementGens A a i →₀ R') :
      E.hom (G.hom x) + L.hom (D.hom x) = E.hom (D.hom x) := by
    have hh := congrArg (fun φ ↦ tensorKernelEmbedding f (freeReplacementGens A a (i + 2))
      (φ.hom (reduceFree f (freeReplacementGens A a i) x))) hc
    dsimp only [curvatureComponent] at hh
    rw [tensorKernelEmbedding_kernelComponent f _
      (reduceFree_curvature f d e (P.d_comp_d i (i + 1) (i + 2)))] at hh
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, map_add] at hh
    have hm := tensorKernelEmbedding_map f e (g.hom (reduceFree f _ x))
    have hd := reduceFree_liftFreeLinearMap f d x
    exact (hh.trans (congrArg₂ (fun x y ↦ x + y) hm
      (congrArg (fun z ↦ tensorKernelEmbedding f _ (l.hom z)) hd.symm))).symm
  have hz (x : freeReplacementGens A a i →₀ R') : L.hom (G.hom x) = 0 :=
    congrArg (fun φ ↦ φ.hom x) (kernelCorrection_comp f g l)
  simp only [correctedFreeDifferential, if_pos rfl, if_pos htwo]
  change (D - G) ≫ (E - L) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change E.hom (D.hom x - G.hom x) - L.hom (D.hom x - G.hom x) = 0
  rw [map_sub, map_sub, hz, sub_zero]
  calc
    _ = E.hom (D.hom x) - (E.hom (G.hom x) + L.hom (D.hom x)) := by abel
    _ = 0 := by rw [hval, sub_self]

/-- A complex on the original lifted free modules, constructed from the actual supplied
null homotopy. No existence theorem is used to select its objects or differentials. -/
private def correctedFreeReplacement
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) :
    CochainComplex (ModuleCat.{u} R') ℤ where
  X i := ModuleCat.Free.obj.{u, u} R' (freeReplacementGens A a i)
  d i j := correctedFreeDifferential f A a h i j
  shape i j hij := by
    exact if_neg hij
  d_comp_d' i j k hij hjk := correctedFreeDifferential_comp f A a h i j k hij hjk

/-- Freeness holds in exactly the original arbitrary bases. -/
private theorem correctedFreeReplacement_termwiseFree
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i : ℤ) :
    Module.Free R' ((correctedFreeReplacement f A a h).X i) := by
  change Module.Free R' (freeReplacementGens A a i →₀ R')
  infer_instance

/-- The construction preserves the original strict upper bound `a`. -/
private theorem correctedFreeReplacement_isStrictlyLE
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) :
    (correctedFreeReplacement f A a h).IsStrictlyLE a := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have ho : freeReplacementOffset a i = 0 := by
    dsimp [freeReplacementOffset]
    omega
  change IsZero (ModuleCat.Free.obj.{u, u} R' (freeReplacementGens A a i))
  have hg : freeReplacementGens A a i = PEmpty.{u + 1} := by
    unfold freeReplacementGens
    rw [ho]
    rfl
  rw [hg, IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The matrix of the corrected differential after scalar extension is the original matrix. -/
private theorem correctedFreeDifferential_baseChange
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) (i j : ℤ) :
    freeBaseChangeMap f (correctedFreeDifferential f A a h i j) =
      (freeReplacement A a).d i j := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  change (freeBaseChangeMap f (correctedFreeDifferential f A a h i j)).hom
    (Finsupp.single x 1) = ((freeReplacement A a).d i j).hom (Finsupp.single x 1)
  have hr := reduceFree_correctedFreeDifferential f A a h i j (Finsupp.single x 1)
  rw [reduceFree_single_one] at hr
  ext y
  rw [freeBaseChangeMap_single]
  exact congrArg (fun z ↦ z y) hr

set_option backward.isDefEq.respectTransparency false in
/-- Explicit scalar-extension comparison, using the tensor/Finsupp isomorphisms in each degree.
Both directions are concrete maps; no unproved invertibility assertion supplies data. -/
private def correctedFreeReplacementBaseChangeIso
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (A : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (h : Homotopy (termwiseCurvatureCochain f A a) 0) :
    ((ModuleCat.extendScalars f).mapHomologicalComplex (up ℤ)).obj
      (correctedFreeReplacement f A a h) ≅ freeReplacement A a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ freeBaseChangeIso f (freeReplacementGens A a i)) (by
      intro i j hij
      exact ((freeBaseChangeIso_naturality f (correctedFreeDifferential f A a h i j)).trans
        (congrArg (fun φ ↦ (freeBaseChangeIso f (freeReplacementGens A a i)).hom ≫ φ)
          (correctedFreeDifferential_baseChange f A a h i j))).symm)

/-- The adjunct of `kernelToBaseChange` along extension of scalars `R → S`. -/
def kernelBaseChangeModule (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') :
    (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj (kernelModule f) ⟶
      kernelModule (tensorCodomainRingHom f g) :=
  kernelBaseChange f g

/-- On elementary tensors the adjunct kernel comparison is scalar multiplication of the
image of the kernel element. -/
theorem kernelBaseChangeModule_spec (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (s : tensorCodomain f g) (i : RingHom.ker f) :
    (kernelBaseChangeModule f g).hom (s ⊗ₜ[R] i) =
      s • kernelToBaseChange f g i := rfl

-- The public comparison uses the private degree-zero cochain presentation in its body.
/-- The derived comparison `I[0] ⊗[R]^L S ⟶ J[0]` induced by `kernelBaseChange`. -/
@[no_expose] def kernelBaseChangeDerivedRight (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') :
    (ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj
        (kernelSingle f) ⟶
      kernelSingle (tensorCodomainRingHom f g) :=
  (Functor.LeftDerived.Homotopy.cochainCounit
      (ModuleCat.extendScalars (tensorCodomainIncludeRight f g))).app
      (kernelSingleComplex f) ≫
    DerivedCategory.Q.map
      ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars (tensorCodomainIncludeRight f g))
          (up ℤ) (0 : ℤ)).hom.app (kernelModule f)) ≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} (tensorCodomain f g)) (0 : ℤ)).map
      (kernelBaseChangeModule f g)

/-- Comparison `(K ⊗[R]^L I[2]) ⊗[R]^L S ⟶ (K ⊗[R]^L S) ⊗[S]^L J[2]` induced by
`kernelBaseChange`. -/
def kernelBaseChangeDerived (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : DerivedCategory (ModuleCat.{u} R)) :
    ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj
        (tensorKernelShift f K)) ⟶
      tensorKernelShift (tensorCodomainRingHom f g)
        ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj K) :=
  (Functor.commShiftIso
      (ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g))
      (2 : ℤ)).hom.app (K ⊗[R]^L kernelSingle f) ≫
    (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
      ((ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso
          (tensorCodomainIncludeRight f g) (kernelSingle f)).hom.app K ≫
        (derivedTensorChangeOfRingsMap (tensorCodomainIncludeRight f g)
            (kernelBaseChangeDerivedRight f g)).app K)

/-- Kernel base change using the same witness in its fixed-right tensor component. -/
def kernelBaseChangeDerivedOfWitness (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (w :
      (Functor.Homotopy.toDerived
        (ModuleCat.extendScalars.{u, u, u} (tensorCodomainIncludeRight f g))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
    [Small.{u} R]
    (K : DerivedCategory (ModuleCat.{u} R)) :
    ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj
        (tensorKernelShift f K)) ⟶
      tensorKernelShift (tensorCodomainRingHom f g)
        ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj K) :=
  (Functor.commShiftIso
      (ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g))
      (2 : ℤ)).hom.app (K ⊗[R]^L kernelSingle f) ≫
    (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
      ((ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIsoAppOfWitness
          (tensorCodomainIncludeRight f g) w (kernelSingle f) K).hom ≫
        (derivedTensorChangeOfRingsMap (tensorCodomainIncludeRight f g)
            (kernelBaseChangeDerivedRight f g)).app K)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel comparison is natural in the derived input, including its shift. -/
@[reassoc]
theorem kernelBaseChangeDerived_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    {K L : DerivedCategory (ModuleCat.{u} R)} (α : K ⟶ L) :
    (ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).map
        (tensorKernelShiftMap f α) ≫ kernelBaseChangeDerived f g L =
      kernelBaseChangeDerived f g K ≫
        tensorKernelShiftMap (tensorCodomainRingHom f g)
          ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).map α) := by
  let F := ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)
  let T := DerivedTensor.Right.functor (kernelSingle f)
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  let τ := (ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso
      (tensorCodomainIncludeRight f g) (kernelSingle f)).hom ≫
    derivedTensorChangeOfRingsMap (tensorCodomainIncludeRight f g)
      (kernelBaseChangeDerivedRight f g)
  have hs := (F.commShiftIso (2 : ℤ)).hom.naturality (T.map α)
  have ht := congrArg (fun φ ↦ S.map φ) (τ.naturality α)
  simp only [Functor.comp_map, Functor.map_comp] at hs ht
  simp only [kernelBaseChangeDerived, tensorKernelShiftMap, Category.assoc]
  change F.map ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
      (T.map α)) ≫ (F.commShiftIso (2 : ℤ)).hom.app (T.obj L) ≫ S.map (τ.app L) =
    (F.commShiftIso (2 : ℤ)).hom.app (T.obj K) ≫ S.map (τ.app K) ≫ _
  rw [← Category.assoc, hs]
  simpa only [derivedTensorChangeOfRings, Functor.comp_map, Category.assoc] using
    congrArg (fun φ ↦ (F.commShiftIso (2 : ℤ)).hom.app (T.obj K) ≫ φ) ht


/-- A lift represented by an actual strictly bounded-above complex of projectives.
The bound and the termwise projectivity are part of the predicate, not inferred from
an arbitrary unbounded derived lift. -/
def existsBoundedAboveProjectiveLift (f : R' →+* R)
    (K : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ P : CochainComplex (ModuleCat.{u} R') ℤ, ∃ a : ℤ,
    P.IsStrictlyLE a ∧ (∀ i : ℤ, Projective (P.X i)) ∧
      IsIsomorphic (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars f).mapHomologicalComplex (up ℤ)).obj P)) K

set_option backward.isDefEq.respectTransparency false in
/-- The specified scalar counit computes extension on a bounded-above projective complex. -/
theorem projectiveLift_scalarCounit_isIso (f : R' →+* R)
    (P : CochainComplex (ModuleCat.{u} R') ℤ) (a : ℤ)
    (hP : P.IsStrictlyLE a) (hproj : ∀ i : ℤ, Projective (P.X i)) :
    IsIso ((Functor.LeftDerived.Homotopy.cochainCounit
      (ModuleCat.extendScalars f)).app P) := by
  letI := hP
  letI := hproj
  letI := CochainComplex.isKProjective_of_projective P a
  let F := ModuleCat.extendScalars f
  have hcomp := @Functor.KProjective.computesAt _ _ _ _ _
    (Functor.Homotopy.toDerived F) P inferInstance
  have hiso := Functor.LeftDerived.ComputesAt.isIso_app
    (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso (ModuleCat.{u} R') (up ℤ))
    DerivedCategory.Qh (ModuleCat.derivedExtensionOfScalars f)
    (Functor.LeftDerived.Homotopy.counit F)
    ((HomotopyCategory.quotient (ModuleCat.{u} R') (up ℤ)).obj P)
    hcomp (Functor.LeftDerived.Homotopy.isLeftDerived F)
  dsimp only [Functor.LeftDerived.Homotopy.cochainCounit, NatTrans.comp_app]
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact hiso

set_option backward.isDefEq.respectTransparency false in
/-- Strictly bounded-above projective lifts are equivalent to lifts in `D⁻`.
The reverse direction uses the existing explicit free replacement, only inside a Prop proof. -/
theorem existsBoundedAboveProjectiveLift_iff (f : R' →+* R)
    (K : DerivedCategory (ModuleCat.{u} R)) :
    existsBoundedAboveProjectiveLift f K ↔
      ∃ K' : DerivedCategory (ModuleCat.{u} R'), K'.IsBoundedAbove ∧
        IsIsomorphic ((ModuleCat.derivedExtensionOfScalars f).obj K') K := by
  constructor
  · rintro ⟨P, a, hP, hproj, ⟨e⟩⟩
    letI := hP
    refine ⟨DerivedCategory.Q.obj P, ⟨a, inferInstance⟩, ?_⟩
    exact ⟨CategoryTheory.IsIso.toIso (projectiveLift_scalarCounit_isIso f P a hP hproj) ≪≫ e⟩
  · rintro ⟨K', hK', ⟨e⟩⟩
    let A := boundedRepresentative K' hK'
    let a := isBoundedAboveBound K' hK'
    let P := freeReplacement A a
    refine ⟨P, a, freeReplacement_isStrictlyLE A a, ?_, ?_⟩
    · intro i
      letI := freeReplacement_termwiseFree A a i
      infer_instance
    · exact ⟨(CategoryTheory.IsIso.toIso
        (freeReplacement_scalarCounit_isIso f A a)).symm ≪≫
        (ModuleCat.derivedExtensionOfScalars f).mapIso (freeModelIso K' hK') ≪≫ e⟩

/-- The obstruction vanishes exactly when the derived object lifts across the square-zero extension. -/
theorem canonicalClass_eq_zero_iff (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    canonicalClass f K hK = 0 ↔
      ∃ K' : DerivedCategory (ModuleCat.{u} R'),
        IsIsomorphic ((ModuleCat.derivedExtensionOfScalars f).obj K') K := sorry

/-- Vanishing of the curvature obstruction produces a strictly bounded-above
projective lift. This is the bounded existence assertion, stronger than merely
quantifying an arbitrary object of the unbounded derived category. -/
theorem existsBoundedAboveProjectiveLift_of_canonicalClass_eq_zero
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove)
    (hω : canonicalClass f K hK = 0) :
    existsBoundedAboveProjectiveLift f K := by
  obtain ⟨h⟩ := termwiseCurvatureCochain_nullHomotopic_of_canonicalClass_eq_zero f K hK hω
  let A := boundedRepresentative K hK
  let a := isBoundedAboveBound K hK
  refine ⟨correctedFreeReplacement f A a h, a,
    correctedFreeReplacement_isStrictlyLE f A a h, ?_, ?_⟩
  · intro i
    letI := correctedFreeReplacement_termwiseFree f A a h i
    infer_instance
  · exact ⟨DerivedCategory.Q.mapIso (correctedFreeReplacementBaseChangeIso f A a h) ≪≫
      freeModelIso K hK⟩

/-- The bounded obstruction criterion, with its strict bound and projectivity visible. -/
theorem canonicalClass_eq_zero_iff_existsBoundedAboveProjectiveLift
    (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : K.IsBoundedAbove) :
    canonicalClass f K hK = 0 ↔ existsBoundedAboveProjectiveLift f K := by
  constructor
  · exact existsBoundedAboveProjectiveLift_of_canonicalClass_eq_zero f K hK
  · intro h
    obtain ⟨K', _, he⟩ := (existsBoundedAboveProjectiveLift_iff f K).mp h
    exact (canonicalClass_eq_zero_iff f K hK).mpr ⟨K', he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The obstruction is natural in morphisms between bounded-above derived modules. -/
theorem canonicalClass_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    {K L : DerivedCategory (ModuleCat.{u} R)}
    (hK : K.IsBoundedAbove) (hL : L.IsBoundedAbove) (α : K ⟶ L) :
    canonicalClass f K hK ≫ tensorKernelShiftMap f α =
      α ≫ canonicalClass f L hL := by
  let eK := freeModelIso K hK
  let eL := freeModelIso L hL
  obtain ⟨β, hβ⟩ := freeReplacement_hom_surjective (boundedRepresentative K hK)
    (isBoundedAboveBound K hK)
    (freeReplacement (boundedRepresentative L hL) (isBoundedAboveBound L hL))
    (eK.hom ≫ α ≫ eL.inv)
  have hn := canonicalClass_freeModel_natural f
    (boundedRepresentative K hK) (boundedRepresentative L hL)
    (isBoundedAboveBound K hK) (isBoundedAboveBound L hL) β
  let T := DerivedTensor.Right.functor (kernelSingle f) ⋙
    shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)
  change canonicalClass f K hK ≫ T.map α = α ≫ canonicalClass f L hL
  rw [canonicalClass_eq_freeModel, canonicalClass_eq_freeModel]
  have he : eK.hom ≫ α = DerivedCategory.Q.map β ≫ eL.hom := by
    rw [hβ]
    simp [Category.assoc]
  have hi : α ≫ eL.inv = eK.inv ≫ DerivedCategory.Q.map β := by
    rw [hβ]
    simp [Category.assoc]
  simp only [Category.assoc]
  change eK.inv ≫ _ ≫ _ ≫ _ ≫ T.map eK.hom ≫ T.map α =
    α ≫ eL.inv ≫ _ ≫ _ ≫ _ ≫ T.map eL.hom
  rw [← T.map_comp, he, T.map_comp]
  rw [← Category.assoc α eL.inv, hi]
  simpa only [T, Functor.comp_map, Category.assoc, tensorKernelShiftMap] using
    (congrArg (fun φ ↦ eK.inv ≫ φ ≫ T.map eL.hom) hn).symm


/-- A cochain complex with specified free generators and actual matrices.
The presentation does not select a basis from a freeness certificate. -/
private structure BasedFreeComplex (R : Type u) [CommRing R] where
  gens : ℤ → Type u
  d : ∀ i j, ModuleCat.Free.obj.{u, u} R (gens i) ⟶
    ModuleCat.Free.obj.{u, u} R (gens j)
  shape : ∀ i j, ¬ (up ℤ).Rel i j → d i j = 0
  sq : ∀ i j k, d i j ≫ d j k = 0

/-- Forget only the displayed bases. -/
private abbrev BasedFreeComplex.complex (P : BasedFreeComplex R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X i := ModuleCat.Free.obj.{u, u} R (P.gens i)
  d := P.d
  shape := P.shape
  d_comp_d' i j k _ _ := P.sq i j k

/-- The existing replacement with its existing generators and matrices. -/
private def basedFreeReplacement (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    BasedFreeComplex R where
  gens := freeReplacementGens K a
  d := (freeReplacement K a).d
  shape := (freeReplacement K a).shape
  sq := (freeReplacement K a).d_comp_d

/-- Actual tensor extension with the original generators. -/
private abbrev basedFreeBaseChange {S : Type u} [CommRing S] (σ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) : BasedFreeComplex S where
  gens := freeReplacementGens K a
  d := (freeReplacementBaseChange σ K a).d
  shape := (freeReplacementBaseChange σ K a).shape
  sq := (freeReplacementBaseChange σ K a).d_comp_d

set_option backward.isDefEq.respectTransparency false in
private def basedCurvatureCochain (f : R' →+* R) [f.IsSquareZeroExtension]
    (P : BasedFreeComplex R) :
    P.complex ⟶ (tensorKernelComplex f P.complex)⟦(2 : ℤ)⟧ where
  f i :=
    curvatureComponent f (P.d i (i + 1)) (P.d (i + 1) (i + 2)) ≫
      ιTensorObj P.complex (kernelSingleComplex f)
        (i + 2) 0 (i + 2) (add_zero (i + 2))
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [CochainComplex.shiftFunctor_obj_d']
    simp only [Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d f _ (i + 2) (i + 1 + 2) (by omega),
      ← Category.assoc]
    have hc := curvatureComponent_comm f (P.d i (i + 1))
      (P.d (i + 1) (i + 2)) (P.d (i + 2) (i + 1 + 2))
      (P.complex.d_comp_d _ _ _) (P.complex.d_comp_d _ _ _)
    have hi : i + 1 + 1 = i + 2 := by omega
    rw [congrArg (fun n : ℤ ↦ curvatureComponent f (P.d (i + 1) n)
      (P.d n (i + 1 + 2))) hi]
    simpa only [Category.assoc] using congrArg (fun φ ↦ φ ≫
      ιTensorObj P.complex (kernelSingleComplex f) (i + 1 + 2) 0 (i + 1 + 2) (add_zero _)) hc

set_option backward.isDefEq.respectTransparency false in
private def basedDefectHom (f : R' →+* R) [f.IsSquareZeroExtension]
    (P T : BasedFreeComplex R)
    (α : P.complex ⟶ T.complex) (i j : ℤ) :
    P.complex.X i ⟶
      ((tensorKernelComplex f T.complex)⟦(2 : ℤ)⟧).X j :=
  if i = j + 1 then
    defectComponent f (P.d i (j + 2))
        (T.d i (j + 2)) (α.f i) (α.f (j + 2)) ≫
      ιTensorObj T.complex (kernelSingleComplex f) (j + 2) 0 (j + 2) (add_zero _)
  else 0

set_option backward.isDefEq.respectTransparency false in
private def basedDefectHomotopy (f : R' →+* R) [f.IsSquareZeroExtension]
    (P T : BasedFreeComplex R)
    (α : P.complex ⟶ T.complex) :
    Homotopy (α ≫ basedCurvatureCochain f T)
      (basedCurvatureCochain f P ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
          (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) where
  hom := basedDefectHom f P T α
  zero i j hij := by
    change ¬ j + 1 = i at hij
    simp only [basedDefectHom, if_neg (Ne.symm hij)]
  comm i := by
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, i = k + 1 := ⟨i - 1, by omega⟩
    rw [dNext_eq _ (show (up ℤ).Rel (k + 1) (k + 2) from by change k + 1 + 1 = k + 2; omega),
      prevD_eq _ (show (up ℤ).Rel k (k + 1) from rfl)]
    dsimp only [HomologicalComplex.comp_f, basedCurvatureCochain]
    simp only [basedDefectHom, if_pos (by omega : k + 2 = k + 1 + 1), if_true,
      CochainComplex.shiftFunctor_obj_d', CochainComplex.shiftFunctor_map_f',
      Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul, Category.assoc]
    rw [tensorKernelComplex_ι_d f _ (k + 2) (k + 1 + 2) (by omega),
      tensorKernelComplex_ι_map]
    have hc := congrArg
      (fun φ ↦ φ ≫ ιTensorObj T.complex (kernelSingleComplex f)
        (k + 1 + 2) 0 (k + 1 + 2) (add_zero _))
      (curvatureComponent_defect f
        (P.d (k + 1) (k + 2)) (P.d (k + 2) (k + 1 + 2))
        (T.d (k + 1) (k + 2)) (T.d (k + 2) (k + 1 + 2))
        (α.f (k + 1)) (α.f (k + 2)) (α.f (k + 1 + 2))
        (P.complex.d_comp_d _ _ _) (T.complex.d_comp_d _ _ _)
        (α.comm (k + 1) (k + 2)) (α.comm (k + 2) (k + 1 + 2)))
    simp only [Preadditive.add_comp, Category.assoc] at hc
    have hi : k + 1 + 1 = k + 2 := by omega
    rw [congrArg (fun n : ℤ ↦ curvatureComponent f (T.d (k + 1) n)
      (T.d n (k + 1 + 2))) hi,
      congrArg (fun n : ℤ ↦ curvatureComponent f (P.d (k + 1) n)
        (P.d n (k + 1 + 2))) hi]
    exact hc.trans (congrArg (fun φ ↦ φ + _) (add_comm _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem basedCurvatureCochain_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (P T : BasedFreeComplex R)
    (α : P.complex ⟶ T.complex) :
    DerivedCategory.Q.map α ≫ DerivedCategory.Q.map (basedCurvatureCochain f T) =
      DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
        DerivedCategory.Q.map
          ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
            (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) := by
  simpa only [CategoryTheory.Functor.map_comp] using
    DerivedCategory.Q_map_eq_of_homotopy (ModuleCat.{u} R) (basedDefectHomotopy f P T α)

set_option backward.isDefEq.respectTransparency false in
private def basedTensorComparisonIso (f : R' →+* R) [f.IsSquareZeroExtension]
    (P : BasedFreeComplex R) (hP : P.complex.IsKFlat) :
    DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj P.complex)
        (DerivedCategory.Q.obj (kernelSingleComplex f)) ≅
      DerivedCategory.Q.obj (tensorKernelComplex f P.complex) :=
  ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft
    P.complex (kernelSingleComplex f) hP

set_option backward.isDefEq.respectTransparency false in
private def basedToDerivedTensor (f : R' →+* R) [f.IsSquareZeroExtension]
    (P : BasedFreeComplex R) (hP : P.complex.IsKFlat) :
    DerivedCategory.Q.obj (tensorKernelComplex f P.complex) ⟶
      DerivedCategory.Q.obj P.complex ⊗[R]^L kernelSingle f :=
  (basedTensorComparisonIso f P hP).inv ≫
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f)
      (DerivedCategory.Q.obj P.complex)).inv

set_option backward.isDefEq.respectTransparency false in
private theorem basedToDerivedTensor_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (P T : BasedFreeComplex R) (hP : P.complex.IsKFlat) (hT : T.complex.IsKFlat)
    (α : P.complex ⟶ T.complex) :
    DerivedCategory.Q.map (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f))) ≫
        basedToDerivedTensor f T hT =
      basedToDerivedTensor f P hP ≫
        (DerivedTensor.Right.functor (kernelSingle f)).map (DerivedCategory.Q.map α) := by
  have hc := tensorCounit_natural α (𝟙 (kernelSingleComplex f))
  have hi := (DerivedTensor.Bifunctor.Right.iso (kernelSingle f)).inv.naturality
    (DerivedCategory.Q.map α)
  apply (cancel_epi (basedTensorComparisonIso f P hP).hom).1
  dsimp only [basedToDerivedTensor]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change _ = (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f)
    (DerivedCategory.Q.obj P.complex)).inv ≫ _
  rw [show (basedTensorComparisonIso f P hP).hom =
    DerivedTensor.Bifunctor.counitAppOfQ P.complex (kernelSingleComplex f) from rfl]
  rw [← hc]
  simp only [DerivedCategory.Q.map_id, Category.assoc]
  change _ ≫ (basedTensorComparisonIso f T hT).hom ≫
    (basedTensorComparisonIso f T hT).inv ≫ _ = _
  simp only [Iso.hom_inv_id_assoc]
  exact hi

set_option backward.isDefEq.respectTransparency false in
private theorem basedCurvature_natural (f : R' →+* R) [f.IsSquareZeroExtension]
    (P T : BasedFreeComplex R) (hP : P.complex.IsKFlat) (hT : T.complex.IsKFlat)
    (α : P.complex ⟶ T.complex) :
    DerivedCategory.Q.map α ≫ DerivedCategory.Q.map (basedCurvatureCochain f T) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f T.complex) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (basedToDerivedTensor f T hT) =
      DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f P.complex) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (basedToDerivedTensor f P hP) ≫ tensorKernelShiftMap f (DerivedCategory.Q.map α) := by
  have hω := basedCurvatureCochain_natural f P T α
  have hs := (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.naturality
    (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))
  have ht := congrArg (fun φ ↦
    (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map φ)
    (basedToDerivedTensor_natural f P T hP hT α)
  simp only [Functor.comp_map] at hs
  simp only [Functor.map_comp] at ht
  dsimp only [tensorKernelShiftMap]
  calc
    _ = DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
        (DerivedCategory.Q.map
          ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
            (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) ≫
          (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
            (tensorKernelComplex f T.complex)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (basedToDerivedTensor f T hT) := by
      simpa only [Category.assoc] using congrArg
        (fun φ ↦ φ ≫ (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f T.complex) ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
            (basedToDerivedTensor f T hT)) hω
    _ = DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f P.complex) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (DerivedCategory.Q.map (HomologicalComplex.tensorHom α (𝟙 (kernelSingleComplex f)))) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (basedToDerivedTensor f T hT) := by
      convert congrArg
        (fun φ ↦ DerivedCategory.Q.map (basedCurvatureCochain f P) ≫ φ ≫
          (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
            (basedToDerivedTensor f T hT)) hs using 1 <;>
        try simp only [Category.assoc]
      all_goals rfl
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun φ ↦ DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
          (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
            (tensorKernelComplex f P.complex) ≫ φ) ht

-- The public map uses private cochain machinery only in its implementation.

/-- Curvature with the canonical tensor counit on a specified K-flat free complex. -/
private def basedClass (f : R' →+* R) [f.IsSquareZeroExtension]
    (P : BasedFreeComplex R) (hP : P.complex.IsKFlat) :
    DerivedCategory.Q.obj P.complex ⟶ tensorKernelShift f (DerivedCategory.Q.obj P.complex) :=
  DerivedCategory.Q.map (basedCurvatureCochain f P) ≫
    (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (tensorKernelComplex f P.complex) ≫
    (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
      (basedToDerivedTensor f P hP)

set_option backward.isDefEq.respectTransparency false in
/-- The old cochain formula agrees with curvature in its displayed bases. -/
private theorem basedCurvatureCochain_freeReplacement (f : R' →+* R)
    [f.IsSquareZeroExtension] (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    basedCurvatureCochain f (basedFreeReplacement K a) = canonicalClass_ofFree f K a := by
  ext i
  dsimp only [basedCurvatureCochain, canonicalClass_ofFree]
  rw [canonicalClassComponent_eq_curvature]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Model independence follows by representing the specified comparison out of
the bounded-above free replacement and applying its actual defect homotopy. -/
private theorem canonicalClass_eq_basedClass (f : R' →+* R) [f.IsSquareZeroExtension]
    (P : BasedFreeComplex R) (hP : P.complex.IsKFlat)
    (hQ : (DerivedCategory.Q.obj P.complex).IsBoundedAbove) :
    canonicalClass f (DerivedCategory.Q.obj P.complex) hQ = basedClass f P hP := by
  let K := DerivedCategory.Q.obj P.complex
  let A := boundedRepresentative K hQ
  let a := isBoundedAboveBound K hQ
  let e := freeModelIso K hQ
  obtain ⟨β, hβ⟩ := freeReplacement_hom_surjective A a P.complex e.hom
  have hn := basedCurvature_natural f (basedFreeReplacement A a) P
    (freeReplacement_isKFlat A a) hP β
  have hn' : DerivedCategory.Q.map β ≫ basedClass f P hP =
      basedClass f (basedFreeReplacement A a) (freeReplacement_isKFlat A a) ≫
        tensorKernelShiftMap f (DerivedCategory.Q.map β) := by
    simpa only [basedClass, Category.assoc] using hn
  rw [hβ] at hn' 
  rw [canonicalClass_eq_freeModel]
  have heq : basedClass f (basedFreeReplacement A a) (freeReplacement_isKFlat A a) =
      DerivedCategory.Q.map (canonicalClass_ofFree f A a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex f (freeReplacement A a)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map
          (termwiseToDerivedTensor f A a) := by
    unfold basedClass
    rw [basedCurvatureCochain_freeReplacement]
    rfl
  calc
    _ = e.inv ≫ basedClass f (basedFreeReplacement A a) (freeReplacement_isKFlat A a) ≫
        tensorKernelShiftMap f e.hom := by
      rw [heq]
      simp only [Category.assoc]
      rfl
    _ = e.inv ≫ (e.hom ≫ basedClass f P hP) := by rw [hn']
    _ = _ := by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Curvature after reselecting coefficient lifts on the actual tensor model
computes its public canonical class, without a model-identification premise. -/
private theorem baseChangeCurvatureCochain_eq_canonicalClass (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (hQ : (DerivedCategory.Q.obj
      (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)).IsBoundedAbove) :
    canonicalClass (tensorCodomainRingHom f g)
      (DerivedCategory.Q.obj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)) hQ =
      DerivedCategory.Q.map (baseChangeCurvatureCochain f g true K a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app
          (tensorKernelComplex (tensorCodomainRingHom f g)
            (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
          (basedToDerivedTensor (tensorCodomainRingHom f g)
            (basedFreeBaseChange (tensorCodomainIncludeRight f g) K a)
            (freeReplacementBaseChange_isKFlat (tensorCodomainIncludeRight f g) K a)) := by
  exact canonicalClass_eq_basedClass (tensorCodomainRingHom f g)
    (basedFreeBaseChange (tensorCodomainIncludeRight f g) K a)
    (freeReplacementBaseChange_isKFlat (tensorCodomainIncludeRight f g) K a) hQ

/-- The tensor-extended free model is cohomologically bounded above at its
original upper bound. This certificate does not invoke preservation of bounds by
an abstract derived functor. -/
private theorem freeReplacementBaseChange_isBoundedAbove {S : Type u} [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    (DerivedCategory.Q.obj (freeReplacementBaseChange σ K a)).IsBoundedAbove := by
  letI := freeReplacementBaseChange_isStrictlyLE σ K a
  exact ⟨a, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the derived scalar extension itself, the canonical obstruction is the
curvature on the actual tensor-extended free model, transported through the
specified scalar counit. The model-independence assertion is proved above. -/
private theorem canonicalClass_derivedBaseChange_eq_model (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (hQ : ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj
      (DerivedCategory.Q.obj (freeReplacement K a))).IsBoundedAbove) :
    canonicalClass (tensorCodomainRingHom f g)
      ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj
        (DerivedCategory.Q.obj (freeReplacement K a))) hQ =
      (freeReplacementDerivedBaseChangeIso (tensorCodomainIncludeRight f g) K a).hom ≫
        basedClass (tensorCodomainRingHom f g)
          (basedFreeBaseChange (tensorCodomainIncludeRight f g) K a)
          (freeReplacementBaseChange_isKFlat (tensorCodomainIncludeRight f g) K a) ≫
        tensorKernelShiftMap (tensorCodomainRingHom f g)
          (freeReplacementDerivedBaseChangeIso (tensorCodomainIncludeRight f g) K a).inv := by
  let σ := tensorCodomainIncludeRight f g
  let e := freeReplacementDerivedBaseChangeIso σ K a
  have hn := canonicalClass_natural (tensorCodomainRingHom f g) hQ
    (freeReplacementBaseChange_isBoundedAbove σ K a) e.hom
  have hm := canonicalClass_eq_basedClass (tensorCodomainRingHom f g)
    (basedFreeBaseChange σ K a) (freeReplacementBaseChange_isKFlat σ K a)
    (freeReplacementBaseChange_isBoundedAbove σ K a)
  change canonicalClass (tensorCodomainRingHom f g)
      (DerivedCategory.Q.obj (freeReplacementBaseChange σ K a)) _ = _ at hm
  rw [hm] at hn
  let T := DerivedTensor.Right.functor (kernelSingle (tensorCodomainRingHom f g)) ⋙
    shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  change _ ≫ T.map e.hom = _ at hn
  change _ = e.hom ≫ _ ≫ T.map e.inv
  simpa only [Category.assoc, ← T.map_comp, Iso.hom_inv_id, T.map_id, Category.comp_id]
    using congrArg (fun φ ↦ φ ≫ T.map e.inv) hn

set_option backward.isDefEq.respectTransparency false in
/-- The right-hand kernel map has precisely the scalar-extension counit followed
by the localized ordinary comparison. This records the cochain endpoint of the
kernel comparison, without assuming that the kernel is flat. -/
theorem kernelBaseChangeDerivedRight_cochain (f : R' →+* R)
    [f.IsSquareZeroExtension] {S' : Type u} [CommRing S'] (g : R' →+* S') :
    kernelBaseChangeDerivedRight f g =
      (Functor.LeftDerived.Homotopy.cochainCounit
        (ModuleCat.extendScalars (tensorCodomainIncludeRight f g))).app
        ((HomologicalComplex.single (ModuleCat.{u} R) (up ℤ) (0 : ℤ)).obj (kernelModule f)) ≫
      DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex
            (ModuleCat.extendScalars (tensorCodomainIncludeRight f g))
            (up ℤ) (0 : ℤ)).hom.app (kernelModule f) ≫
          (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
            (kernelBaseChangeModule f g)) := by
  simp only [Functor.map_comp, kernelBaseChangeDerivedRight]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-right scalar comparison retains the defining two-variable counit
square. The outer isomorphisms merely pass between the two tensor owners. -/
theorem fixedRightComparison_counit {S : Type u} [CommRing S]
    (σ : R →+* S) (P N : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    (ModuleCat.derivedExtensionOfScalars σ).map
        (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
          (DerivedCategory.Qh.obj P) (DerivedCategory.Qh.obj N)).inv ≫
      (ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso σ
        (DerivedCategory.Qh.obj N)).hom.app (DerivedCategory.Qh.obj P) ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Qh.obj P))
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Qh.obj N))).hom ≫
      (ModuleCat.DerivedExtension.Tensor.targetCounit σ).app (P, N) =
    (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (P, N) ≫
      (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh S)
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor S)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app (P, N) := by
  have hc := NatTrans.congr_app (ModuleCat.DerivedExtension.Tensor.comparison_counit σ) (P, N)
  change (ModuleCat.DerivedExtension.Tensor.comparison σ).app
      (DerivedCategory.Qh.obj P, DerivedCategory.Qh.obj N) ≫ _ = _ at hc
  let F := ModuleCat.derivedExtensionOfScalars σ
  let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (DerivedCategory.Qh.obj P) (DerivedCategory.Qh.obj N)
  let eS := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (F.obj (DerivedCategory.Qh.obj P)) (F.obj (DerivedCategory.Qh.obj N))
  change F.map eR.inv ≫
    (F.map eR.hom ≫ (ModuleCat.DerivedExtension.Tensor.comparisonIso σ).hom.app
      (DerivedCategory.Qh.obj P, DerivedCategory.Qh.obj N) ≫ eS.inv) ≫ eS.hom ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (F.map eR.inv) (F.map eR.hom),
    ← F.map_comp, eR.inv_hom_id, F.map_id, Category.id_comp]
  exact hc


set_option backward.isDefEq.respectTransparency false in
/-- The public right vertical arrow, including its shift, written using the
localized ordinary kernel map and the two-variable tensor owner. The scalar
counit on the kernel occurs in the forward direction only. -/
theorem kernelBaseChangeDerived_cochain (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : DerivedCategory (ModuleCat.{u} R)) :
    let σ := tensorCodomainIncludeRight f g
    let F := ModuleCat.derivedExtensionOfScalars σ
    let I := (HomologicalComplex.single (ModuleCat.{u} R) (up ℤ) (0 : ℤ)).obj
      (kernelModule f)
    let β := (HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.extendScalars σ) (up ℤ) (0 : ℤ)).hom.app (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    kernelBaseChangeDerived f g K =
      (F.commShiftIso (2 : ℤ)).hom.app (K ⊗[R]^L kernelSingle f) ≫
      (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
        ((ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso σ
            (kernelSingle f)).hom.app K ≫
          (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
            (F.obj K) (F.obj (kernelSingle f))).hom ≫
          DerivedTensor.Bifunctor.functor.map (Prod.mkHom (𝟙 (F.obj K))
            ((Functor.LeftDerived.Homotopy.cochainCounit (ModuleCat.extendScalars σ)).app I ≫
              DerivedCategory.Q.map β)) ≫
          (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
            (F.obj K) (kernelSingle (tensorCodomainRingHom f g))).inv) := by
  dsimp only
  rw [kernelBaseChangeDerived, derivedTensorChangeOfRingsMap_app,
    kernelBaseChangeDerivedRight_cochain]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing the fixed-right comparison with an actual map of homotopy
complexes retains the ordinary tensor counit square. In particular the right
factor need not be flat: its scalar counit is used only in the forward direction. -/
theorem fixedRightComparison_map_counit {S : Type u} [CommRing S]
    (σ : R →+* S) (P N : HomotopyCategory (ModuleCat.{u} R) (up ℤ))
    (J : HomotopyCategory (ModuleCat.{u} S) (up ℤ))
    (β : ((ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)).obj N ⟶ J) :
    let F := ModuleCat.derivedExtensionOfScalars σ
    let H := (ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} S)
    let ε := ModuleCat.derivedExtensionOfScalarsCounit σ
    F.map (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (DerivedCategory.Qh.obj P) (DerivedCategory.Qh.obj N)).inv ≫
      (ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso σ
        (DerivedCategory.Qh.obj N)).hom.app (DerivedCategory.Qh.obj P) ≫
      (derivedTensorChangeOfRingsMap σ (ε.app N ≫ DerivedCategory.Qh.map β)).app
        (DerivedCategory.Qh.obj P) ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Qh.obj P)) (DerivedCategory.Qh.obj J)).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 (DerivedCategory.Qh.obj J))) ≫
      (ModuleCat.DerivedExtension.Tensor.tensorCounit S).app (H.obj P, J) =
    (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (P, N) ≫
      (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh S)
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor S)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app (P, N) ≫
      DerivedCategory.Qh.map (𝟙 (H.obj P) ⊗ₘ β) := by
  dsimp only
  let F := ModuleCat.derivedExtensionOfScalars σ
  let H := (ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} S)
  let ε := ModuleCat.derivedExtensionOfScalarsCounit σ
  have hm : T.map (Prod.mkHom (𝟙 (F.obj (DerivedCategory.Qh.obj P)))
        (ε.app N ≫ DerivedCategory.Qh.map β)) ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 (DerivedCategory.Qh.obj J))) =
      T.map (Prod.mkHom (ε.app P) (ε.app N)) ≫
        T.map (Prod.mkHom (𝟙 (DerivedCategory.Qh.obj (H.obj P)))
          (DerivedCategory.Qh.map β)) := by
    rw [← T.map_comp, ← T.map_comp]
    congr 1
    ext
    · change 𝟙 _ ≫ ε.app P = ε.app P ≫ 𝟙 _
      rw [Category.id_comp]
      exact (Category.comp_id _).symm
    · change (ε.app N ≫ DerivedCategory.Qh.map β) ≫ 𝟙 _ =
        ε.app N ≫ DerivedCategory.Qh.map β
      exact Category.comp_id _
  have hn := (ModuleCat.DerivedExtension.Tensor.tensorCounit S).naturality
    (Prod.mkHom (𝟙 (H.obj P)) β)
  simp only [Functor.comp_map, Functor.prod_map, DerivedCategory.Qh.map_id] at hn
  change T.map (Prod.mkHom (𝟙 (DerivedCategory.Qh.obj (H.obj P)))
      (DerivedCategory.Qh.map β)) ≫ _ =
    (ModuleCat.DerivedExtension.Tensor.tensorCounit S).app (H.obj P, H.obj N) ≫
      DerivedCategory.Qh.map (𝟙 (H.obj P) ⊗ₘ β) at hn
  rw [derivedTensorChangeOfRingsMap_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (T.map _) (T.map _) _, hm]
  simp only [Category.assoc]
  rw [hn]
  have hc := congrArg (fun φ ↦ φ ≫ DerivedCategory.Qh.map (𝟙 (H.obj P) ⊗ₘ β))
    (fixedRightComparison_counit σ P N)
  simp only [ModuleCat.DerivedExtension.Tensor.targetCounit,
    Functor.LeftDerived.TensorComparison.targetCounit_app,
    ModuleCat.DerivedExtension.Tensor.extensionCounit,
    ModuleCat.DerivedExtension.Tensor.homotopyExtension,
    ModuleCat.DerivedExtension.Tensor.derivedTensor, H, Category.assoc] at hc
  convert hc using 1
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On the degree-zero summand the inverse cochain tensorator is the ordinary
scalar-extension tensor comparison, before changing the kernel. -/
private theorem termwiseKernelInclusion_scalarTensor
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P (kernelSingleComplex f))
    U.map (ιTensorObj P (kernelSingleComplex f) i 0 i (add_zero i)) ≫ μ.inv.f i =
      (Functor.Monoidal.μIso U (P.X i) (kernelModule f)).inv ≫
        ιTensorObj (E.obj P) (E.obj (kernelSingleComplex f)) i 0 i (add_zero i) := by
  dsimp only
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P (kernelSingleComplex f))
  let ν := Functor.Monoidal.μIso U (P.X i) (kernelModule f)
  change U.map (ιTensorObj P (kernelSingleComplex f) i 0 i (add_zero i)) ≫ μ.inv.f i =
    ν.inv ≫ ιTensorObj (E.obj P) (E.obj (kernelSingleComplex f)) i 0 i (add_zero i)
  apply (cancel_mono (μ.hom.f i)).1
  calc
    _ = U.map (ιTensorObj P (kernelSingleComplex f) i 0 i (add_zero i)) := by
      rw [Category.assoc, ← HomologicalComplex.comp_f, μ.inv_hom_id,
        HomologicalComplex.id_f]
      exact Category.comp_id _
    _ = _ := by
      rw [Category.assoc]
      change _ = ν.inv ≫ (ιTensorObj (E.obj P) (E.obj (kernelSingleComplex f))
        i 0 i (add_zero i) ≫ (Functor.Cochain.tensorComparison U P (kernelSingleComplex f)).f i)
      rw [Functor.Cochain.ι_tensorComparison]
      change _ = ν.inv ≫ ν.hom ≫ _
      rw [← Category.assoc, ν.inv_hom_id, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary free-kernel comparison followed by the degree-zero inclusion
is the inverse total tensorator followed by the actual cochain kernel map. -/
private theorem freeKernelBaseChangeCochain_comp_inclusion
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P (kernelSingleComplex f))
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    E.map (termwiseKernelInclusion f P) ≫ μ.inv ≫
        HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β =
      freeKernelBaseChangeCochain f g K a ≫
        termwiseKernelInclusion (tensorCodomainRingHom f g)
          (freeReplacementBaseChange σ K a) := by
  dsimp only
  ext i : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    termwiseKernelInclusion, freeKernelBaseChangeCochain]
  erw [← Category.assoc, termwiseKernelInclusion_scalarTensor f
    (tensorCodomainIncludeRight f g) (freeReplacement K a) i]
  simp only [Category.assoc]
  change _ ≫ (ιMapBifunctor
      (((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).mapHomologicalComplex (up ℤ)).obj
        (freeReplacement K a))
      (((ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).mapHomologicalComplex (up ℤ)).obj
        (kernelSingleComplex f))
      (curriedTensor (ModuleCat.{u} (tensorCodomain f g))) (up ℤ) i 0 i (add_zero i) ≫
      (mapBifunctorMap _ _ (curriedTensor _) (up ℤ)).f i) = _
  rw [ι_mapBifunctorMap]
  change _ ≫
      ((freeBaseChangeIso (tensorCodomainIncludeRight f g) (freeReplacementGens K a i)).hom ▷
        (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).obj (kernelModule f)) ≫
      (ModuleCat.Free.obj.{u, u} (tensorCodomain f g) (freeReplacementGens K a i) ◁
        kernelBaseChangeModule f g) ≫
      ιTensorObj (freeReplacementBaseChange (tensorCodomainIncludeRight f g) K a)
        (kernelSingleComplex (tensorCodomainRingHom f g)) i 0 i (add_zero i) = _
  erw [← whisker_exchange_assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature square on total tensor complexes uses the same inverse
scalar-extension tensorator as the public derived comparison, including shift by two. -/
private theorem curvatureCochain_baseChange_totalTensor
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P (kernelSingleComplex f))
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    E.map (canonicalClass_ofFree f K a) ≫
        (E.commShiftIso (2 : ℤ)).hom.app (tensorKernelComplex f P) ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} (tensorCodomain f g)) ℤ) (2 : ℤ)).map
          (μ.inv ≫ HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β) =
      (freeReplacementBaseChangeIso σ K a).hom ≫ baseChangeCurvatureCochain f g false K a := by
  dsimp only
  let E := (ModuleCat.extendScalars (tensorCodomainIncludeRight f g)).mapHomologicalComplex (up ℤ)
  let S := shiftFunctor (CochainComplex (ModuleCat.{u} (tensorCodomain f g)) ℤ) (2 : ℤ)
  have hs := (E.commShiftIso (2 : ℤ)).hom.naturality
    (termwiseKernelInclusion f (freeReplacement K a))
  simp only [Functor.comp_map] at hs
  rw [← termwiseCurvatureCochain_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (E.map
      ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map
        (termwiseKernelInclusion f (freeReplacement K a)))), hs]
  have ht := congrArg (fun φ ↦ E.map (termwiseCurvatureCochain f K a) ≫
    (E.commShiftIso (2 : ℤ)).hom.app (termwiseKernelComplex f (freeReplacement K a)) ≫
      S.map φ) (freeKernelBaseChangeCochain_comp_inclusion f g K a)
  simpa only [Functor.map_comp, Category.assoc] using
    ht.trans (curvatureCochain_baseChange_square f g K a)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The total-tensor curvature square after Q and the canonical shift
comparison. Its right map is the one used in the derived transport below. -/
private theorem curvatureCochain_baseChange_totalTensor_Q
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let PS := freeReplacementBaseChange σ K a
    let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    DerivedCategory.Q.map (E.map (canonicalClass_ofFree f K a)) ≫
        DerivedCategory.Q.map ((E.commShiftIso (2 : ℤ)).hom.app (P ⊗ I)) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (E.obj (P ⊗ I)) ≫
        S.map (DerivedCategory.Q.map
          (μ.inv ≫ HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β)) =
      DerivedCategory.Q.map (freeReplacementBaseChangeIso σ K a).hom ≫
        DerivedCategory.Q.map (baseChangeCurvatureCochain f g false K a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (PS ⊗ J) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let J := kernelSingleComplex (tensorCodomainRingHom f g)
  let PS := freeReplacementBaseChange σ K a
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let ρ := μ.inv ≫ HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β
  have hs := (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.naturality ρ
  simp only [Functor.comp_map] at hs
  have h := congrArg (fun φ ↦ DerivedCategory.Q.map φ ≫
    (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (PS ⊗ J))
    (curvatureCochain_baseChange_totalTensor f g K a)
  simp only [DerivedCategory.Q.map_comp, Category.assoc] at h
  erw [hs] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The raw derived tensorator is the quotient of the actual cochain
scalar-extension tensorator, with the canonical factorization isomorphisms. -/
private theorem scalarTensor_rawComparison_quotient
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P N : CochainComplex (ModuleCat.{u} R) ℤ) :
    let U := ModuleCat.extendScalars σ
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P N)
    (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh S)
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor S)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app
          (qR.obj P, qR.obj N) =
      DerivedCategory.Qh.map
        (((Functor.Homotopy.tensorPostFactors U).hom.app P).app N ≫
          qS.map μ.inv ≫
          ((Functor.Homotopy.tensorPreFactors U).inv.app P).app N) := by
  dsimp only
  let U := ModuleCat.extendScalars σ
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P N)
  let μh := Functor.Homotopy.Cochain.tensorIsoOf U
    (ModuleCat.DerivedExtension.Tensor.cochainTensorInvertible σ) (qR.obj P) (qR.obj N)
  let epre := ((Functor.Homotopy.tensorPreFactors U).app P).app N
  let epost := ((Functor.Homotopy.tensorPostFactors U).app P).app N
  have hc : μh.hom = epre.hom ≫ qS.map μ.hom ≫ epost.inv :=
    Functor.Homotopy.Cochain.tensorComparison_quotient U P N
  have hi : μh.inv =
      ((Functor.Homotopy.tensorPostFactors U).hom.app P).app N ≫ qS.map μ.inv ≫
        ((Functor.Homotopy.tensorPreFactors U).inv.app P).app N := by
    apply (cancel_mono μh.hom).1
    rw [Iso.inv_hom_id, hc]
    change 𝟙 _ = (epost.hom ≫ qS.map μ.inv ≫ epre.inv) ≫
      (epre.hom ≫ qS.map μ.hom ≫ epost.inv)
    simp [Category.assoc, ← qS.map_comp]
  rw [← hi]
  simp only [Functor.LeftDerived.TensorComparison.rawComparisonIso,
    ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison,
    ModuleCat.DerivedExtension.Tensor.homotopyTensorComparisonOf,
    Functor.TensorComparison.ofCoreMonoidal, Functor.TensorComparison.ofMonoidal,
    Iso.trans_inv, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id]
  change DerivedCategory.Qh.map μh.inv ≫ 𝟙 _ = DerivedCategory.Qh.map μh.inv
  exact Category.comp_id _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Localization identifies the actual degree-zero kernel comparison with the
inverse raw tensorator; all changes of tensor owner are the canonical ones. -/
private theorem termwiseKernelInclusion_rawComparison_Q
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    DerivedCategory.Q.map (freeKernelBaseChangeCochain f g K a ≫
      termwiseKernelInclusion (tensorCodomainRingHom f g)
        (freeReplacementBaseChange σ K a)) =
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} (tensorCodomain f g))).inv.app
        (E.obj (termwiseKernelComplex f P)) ≫
      DerivedCategory.Qh.map (qS.map (E.map (termwiseKernelInclusion f P)) ≫
        ((Functor.Homotopy.tensorPostFactors U).inv.app P).app I) ≫
      (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh (tensorCodomain f g))
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor (tensorCodomain f g))
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app
          (qR.obj P, qR.obj I) ≫
      DerivedCategory.Qh.map
        (((Functor.Homotopy.tensorPreFactors U).hom.app P).app I ≫
          qS.map (HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} (tensorCodomain f g))).hom.app
        (tensorKernelComplex (tensorCodomainRingHom f g) (freeReplacementBaseChange σ K a)) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let epre := ((Functor.Homotopy.tensorPreFactors U).app P).app I
  let epost := ((Functor.Homotopy.tensorPostFactors U).app P).app I
  let eqh := DerivedCategory.quotientCompQhIso (ModuleCat.{u} (tensorCodomain f g))
  rw [scalarTensor_rawComparison_quotient]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc]
  change DerivedCategory.Q.map (freeKernelBaseChangeCochain f g K a ≫
      termwiseKernelInclusion (tensorCodomainRingHom f g) (freeReplacementBaseChange σ K a)) =
    eqh.inv.app (E.obj (termwiseKernelComplex f P)) ≫
      DerivedCategory.Qh.map (qS.map (E.map (termwiseKernelInclusion f P)) ≫
        epost.inv ≫ epost.hom ≫ qS.map μ.inv ≫ epre.inv ≫ epre.hom ≫
          qS.map (HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β)) ≫
      eqh.hom.app (tensorKernelComplex (tensorCodomainRingHom f g) (freeReplacementBaseChange σ K a))
  simp only [epost.inv_hom_id_assoc, epre.inv_hom_id_assoc]
  erw [← qS.map_comp, freeKernelBaseChangeCochain_comp_inclusion]
  change _ = 𝟙 _ ≫ DerivedCategory.Q.map _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pre-tensor factorization carries actual cochain maps to their tensor
in the homotopy category. -/
private theorem scalarTensorPreFactors_map
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P N : CochainComplex (ModuleCat.{u} R) ℤ)
    (P' J : CochainComplex (ModuleCat.{u} S) ℤ)
    (α : ((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj P ⟶ P')
    (β : ((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj N ⟶ J) :
    let U := ModuleCat.extendScalars σ
    let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
    ((Functor.Homotopy.tensorPreFactors U).hom.app P).app N ≫
        qS.map (HomologicalComplex.tensorHom α β) =
      (((U.mapHomotopyCategoryFactors (up ℤ)).hom.app P ≫ qS.map α) ⊗ₘ
        ((U.mapHomotopyCategoryFactors (up ℤ)).hom.app N ≫ qS.map β)) ≫
          (Functor.Monoidal.μIso qS P' J).hom := by
  dsimp only
  let U := ModuleCat.extendScalars σ
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let fp := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app P
  let fn := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app N
  change ((fp ⊗ₘ fn) ≫ Functor.LaxMonoidal.μ qS _ _) ≫ qS.map (α ⊗ₘ β) =
    ((fp ≫ qS.map α) ⊗ₘ (fn ≫ qS.map β)) ≫ Functor.LaxMonoidal.μ qS _ _
  erw [← tensorHom_comp_tensorHom]
  simpa only [Category.assoc] using congrArg (fun φ ↦ (fp ⊗ₘ fn) ≫ φ)
    (Functor.LaxMonoidal.μ_natural qS α β).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For the standard quotient presentation the cochain scalar counit is the
same component as the homotopy scalar counit. -/
private theorem scalarCounit_cochain
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (Functor.LeftDerived.Homotopy.cochainCounit (ModuleCat.extendScalars σ)).app P =
      (ModuleCat.derivedExtensionOfScalarsCounit σ).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj P) := by
  simp only [Functor.LeftDerived.Homotopy.cochainCounit, Functor.Homotopy.cochainIso,
    NatTrans.comp_app, Iso.trans_hom, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app,
    DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso,
    Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_hom, Quotient.lift.isLift_inv,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let ε := (ModuleCat.derivedExtensionOfScalarsCounit σ).app
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj P)
  change F.map (𝟙 (DerivedCategory.Q.obj P)) ≫ 𝟙 (F.obj (DerivedCategory.Q.obj P)) ≫
    ε ≫ 𝟙 (DerivedCategory.Q.obj (E.obj P)) ≫
    DerivedCategory.Qh.map (𝟙 (qS.obj (E.obj P))) ≫ 𝟙 (DerivedCategory.Q.obj (E.obj P)) = ε
  simp only [F.map_id, DerivedCategory.Qh.map_id, Category.id_comp, Category.comp_id]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor counit on localized cochains ends with the actual monoidal
comparison of the quotient functor. -/
private theorem tensorCounit_cochain
    (P N : CochainComplex (ModuleCat.{u} R) ℤ) :
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    DerivedTensor.Bifunctor.counitAppOfQ P N =
      (ModuleCat.DerivedExtension.Tensor.tensorCounit R).app (qR.obj P, qR.obj N) ≫
        DerivedCategory.Qh.map (Functor.Monoidal.μIso qR P N).hom := by
  dsimp only
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R)
  let η := DerivedTensor.Bifunctor.counitApp
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj P)
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj N)
  change T.map (Prod.mkHom (𝟙 _) (𝟙 _)) ≫
      (η ≫ (DerivedCategory.Qh.map (Functor.Monoidal.μIso
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)) P N).hom ≫ 𝟙 _)) =
    (η ≫ 𝟙 _) ≫ _
  rw [show Prod.mkHom (𝟙 _) (𝟙 _) = 𝟙 _ from rfl, T.map_id]
  simp only [Category.id_comp, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The source tensor/scalar counit is the cochain counit after the canonical
post-tensor factorization, with no inverse scalar counit on the kernel. -/
private theorem sourceCounit_cochain
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P N : CochainComplex (ModuleCat.{u} R) ℤ) :
    let U := ModuleCat.extendScalars σ
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (qR.obj P, qR.obj N) ≫
        DerivedCategory.Qh.map (((Functor.Homotopy.tensorPostFactors U).hom.app P).app N) =
      (ModuleCat.derivedExtensionOfScalars σ).map
          (DerivedTensor.Bifunctor.counitAppOfQ P N) ≫
        (Functor.LeftDerived.Homotopy.cochainCounit U).app (P ⊗ N) := by
  dsimp only
  let U := ModuleCat.extendScalars σ
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let ε := ModuleCat.derivedExtensionOfScalarsCounit σ
  let m := (Functor.Monoidal.μIso qR P N).hom
  have hn := ε.naturality m
  rw [tensorCounit_cochain, scalarCounit_cochain]
  simp only [ModuleCat.DerivedExtension.Tensor.sourceCounit,
    Functor.LeftDerived.TensorComparison.sourceCounit_app, Functor.map_comp, Category.assoc]
  change F.map ((ModuleCat.DerivedExtension.Tensor.tensorCounit R).app
      (qR.obj P, qR.obj N)) ≫ ε.app (qR.obj P ⊗ qR.obj N) ≫
      DerivedCategory.Qh.map ((U.mapHomotopyCategory (up ℤ)).map m ≫ 𝟙 _) = _
  simp only [Category.comp_id]
  convert congrArg (fun φ ↦ F.map ((ModuleCat.DerivedExtension.Tensor.tensorCounit R).app
    (qR.obj P, qR.obj N)) ≫ φ) hn.symm using 1 <;> rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse raw tensorator followed by an actual cochain map is the
ordinary scalar/tensor comparison after the source counit. -/
private theorem sourceCounit_tensorComparison_cochain
    {S : Type u} [CommRing S] (σ : R →+* S)
    (P N : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} S) ℤ)
    (β : ((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj N ⟶ J) :
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P N)
    let βh := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app N ≫ qS.map β
    let m := (Functor.Monoidal.μIso qS (E.obj P) J).hom
    (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (qR.obj P, qR.obj N) ≫
      (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh S)
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor S)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app
          (qR.obj P, qR.obj N) ≫
      DerivedCategory.Qh.map (𝟙 (qS.obj (E.obj P)) ⊗ₘ βh) ≫ DerivedCategory.Qh.map m =
    F.map (DerivedTensor.Bifunctor.counitAppOfQ P N) ≫
      (Functor.LeftDerived.Homotopy.cochainCounit U).app (P ⊗ N) ≫
      DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β) := by
  dsimp only
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P N)
  let βh := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app N ≫ qS.map β
  let epre := ((Functor.Homotopy.tensorPreFactors U).app P).app N
  let epost := ((Functor.Homotopy.tensorPostFactors U).app P).app N
  let m := (Functor.Monoidal.μIso qS (E.obj P) J).hom
  have hp := scalarTensorPreFactors_map σ P N (E.obj P) J (𝟙 _) β
  change epre.hom ≫ qS.map (HomologicalComplex.tensorHom (𝟙 _) β) =
    (((𝟙 _ ≫ qS.map (𝟙 _)) ⊗ₘ βh) ≫ m) at hp
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hp
  erw [← Functor.map_comp, ← hp, scalarTensor_rawComparison_quotient]
  change _ ≫ DerivedCategory.Qh.map (epost.hom ≫ qS.map μ.inv ≫ epre.inv) ≫
    DerivedCategory.Qh.map (epre.hom ≫ qS.map (HomologicalComplex.tensorHom (𝟙 _) β)) = _
  rw [← Functor.map_comp]
  simp only [Category.assoc, epre.inv_hom_id_assoc]
  rw [Functor.map_comp, ← Category.assoc
    ((ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (qR.obj P, qR.obj N))]
  have hsrc := sourceCounit_cochain σ P N
  change (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (qR.obj P, qR.obj N) ≫
      DerivedCategory.Qh.map epost.hom = F.map (DerivedTensor.Bifunctor.counitAppOfQ P N) ≫
      (Functor.LeftDerived.Homotopy.cochainCounit U).app (P ⊗ N) at hsrc
  rw [hsrc]
  simp only [Functor.map_comp, Category.assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The homotopy kernel map used in the fixed-right counit square is the
existing public kernel arrow, through the canonical localization comparisons. -/
private theorem kernelBaseChangeDerivedRight_homotopy
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S') :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    (ModuleCat.derivedExtensionOfScalars σ).map
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app I) ≫
        kernelBaseChangeDerivedRight f g =
      (ModuleCat.derivedExtensionOfScalarsCounit σ).app (qR.obj I) ≫
        DerivedCategory.Qh.map ((U.mapHomotopyCategoryFactors (up ℤ)).hom.app I ≫ qS.map β) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} (tensorCodomain f g))).hom.app J := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
  let I := kernelSingleComplex f
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let ε := ModuleCat.derivedExtensionOfScalarsCounit σ
  rw [kernelBaseChangeDerivedRight_cochain, scalarCounit_cochain]
  change (ModuleCat.derivedExtensionOfScalars σ).map (𝟙 _) ≫
      (ε.app (qR.obj I) ≫ DerivedCategory.Q.map β) =
    ε.app (qR.obj I) ≫ DerivedCategory.Qh.map (𝟙 _ ≫ qS.map β) ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed-right counit square with the actual free model, the two kernel
single complexes, and the canonical cochain kernel base-change map. -/
private theorem kernelBaseChange_fixedRight_counit
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
    let P := qR.obj (freeReplacement K a)
    let N := qR.obj (kernelSingleComplex f)
    let J := qS.obj (kernelSingleComplex (tensorCodomainRingHom f g))
    let β := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app (kernelSingleComplex f) ≫
      qS.map ((HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
        (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
          (kernelBaseChangeModule f g))
    let F := ModuleCat.derivedExtensionOfScalars σ
    let H := U.mapHomotopyCategory (up ℤ)
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := ModuleCat.derivedExtensionOfScalarsCounit σ
    F.map (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (DerivedCategory.Qh.obj P) (DerivedCategory.Qh.obj N)).inv ≫
      (ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso σ
        (DerivedCategory.Qh.obj N)).hom.app (DerivedCategory.Qh.obj P) ≫
      (derivedTensorChangeOfRingsMap σ (ε.app N ≫ DerivedCategory.Qh.map β)).app
        (DerivedCategory.Qh.obj P) ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Qh.obj P)) (DerivedCategory.Qh.obj J)).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 (DerivedCategory.Qh.obj J))) ≫
      (ModuleCat.DerivedExtension.Tensor.tensorCounit (tensorCodomain f g)).app (H.obj P, J) =
    (ModuleCat.DerivedExtension.Tensor.sourceCounit σ).app (P, N) ≫
      (Functor.LeftDerived.TensorComparison.rawComparisonIso
        (ModuleCat.DerivedExtension.Tensor.qh (tensorCodomain f g))
        (ModuleCat.DerivedExtension.Tensor.homotopyExtension σ)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor R)
        (ModuleCat.DerivedExtension.Tensor.homotopyTensor (tensorCodomain f g))
        (ModuleCat.DerivedExtension.Tensor.homotopyTensorComparison σ)).inv.app (P, N) ≫
      DerivedCategory.Qh.map (𝟙 (H.obj P) ⊗ₘ β) := by
  dsimp only
  exact fixedRightComparison_map_counit _ _ _ _ _


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual public kernel map satisfies the cochain tensor counit square.
The scalar counit on the kernel is used only in its forward direction. -/
private theorem kernelBaseChange_tensorCounit
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    F.map (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (DerivedCategory.Q.obj P) (kernelSingle f)).inv ≫
      (ModuleCat.DerivedExtension.Tensor.FixedRight.comparisonIso σ (kernelSingle f)).hom.app
        (DerivedCategory.Q.obj P) ≫
      (derivedTensorChangeOfRingsMap σ (kernelBaseChangeDerivedRight f g)).app
        (DerivedCategory.Q.obj P) ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J =
    F.map (DerivedTensor.Bifunctor.counitAppOfQ P I) ≫ ε.app (P ⊗ I) ≫
      DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let J := kernelSingleComplex (tensorCodomainRingHom f g)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} (tensorCodomain f g)) (up ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let βh := (U.mapHomotopyCategoryFactors (up ℤ)).hom.app I ≫ qS.map β
  let epre := ((Functor.Homotopy.tensorPreFactors U).app P).app I
  let epost := ((Functor.Homotopy.tensorPostFactors U).app P).app I
  let m := (Functor.Monoidal.μIso qS (E.obj P) J).hom
  have hk := kernelBaseChangeDerivedRight_homotopy f g
  change F.map (𝟙 _) ≫ kernelBaseChangeDerivedRight f g =
    (ModuleCat.derivedExtensionOfScalarsCounit σ).app (qR.obj I) ≫
      DerivedCategory.Qh.map βh ≫ 𝟙 _ at hk
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hk
  have hc := kernelBaseChange_fixedRight_counit f g K a
  dsimp only at hc
  rw [← hk] at hc
  have hc' := congrArg (fun φ ↦ φ ≫ DerivedCategory.Qh.map m) hc
  have hr := sourceCounit_tensorComparison_cochain σ P I J β
  simp only [Category.assoc] at hc'
  have hh := hc'.trans hr
  rw [tensorCounit_cochain, scalarCounit_cochain]
  exact hh


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The target tensor-counit comparison in the free-model square is invertible.
Only the left free complex is K-flat; the kernel is arbitrary. -/
private theorem kernelBaseChange_tensorCounit_test_isIso
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    IsIso ((DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let PS := freeReplacementBaseChange σ K a
  let J := kernelSingleComplex (tensorCodomainRingHom f g)
  let e := freeReplacementBaseChangeIso σ K a
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
  haveI hPS : IsIso (DerivedTensor.Bifunctor.counitAppOfQ PS J) :=
    (basedTensorComparisonIso (tensorCodomainRingHom f g) (basedFreeBaseChange σ K a)
      (freeReplacementBaseChange_isKFlat σ K a)).isIso_hom
  have hγ : IsIso (HomologicalComplex.tensorHom e.hom (𝟙 J)) := by
    change IsIso (e.hom ⊗ₘ 𝟙 J)
    infer_instance
  letI := hγ
  have hn := tensorCounit_natural e.hom (𝟙 J)
  simp only [DerivedCategory.Q.map_id] at hn
  haveI ht : IsIso (T.map (Prod.mkHom (DerivedCategory.Q.map e.hom)
      (𝟙 (DerivedCategory.Q.obj J)))) :=
    (T.mapIso ((DerivedCategory.Q.mapIso e).prod (Iso.refl (DerivedCategory.Q.obj J)))).isIso_hom
  have hc : IsIso (DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom e.hom (𝟙 J))) := by
    rw [← hn]
    infer_instance
  haveI hEP : IsIso (DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J) :=
    (isIso_comp_right_iff (DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J)
      (DerivedCategory.Q.map (HomologicalComplex.tensorHom e.hom (𝟙 J)))).mp hc
  let ec := CategoryTheory.IsIso.toIso (freeReplacement_scalarCounit_isIso σ K a)
  let ecT := T.mapIso (ec.prod (Iso.refl (DerivedCategory.Q.obj J)))
  let ebf := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj P))
    (kernelSingle (tensorCodomainRingHom f g))
  change IsIso (ebf.hom ≫ ecT.hom ≫ DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J)
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- After shift by two the cochain tensor-counit comparison is exactly the
existing public right vertical arrow. -/
private theorem kernelBaseChangeDerived_tensorCounit_shift
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      (DerivedCategory.Q.obj P) (kernelSingle f)
    let test := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J
    F.map ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map eR.inv) ≫
        kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map test =
      (F.commShiftIso (2 : ℤ)).hom.app (DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj P)
          (kernelSingle f)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
          (F.map (DerivedTensor.Bifunctor.counitAppOfQ P I) ≫ ε.app (P ⊗ I) ≫
            DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β)) := by
  dsimp only
  let F := ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)
  let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (DerivedCategory.Q.obj (freeReplacement K a)) (kernelSingle f)
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  have hs := (F.commShiftIso (2 : ℤ)).hom.naturality eR.inv
  simp only [Functor.comp_map] at hs
  rw [kernelBaseChangeDerived]
  simp only [Category.assoc]
  rw [← Category.assoc (F.map
      ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map eR.inv)), hs]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun φ ↦ (F.commShiftIso (2 : ℤ)).hom.app (DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj (freeReplacement K a)) (kernelSingle f)) ≫ S.map φ)
      (kernelBaseChange_tensorCounit f g K a)


/-- Postcompose a transported square before and after applying a functor. -/
private theorem shiftedTransport_postcomp {C : Type*} [Category C] (S : C ⥤ C)
    {A B X Y Z W : C} (s : A ⟶ B) (r : B ⟶ S.obj X) (t : X ⟶ Y)
    (c : A ⟶ S.obj Z) (v : Z ⟶ Y) (d : Y ⟶ W) (w : Z ⟶ W)
    (h : s ≫ r ≫ S.map t = c ≫ S.map v) (hw : v ≫ d = w) :
    s ≫ r ≫ S.map (t ≫ d) = c ≫ S.map w := by
  calc
    _ = (s ≫ r ≫ S.map t) ≫ S.map d := by
      simp only [S.map_comp, Category.assoc]
    _ = (c ≫ S.map v) ≫ S.map d := congrArg (fun φ ↦ φ ≫ S.map d) h
    _ = _ := by rw [Category.assoc, ← S.map_comp, hw]

set_option maxHeartbeats 400000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The right side of the ordinary curvature square, transported through Q,
the scalar and tensor counits, the fixed-right comparison and shift by two,
is precisely the existing public kernel base-change arrow. -/
private theorem curvatureRight_baseChange_transport
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      (DerivedCategory.Q.obj P) (kernelSingle f)
    let eP := freeReplacementBaseChangeIso σ K a
    let test := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom eP.hom (𝟙 J))
    F.map ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map eR.inv) ≫
        kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map test =
      (F.commShiftIso (2 : ℤ)).hom.app (DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj P)
          (kernelSingle f)) ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)).map
          (F.map (DerivedTensor.Bifunctor.counitAppOfQ P I) ≫ ε.app (P ⊗ I) ≫
            DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom eP.hom β)) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let J := kernelSingleComplex (tensorCodomainRingHom f g)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let eP := freeReplacementBaseChangeIso σ K a
  let γ := HomologicalComplex.tensorHom eP.hom (𝟙 J)
  let B := F.map (DerivedTensor.Bifunctor.counitAppOfQ P I) ≫
    (Functor.LeftDerived.Homotopy.cochainCounit U).app (P ⊗ I)
  have hcomp : HomologicalComplex.tensorHom (𝟙 (E.obj P)) β ≫ γ =
      HomologicalComplex.tensorHom eP.hom β := by
    change (𝟙 _ ⊗ₘ β) ≫ (eP.hom ⊗ₘ 𝟙 _) = eP.hom ⊗ₘ β
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have he : (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β) ≫ γ =
      μ.inv ≫ HomologicalComplex.tensorHom eP.hom β :=
    (Category.assoc _ _ _).trans (congrArg (fun φ ↦ μ.inv ≫ φ) hcomp)
  have hm := congrArg (fun φ ↦ B ≫ DerivedCategory.Q.map φ) he
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
  let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (DerivedCategory.Q.obj P) (kernelSingle f)
  let τ := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
    T.map (Prod.mkHom ((Functor.LeftDerived.Homotopy.cochainCounit U).app P) (𝟙 _)) ≫
    DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J
  have h0 : F.map ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).map eR.inv) ≫
      kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫ S.map τ =
    (F.commShiftIso (2 : ℤ)).hom.app
      (DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj P) (kernelSingle f)) ≫
      S.map (B ≫ DerivedCategory.Q.map
        (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β)) := by
    simpa only [B, Category.assoc] using kernelBaseChangeDerived_tensorCounit_shift f g K a
  have hm' : (B ≫ DerivedCategory.Q.map
        (μ.inv ≫ HomologicalComplex.tensorHom (𝟙 (E.obj P)) β)) ≫ DerivedCategory.Q.map γ =
      B ≫ DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom eP.hom β) := by
    simpa only [DerivedCategory.Q.map_comp, Category.assoc] using hm
  have ht := shiftedTransport_postcomp S _ _ τ _ _ (DerivedCategory.Q.map γ) _ h0 hm'
  simpa only [τ, B, Category.assoc] using ht


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The target comparison in the actual curvature transport is a specified
isomorphism, so its counit equation determines the right vertical arrow. -/
private theorem curvatureRight_transport_test_isIso
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let eP := freeReplacementBaseChangeIso σ K a
    IsIso ((DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom eP.hom (𝟙 J))) := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let J := kernelSingleComplex (tensorCodomainRingHom f g)
  let F := ModuleCat.derivedExtensionOfScalars σ
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
  let ε := Functor.LeftDerived.Homotopy.cochainCounit U
  let eP := freeReplacementBaseChangeIso σ K a
  let τ := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
    T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
    DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J
  haveI : IsIso τ := kernelBaseChange_tensorCounit_test_isIso f g K a
  haveI : IsIso (HomologicalComplex.tensorHom eP.hom (𝟙 J)) := by
    change IsIso (eP.hom ⊗ₘ 𝟙 J)
    infer_instance
  simpa only [τ, Category.assoc] using
    (inferInstance : IsIso (τ ≫ DerivedCategory.Q.map
      (HomologicalComplex.tensorHom eP.hom (𝟙 J))))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The public right vertical arrow equals the transport of the ordinary
cochain arrow in the curvature square. All inverse maps are of the specified
canonical comparisons, whose invertibility was proved above. -/
private theorem kernelBaseChangeDerived_eq_curvatureTransport
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let F := ModuleCat.derivedExtensionOfScalars σ
    let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
      (DerivedCategory.Q.obj P) (kernelSingle f)
    let eP := freeReplacementBaseChangeIso σ K a
    let src := F.mapIso ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).mapIso eR.symm)
    let dst := S.mapIso (CategoryTheory.IsIso.toIso (curvatureRight_transport_test_isIso f g K a))
    kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) =
      src.inv ≫ (F.commShiftIso (2 : ℤ)).hom.app
          (DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj P) (kernelSingle f)) ≫
        S.map (F.map (DerivedTensor.Bifunctor.counitAppOfQ P I) ≫ ε.app (P ⊗ I) ≫
          DerivedCategory.Q.map (μ.inv ≫ HomologicalComplex.tensorHom eP.hom β)) ≫ dst.inv := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let F := ModuleCat.derivedExtensionOfScalars σ
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (DerivedCategory.Q.obj (freeReplacement K a)) (kernelSingle f)
  let src := F.mapIso ((shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)).mapIso eR.symm)
  let dst := S.mapIso (CategoryTheory.IsIso.toIso (curvatureRight_transport_test_isIso f g K a))
  have h := curvatureRight_baseChange_transport f g K a
  change kernelBaseChangeDerived f g (DerivedCategory.Q.obj (freeReplacement K a)) =
    src.inv ≫ _ ≫ _ ≫ dst.inv
  apply (cancel_epi src.hom).1
  apply (cancel_mono dst.hom).1
  simp only [Category.assoc, src.hom_inv_id_assoc, dst.inv_hom_id, Category.comp_id]
  exact h


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The localized curvature square also commutes with the forward scalar counit
and its specified shift comparison. -/
private theorem curvatureClass_scalarCounit_baseChange
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let I := kernelSingleComplex f
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let PS := freeReplacementBaseChange σ K a
    let F := ModuleCat.derivedExtensionOfScalars σ
    let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let μ := CategoryTheory.IsIso.toIso
      (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
    let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
        (kernelModule f) ≫
      (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
        (kernelBaseChangeModule f g)
    F.map (DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
        (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (P ⊗ I)) ≫
      (F.commShiftIso (2 : ℤ)).hom.app (DerivedCategory.Q.obj (P ⊗ I)) ≫
      S.map (ε.app (P ⊗ I) ≫ DerivedCategory.Q.map
        (μ.inv ≫ HomologicalComplex.tensorHom (freeReplacementBaseChangeIso σ K a).hom β)) =
    (freeReplacementDerivedBaseChangeIso σ K a).hom ≫
      DerivedCategory.Q.map (baseChangeCurvatureCochain f g true K a) ≫
      (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (PS ⊗ J) := by
  dsimp only
  let U := ModuleCat.extendScalars (tensorCodomainIncludeRight f g)
  let F := ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let ε := Functor.LeftDerived.Homotopy.cochainCounit U
  have hn := ε.naturality (canonicalClass_ofFree f K a)
  simp only [Functor.comp_map] at hn
  have h := curvatureCochain_baseChange_totalTensor_Q f g K a
  dsimp only at h
  rw [baseChangeCurvatureCochain_eq] at h
  simp only [F.map_comp, Functor.map_comp, Category.assoc]
  rw [Functor.LeftDerived.Homotopy.cochainCounit_shift_assoc]
  rw [← Category.assoc (F.map (DerivedCategory.Q.map (canonicalClass_ofFree f K a))), hn]
  simpa only [freeReplacementDerivedBaseChangeIso, Iso.trans_hom,
    CategoryTheory.IsIso.toIso, asIso, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc] using congrArg (fun φ ↦ ε.app P ≫ φ) h


set_option backward.isDefEq.respectTransparency false in
/-- The chosen inverse tensor comparison cancels its specified counit. -/
private theorem termwiseToDerivedTensor_counit (f : R' →+* R) [f.IsSquareZeroExtension]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    termwiseToDerivedTensor f K a ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (DerivedCategory.Q.obj (freeReplacement K a)) (kernelSingle f)).hom ≫
      DerivedTensor.Bifunctor.counitAppOfQ (freeReplacement K a) (kernelSingleComplex f) = 𝟙 _ := by
  dsimp only [termwiseToDerivedTensor]
  simp only [Category.assoc]
  change (termwiseTensorComparisonIso f K a).inv ≫
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f) _).inv ≫
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle f) _).hom ≫
    (termwiseTensorComparisonIso f K a).hom = _
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The target tensor counit is the transport of the based tensor comparison
along the specified forward scalar counit. -/
private theorem basedToDerivedTensor_scalarCounit
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let U := ModuleCat.extendScalars σ
    let E := U.mapHomologicalComplex (up ℤ)
    let P := freeReplacement K a
    let J := kernelSingleComplex (tensorCodomainRingHom f g)
    let F := ModuleCat.derivedExtensionOfScalars σ
    let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
    let ε := Functor.LeftDerived.Homotopy.cochainCounit U
    let e := freeReplacementDerivedBaseChangeIso σ K a
    let τ := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle (tensorCodomainRingHom f g))).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom
        (freeReplacementBaseChangeIso σ K a).hom (𝟙 J))
    basedToDerivedTensor (tensorCodomainRingHom f g)
        (basedFreeBaseChange σ K a) (freeReplacementBaseChange_isKFlat σ K a) ≫
      (DerivedTensor.Right.functor (kernelSingle (tensorCodomainRingHom f g))).map e.inv ≫ τ = 𝟙 _ := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let fS := tensorCodomainRingHom f g
  let P := freeReplacement K a
  let PS := basedFreeBaseChange σ K a
  let J := kernelSingleComplex fS
  let e := freeReplacementDerivedBaseChangeIso σ K a
  let eP := freeReplacementBaseChangeIso σ K a
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
  let ε := Functor.LeftDerived.Homotopy.cochainCounit (ModuleCat.extendScalars σ)
  let c := basedTensorComparisonIso fS PS (freeReplacementBaseChange_isKFlat σ K a)
  have hn := (DerivedTensor.Bifunctor.Right.iso (kernelSingle fS)).hom.naturality e.inv
  change (DerivedTensor.Right.functor (kernelSingle fS)).map e.inv ≫
      (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        ((ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj P))
        (kernelSingle fS)).hom =
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle fS)
      (DerivedCategory.Q.obj PS.complex)).hom ≫ T.map (Prod.mkHom e.inv (𝟙 _)) at hn
  have hc := tensorCounit_natural eP.hom (𝟙 J)
  simp only [DerivedCategory.Q.map_id] at hc
  dsimp only [basedToDerivedTensor]
  simp only [Category.assoc]
  rw [← Category.assoc ((DerivedTensor.Right.functor (kernelSingle fS)).map e.inv), hn]
  simp only [Category.assoc]
  change c.inv ≫ (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle fS)
      (DerivedCategory.Q.obj PS.complex)).inv ≫
    (DerivedTensor.Bifunctor.Right.isoApp (kernelSingle fS)
      (DerivedCategory.Q.obj PS.complex)).hom ≫ T.map (Prod.mkHom e.inv (𝟙 _)) ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ _ J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom eP.hom (𝟙 J)) = _
  simp only [Iso.inv_hom_id_assoc]
  rw [← hc]
  change c.inv ≫ T.map (Prod.mkHom e.inv (𝟙 _)) ≫
    T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
    T.map (Prod.mkHom (DerivedCategory.Q.map eP.hom) (𝟙 _)) ≫ c.hom = _
  simp only [← T.map_comp_assoc, prod_comp, Category.comp_id]
  change c.inv ≫ T.map (Prod.mkHom
    (e.inv ≫ (ε.app P ≫ DerivedCategory.Q.map eP.hom)) (𝟙 _)) ≫ c.hom = _
  change c.inv ≫ T.map (Prod.mkHom (e.inv ≫ e.hom) (𝟙 _)) ≫ c.hom = _
  simp only [Iso.inv_hom_id, ← prod_id, T.map_id]
  exact (congrArg (fun v ↦ c.inv ≫ v) (Category.id_comp c.hom)).trans c.inv_hom_id


set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary base change on the displayed free replacement, with both tensor
counits cancelled against their specified inverses. -/
private theorem canonicalClass_freeReplacement_baseChange
    (f : R' →+* R) [f.IsSquareZeroExtension]
    {S' : Type u} [CommRing S'] (g : R' →+* S')
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) :
    let σ := tensorCodomainIncludeRight f g
    let F := ModuleCat.derivedExtensionOfScalars σ
    let e := freeReplacementDerivedBaseChangeIso σ K a
    F.map (basedClass f (basedFreeReplacement K a) (freeReplacement_isKFlat K a)) ≫
        kernelBaseChangeDerived f g (DerivedCategory.Q.obj (freeReplacement K a)) =
      e.hom ≫ basedClass (tensorCodomainRingHom f g)
        (basedFreeBaseChange σ K a) (freeReplacementBaseChange_isKFlat σ K a) ≫
        tensorKernelShiftMap (tensorCodomainRingHom f g) e.inv := by
  dsimp only
  let σ := tensorCodomainIncludeRight f g
  let fS := tensorCodomainRingHom f g
  let F := ModuleCat.derivedExtensionOfScalars σ
  let U := ModuleCat.extendScalars σ
  let E := U.mapHomologicalComplex (up ℤ)
  let P := freeReplacement K a
  let I := kernelSingleComplex f
  let J := kernelSingleComplex fS
  let PS := freeReplacementBaseChange σ K a
  let SR := shiftFunctor (DerivedCategory (ModuleCat.{u} R)) (2 : ℤ)
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} (tensorCodomain f g))) (2 : ℤ)
  let ε := Functor.LeftDerived.Homotopy.cochainCounit U
  let e := freeReplacementDerivedBaseChangeIso σ K a
  let eP := freeReplacementBaseChangeIso σ K a
  let eR := DerivedCategory.DerivedTensorProduct.objIsoBifunctor
    (DerivedCategory.Q.obj P) (kernelSingle f)
  let c := termwiseTensorComparisonIso f K a
  let T := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} (tensorCodomain f g))
  let τ := (DerivedCategory.DerivedTensorProduct.objIsoBifunctor
        (F.obj (DerivedCategory.Q.obj P)) (kernelSingle fS)).hom ≫
      T.map (Prod.mkHom (ε.app P) (𝟙 _)) ≫
      DerivedTensor.Bifunctor.counitAppOfQ (E.obj P) J ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom eP.hom (𝟙 J))
  let μ := CategoryTheory.IsIso.toIso
    (Functor.Cochain.tensorComparison_isIso_of_preservesColimits U P I)
  let β := (HomologicalComplex.singleMapHomologicalComplex U (up ℤ) (0 : ℤ)).hom.app
      (kernelModule f) ≫
    (HomologicalComplex.single (ModuleCat.{u} (tensorCodomain f g)) (up ℤ) (0 : ℤ)).map
      (kernelBaseChangeModule f g)
  let b := ε.app (P ⊗ I) ≫ DerivedCategory.Q.map
    (μ.inv ≫ HomologicalComplex.tensorHom eP.hom β)
  let w := DerivedCategory.Q.map (canonicalClass_ofFree f K a) ≫
    (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (P ⊗ I)
  let wS := DerivedCategory.Q.map (baseChangeCurvatureCochain f g true K a) ≫
    (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (PS ⊗ J)
  have ht := curvatureRight_baseChange_transport f g K a
  change F.map (SR.map eR.inv) ≫ kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫
    S.map τ = (F.commShiftIso (2 : ℤ)).hom.app _ ≫ S.map (F.map c.hom ≫ b) at ht
  have hs := (F.commShiftIso (2 : ℤ)).hom.naturality c.inv
  simp only [Functor.comp_map] at hs
  have hl : F.map (SR.map (termwiseToDerivedTensor f K a)) ≫
      kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫ S.map τ =
      (F.commShiftIso (2 : ℤ)).hom.app (DerivedCategory.Q.obj (P ⊗ I)) ≫ S.map b := by
    calc
      _ = F.map (SR.map c.inv) ≫ (F.map (SR.map eR.inv) ≫
          kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫ S.map τ) := by
        simp only [termwiseToDerivedTensor, Functor.map_comp, Category.assoc]
        rfl
      _ = F.map (SR.map c.inv) ≫ (F.commShiftIso (2 : ℤ)).hom.app _ ≫
          S.map (F.map c.hom ≫ b) := by rw [ht]
      _ = _ := by
        rw [← Category.assoc, hs]
        rw [S.map_comp]
        change (_ ≫ S.map (F.map c.inv)) ≫ S.map (F.map c.hom) ≫ S.map b = _
        simp only [Category.assoc]
        rw [← S.map_comp_assoc, ← F.map_comp, c.inv_hom_id, F.map_id,
          S.map_id, Category.id_comp]
  have hω := curvatureClass_scalarCounit_baseChange f g K a
  change F.map w ≫ (F.commShiftIso (2 : ℤ)).hom.app _ ≫ S.map b = e.hom ≫ wS at hω
  have hb := basedToDerivedTensor_scalarCounit f g K a
  change basedToDerivedTensor fS (basedFreeBaseChange σ K a)
      (freeReplacementBaseChange_isKFlat σ K a) ≫
    (DerivedTensor.Right.functor (kernelSingle fS)).map e.inv ≫ τ = 𝟙 _ at hb
  let d := S.mapIso (CategoryTheory.IsIso.toIso (curvatureRight_transport_test_isIso f g K a))
  have hw : basedClass f (basedFreeReplacement K a) (freeReplacement_isKFlat K a) =
      w ≫ SR.map (termwiseToDerivedTensor f K a) := by
    dsimp only [basedClass, w]
    rw [basedCurvatureCochain_freeReplacement]
    simp only [Category.assoc]
    rfl
  have hwS : basedClass fS (basedFreeBaseChange σ K a)
      (freeReplacementBaseChange_isKFlat σ K a) = wS ≫ S.map
        (basedToDerivedTensor fS (basedFreeBaseChange σ K a)
          (freeReplacementBaseChange_isKFlat σ K a)) := by
    dsimp only [basedClass, wS]
    simp only [Category.assoc]
    rfl
  apply (cancel_mono d.hom).1
  rw [hw, hwS]
  simp only [Category.assoc]
  change F.map (w ≫ SR.map (termwiseToDerivedTensor f K a)) ≫
      kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫ S.map τ =
    e.hom ≫ wS ≫ S.map _ ≫ S.map
      ((DerivedTensor.Right.functor (kernelSingle fS)).map e.inv) ≫ S.map τ
  simp only [F.map_comp, Category.assoc]
  rw [hl, hω]
  simp only [← S.map_comp]
  rw [hb]
  exact (congrArg (fun v ↦ e.hom ≫ v) (Category.comp_id wS)).symm.trans
    (congrArg (fun v ↦ e.hom ≫ wS ≫ v) (S.map_id _).symm)


variable {S' : Type u} [CommRing S']

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The obstruction commutes with arbitrary ring base change through the induced kernel map. -/
theorem canonicalClass_baseChange (f : R' →+* R) [f.IsSquareZeroExtension]
    (g : R' →+* S') (K : DerivedCategory (ModuleCat.{u} R))
    (hK : K.IsBoundedAbove) :
    (ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).map
          (canonicalClass f K hK) ≫
        kernelBaseChangeDerived f g K =
      canonicalClass (tensorCodomainRingHom f g)
        ((ModuleCat.derivedExtensionOfScalars (tensorCodomainIncludeRight f g)).obj K)
        (CategoryTheory.ModuleCat.derivedExtensionOfScalars_isBoundedAbove
          (tensorCodomainIncludeRight f g) K hK) := by
  let σ := tensorCodomainIncludeRight f g
  let fS := tensorCodomainRingHom f g
  let F := ModuleCat.derivedExtensionOfScalars σ
  let A := boundedRepresentative K hK
  let a := isBoundedAboveBound K hK
  let P := freeReplacement A a
  let e := freeModelIso K hK
  have hP : (DerivedCategory.Q.obj P).IsBoundedAbove := by
    letI := freeReplacement_isStrictlyLE A a
    exact ⟨a, inferInstance⟩
  have hFP := CategoryTheory.ModuleCat.derivedExtensionOfScalars_isBoundedAbove σ
    (DerivedCategory.Q.obj P) hP
  have hFK := CategoryTheory.ModuleCat.derivedExtensionOfScalars_isBoundedAbove σ K hK
  have hp := canonicalClass_eq_basedClass f (basedFreeReplacement A a)
    (freeReplacement_isKFlat A a) hP
  have hm := canonicalClass_derivedBaseChange_eq_model f g A a hFP
  have hf := canonicalClass_freeReplacement_baseChange f g A a
  dsimp only at hf
  rw [← hp, ← hm] at hf
  change F.map (canonicalClass f (DerivedCategory.Q.obj P) hP) ≫
    kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) =
    canonicalClass fS (F.obj (DerivedCategory.Q.obj P)) hFP at hf
  have hn := canonicalClass_natural f hP hK e.hom
  have hns := canonicalClass_natural fS hFP hFK (F.map e.hom)
  have hk := kernelBaseChangeDerived_natural f g e.hom
  apply (cancel_epi (F.map e.hom)).1
  change F.map e.hom ≫ (F.map (canonicalClass f K hK) ≫ kernelBaseChangeDerived f g K) =
    F.map e.hom ≫ canonicalClass fS (F.obj K) hFK
  calc
    _ = F.map (canonicalClass f (DerivedCategory.Q.obj P) hP) ≫
        F.map (tensorKernelShiftMap f e.hom) ≫ kernelBaseChangeDerived f g K := by
      simpa only [F.map_comp, Category.assoc] using
        congrArg (fun φ ↦ F.map φ ≫ kernelBaseChangeDerived f g K) hn.symm
    _ = F.map (canonicalClass f (DerivedCategory.Q.obj P) hP) ≫
        kernelBaseChangeDerived f g (DerivedCategory.Q.obj P) ≫
        tensorKernelShiftMap fS (F.map e.hom) := by rw [hk]
    _ = canonicalClass fS (F.obj (DerivedCategory.Q.obj P)) hFP ≫
        tensorKernelShiftMap fS (F.map e.hom) := by rw [← Category.assoc, hf]
    _ = _ := hns

end ModuleCat.SquareZeroExtension

