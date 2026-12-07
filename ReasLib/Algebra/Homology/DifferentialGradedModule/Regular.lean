module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left
public import ReasLib.Algebra.Homology.CochainDGAlgebra.HomologyZero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular Differential Graded Module

A cochain differential graded algebra is canonically a right module over itself.  Its integer
shifts are the free rank-one differential graded modules.  This leaf exposes their universal
mapping properties in the closed and homotopy categories.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The unit of a cochain differential graded algebra is a cycle in degree zero. -/
theorem d_one_eq_zero (A : CochainDGAlgebra.{u, v} R) : A.d 0 A.one = 0 := by
  change ModuleCat.Hom.hom (A.d 0) A.one = 0
  exact A.d_one_zero

/-- A cochain differential graded algebra regarded as its canonical regular right module. -/
@[stacks 09K1 "regular differential graded module"]
noncomputable def regularModule (A : CochainDGAlgebra.{u, v} R) : DifferentialGradedModule.{u, v} A where
  X := A.X
  d := fun n ↦ ModuleCat.Hom.hom (A.d n)
  smul := A.mul
  d_sq := by
    intro n x
    have h := congrArg ModuleCat.Hom.hom
      (A.toCochainComplex.d_comp_d n (n + 1) (n + 1 + 1))
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply,
      CochainDGAlgebra.d_eq_toCochainComplex_d] using DFunLike.congr_fun h x
  smul_one := by
    intro r p x
    have h := congrArg (fun y ↦ r • y) (A.mul_one_apply p x)
    have h' := congrArg (fun y ↦
        cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_zero p).symm) y) h
    have cast_smul {i j : ℤ} (e : i = j) (a : A.X i) :
        cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) e) (r • a) =
          r • cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) e) a := by
      cases e
      rfl
    have ht := cast_smul (e := (add_zero p).symm)
      (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_zero p))
        (A.mul p 0 x A.one))
    rw [ht] at h'
    have hcomp : cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_zero p).symm)
        (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_zero p))
          (A.mul p 0 x A.one)) = A.mul p 0 x A.one := by
      rw [cast_cast]
      rfl
    rw [hcomp] at h'
    simpa [map_smul] using h'
  smul_mul := by
    intro p i j x a b
    simpa only using (A.mul_assoc_apply p i j x a b).symm
  comm_d := by
    intro p i x a
    simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul R] using A.leibniz p i x a

/-- The degree-`n` component of the regular module is the degree-`n` component of the algebra. -/
@[simp]
theorem regularModule_X (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    A.regularModule.X n = A.X n := rfl

/-- The differential of the regular module is the algebra differential. -/
@[simp]
theorem regularModule_d (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    A.regularModule.d n = ModuleCat.Hom.hom (A.d n) := rfl

/-- The right action of the regular module is multiplication in the algebra. -/
@[simp]
theorem regularModule_smul (A : CochainDGAlgebra.{u, v} R) (p i : ℤ) :
    A.regularModule.smul p i = A.mul p i := rfl

/-- Forgetting the regular module to a cochain complex recovers the underlying algebra complex. -/
@[simp]
theorem regularModule_toCochainComplex (A : CochainDGAlgebra.{u, v} R) :
    A.regularModule.toCochainComplex = A.toCochainComplex := by
  let hX : A.regularModule.toCochainComplex.X = A.toCochainComplex.X := by
    funext n
    rfl
  apply HomologicalComplex.ext hX
  intro i j hij
  change i + 1 = j at hij
  subst j
  dsimp [DifferentialGradedModule.toCochainComplex, hX]
  simp [CochainComplex.of.d]

/-- A cochain differential graded algebra regarded as its canonical regular left module. -/
@[stacks 0FQD "regular left differential graded module"]
def leftRegularModule (A : CochainDGAlgebra.{u, v} R) :
    LeftDifferentialGradedModule.{u, v} A where
  X := A.X
  d n := ModuleCat.Hom.hom (A.d n)
  smul := A.mul
  d_sq := by
    intro n x
    have h := congrArg ModuleCat.Hom.hom
      (A.toCochainComplex.d_comp_d n (n + 1) (n + 1 + 1))
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply,
      CochainDGAlgebra.d_eq_toCochainComplex_d] using DFunLike.congr_fun h x
  smul_one := by
    intro r p x
    have h := congrArg (fun y ↦ r • y) (A.one_mul_apply p x)
    have h' := congrArg (fun y ↦
        cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (zero_add p).symm) y) h
    have cast_smul {i j : ℤ} (e : i = j) (a : A.X i) :
        cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) e) (r • a) =
          r • cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) e) a := by
      cases e
      rfl
    have ht := cast_smul (e := (zero_add p).symm)
      (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (zero_add p))
        (A.mul 0 p A.one x))
    rw [ht] at h'
    have hcomp : cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (zero_add p).symm)
        (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (zero_add p))
          (A.mul 0 p A.one x)) = A.mul 0 p A.one x := by
      rw [cast_cast]
      rfl
    rw [hcomp] at h'
    simpa [map_smul] using h'
  smul_mul := by
    intro i j p a b x
    have h := A.mul_assoc_apply i j p a b x
    have h' := congrArg (fun y ↦
      cast (LeftDifferentialGradedModule.mulActionTarget
        (M := fun n : ℤ ↦ A.X n) p i j) y) h
    simpa using h'
  comm_d := by
    intro i p a x
    simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul R] using A.leibniz i p a x

/-- The degree-`n` component of the regular left module is the degree-`n` component of the DGA. -/
@[simp]
theorem leftRegularModule_X (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    A.leftRegularModule.X n = A.X n := rfl

/-- The differential of the regular left module is the DGA differential. -/
@[simp]
theorem leftRegularModule_d (A : CochainDGAlgebra.{u, v} R) (n : ℤ) :
    A.leftRegularModule.d n = ModuleCat.Hom.hom (A.d n) := rfl

/-- The action on the regular left module is multiplication in the DGA. -/
@[simp]
theorem leftRegularModule_smul (A : CochainDGAlgebra.{u, v} R) (i p : ℤ) :
    A.leftRegularModule.smul i p = A.mul i p := rfl

namespace RegularModule

set_option backward.isDefEq.respectTransparency false

private theorem castLinearMap_apply {P N N' : ModuleCat.{v} R}
    (h : N = N') (f : P →ₗ[R] N) (x : P) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

private theorem castLinearMap₂_apply {P Q N N' : ModuleCat.{v} R}
    (h : N = N') (f : P →ₗ[R] Q →ₗ[R] N) (x : P) (y : Q) :
    ModuleCat.castLinearMap
        (congrArg (fun X : ModuleCat.{v} R ↦ ModuleCat.of R (Q →ₗ[R] X)) h) f x y =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x y) := by
  cases h
  rfl


private theorem cast_zero {N N' : ModuleCat.{v} R} (h : N = N') :
    cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (0 : N) = (0 : N') := by
  cases h
  rfl

private theorem eqToHom_apply {N N' : ModuleCat.{v} R} (h : N = N') (x : N) :
    ModuleCat.Hom.hom (eqToHom h) x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) x := by
  cases h
  rfl

private theorem cast_d (A : CochainDGAlgebra.{u, v} R) {i j : ℤ} (h : i = j)
    (x : A.X i) :
    A.d j (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) x) =
      cast (congrArg (fun n : ℤ ↦ (A.X (n + 1) : Type v)) h) (A.d i x) := by
  cases h
  rfl

private theorem cast_mul_left (A : CochainDGAlgebra.{u, v} R) {i i' : ℤ}
    (h : i = i') (j : ℤ) (a : A.X i) (b : A.X j) :
    A.mul i' j (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) a) b =
      cast (congrArg (fun n : ℤ ↦ (A.X (n + j) : Type v)) h) (A.mul i j a b) := by
  cases h
  rfl

private theorem module_cast_d {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) {i j : ℤ} (h : i = j) (x : M.X i) :
    M.d j (cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) x) =
      cast (congrArg (fun n : ℤ ↦ (M.X (n + 1) : Type v)) h) (M.d i x) := by
  cases h
  rfl

private theorem map_cast {F G : ℤ → Type v} (f : ∀ n, F n → G n)
    {i j : ℤ} (h : i = j) (x : F i) :
    f j (cast (congrArg F h) x) = cast (congrArg G h) (f i x) := by
  cases h
  rfl

private theorem closedComp_apply {A : CochainDGAlgebra.{u, v} R}
    {L M N : DifferentialGradedModule.{u, v} A} (g : M ⟶ N) (f : CompHom L M)
    (n : ℤ) (x : L.X n) :
    cast (congrArg (fun i : ℤ ↦ (N.X i : Type v)) (add_zero n))
        ((f ≫ (DifferentialGradedModule.toComp A).map g).val.1 n x) =
      g.hom n (cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) (add_zero n)) (f.val.1 n x)) := by
  change cast _ (ModuleCat.castLinearMap
      (congrArg N.X (DifferentialGradedModule.gradedHom_comp_index n 0 0))
      ((ModuleCat.castLinearMap (congrArg N.X (add_zero (n + 0)).symm)
        (g.hom (n + 0))).comp (f.val.1 n)) x) = _
  erw [castLinearMap_apply, LinearMap.comp_apply, castLinearMap_apply]
  rw [map_cast (fun n x ↦ g.hom n x) (add_zero n)]
  simp only [cast_cast]

private theorem smul_cast_right {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (p : ℤ) {i j : ℤ} (h : i = j)
    (x : M.X p) (a : A.X i) :
    M.smul p j x (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) a) =
      cast (congrArg (fun n : ℤ ↦ (M.X (p + n) : Type v)) h) (M.smul p i x a) := by
  cases h
  rfl

private theorem smul_cast_left {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) {p q : ℤ} (h : p = q) (i : ℤ)
    (x : M.X p) (a : A.X i) :
    M.smul q i (cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) x) a =
      cast (congrArg (fun n : ℤ ↦ (M.X (n + i) : Type v)) h) (M.smul p i x a) := by
  cases h
  rfl

private theorem closedMap_comm_d {A : CochainDGAlgebra.{u, v} R} {L M : DifferentialGradedModule.{u, v} A}
    (f : CompHom L M) (n : ℤ) (x : L.X n) :
    M.d n (cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) (add_zero n)) (f.val.1 n x)) =
      cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) (add_zero (n + 1)))
        (f.val.1 (n + 1) (L.d n x)) := by
  have h0 : DifferentialGradedModule.gradedHomDifferential 0 f.val = 0 := f.property
  have h := congrArg (fun g : DifferentialGradedModule.GradedHom A L M (0 + 1) ↦
    g.1 n x) h0
  simp only [DifferentialGradedModule.gradedHomDifferential,
    castLinearMap_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at h
  erw [module_cast_d M (add_zero n)]
  exact sub_eq_zero.mp h


/-- The shift of the regular module, viewed in the category of closed degree-zero maps. -/
abbrev shiftComp (A : CochainDGAlgebra.{u, v} R) (k : ℤ) :
    Comp R (DifferentialGradedModule.{u, v} A) :=
  ⟨A.regularModule[k]⟩

/-- The shift of the regular module, viewed in the differential graded homotopy category. -/
abbrev shiftK (A : CochainDGAlgebra.{u, v} R) (k : ℤ) :
    K R (DifferentialGradedModule.{u, v} A) :=
  ⟨A.regularModule[k]⟩

/-- The canonical unit generator of the shifted regular module, in degree `-k`. -/
def shiftedUnit (A : CochainDGAlgebra.{u, v} R) (k : ℤ) : (A.regularModule[k]).X (-k) :=
  cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (neg_add_cancel k).symm) A.one

/-- The shifted unit generator is closed. -/
theorem shiftedUnit_closed (A : CochainDGAlgebra.{u, v} R) (k : ℤ) :
    (A.regularModule[k]).d (-k) (shiftedUnit A k) = 0 := by
  change ModuleCat.castLinearMap _
    ((k.negOnePow : R) • ModuleCat.Hom.hom (A.d (-k + k))) (shiftedUnit A k) = 0
  rw [castLinearMap_apply, LinearMap.smul_apply]
  have hz : A.d (-k + k) (shiftedUnit A k) = 0 := by
    unfold shiftedUnit
    erw [cast_d A (neg_add_cancel k).symm, d_one_eq_zero]
    exact cast_zero (congrArg (fun n : ℤ ↦ A.X (n + 1)) (neg_add_cancel k).symm)
  rw [hz, smul_zero]
  exact cast_zero (congrArg A.X (DifferentialGradedModule.shift_d_index (-k) k))

/-- The target degree obtained by acting on the shifted unit is the original algebra degree. -/
theorem shiftedUnitActionIndex (k n : ℤ) : ((-k : ℤ) + (n + k)) + k = n + k := by ring

/-- The shifted unit generates every homogeneous component of the shifted regular module. -/
theorem shiftedUnit_smul (A : CochainDGAlgebra.{u, v} R) (k n : ℤ) (x : A.X (n + k)) :
    cast
      (congrArg (fun m : ℤ ↦ (A.X m : Type v))
        (shiftedUnitActionIndex k n))
      ((A.regularModule[k]).smul (-k) (n + k) (shiftedUnit A k) x) = x := by
  change cast _ (ModuleCat.castLinearMap
    (congrArg (fun t : ℤ ↦ ModuleCat.of R (A.X (n + k) →ₗ[R] A.X t))
      (DifferentialGradedModule.shift_smul_index (-k) (n + k) k))
    (A.mul (-k + k) (n + k)) (shiftedUnit A k) x) = x
  rw [castLinearMap₂_apply
    (congrArg A.X (DifferentialGradedModule.shift_smul_index (-k) (n + k) k))]
  unfold shiftedUnit
  erw [cast_mul_left A (neg_add_cancel k).symm]
  simpa only [cast_cast] using A.one_mul_apply (n + k) x

/-- Evaluate a closed map from a shifted regular module on its unit generator. -/
noncomputable def cycleOfHom (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    M.cycles (-k) :=
  (M.toCochainComplex.sc (-k)).moduleCatCyclesIso.inv
    ⟨cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k)))
      (f.val.1 (-k) (shiftedUnit A k)), by
        change ModuleCat.Hom.hom
          (M.toCochainComplex.d (-k) ((ComplexShape.up ℤ).next (-k))) _ = 0
        rw [show (ComplexShape.up ℤ).next (-k) = -k + 1 from (ComplexShape.up ℤ).next_eq' rfl]
        rw [DifferentialGradedModule.toCochainComplex_d]
        change M.d (-k) _ = 0
        erw [closedMap_comm_d f (-k) (shiftedUnit A k), shiftedUnit_closed A k, map_zero]
        exact cast_zero (congrArg M.X (add_zero (-k + 1)))⟩

/-- The underlying cycle of `cycleOfHom` is evaluation on the shifted unit. -/
@[simp]
theorem cycleOfHom_iCycles (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    ModuleCat.Hom.hom (M.iCycles (-k)) (cycleOfHom A M k f) =
      cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k)))
        (f.val.1 (-k) (shiftedUnit A k)) := by
  change ModuleCat.Hom.hom ((M.toCochainComplex.sc (-k)).iCycles)
      (cycleOfHom A M k f) = _
  rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i
    (M.toCochainComplex.sc (-k))]
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply, cycleOfHom, Submodule.coe_mk]
  rfl

/-- Evaluation on the shifted unit as an `R`-linear map from closed morphisms to cycles. -/
noncomputable def cycleEvaluation (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) →ₗ[R]
      M.cycles (-k) where
  toFun := cycleOfHom A M k
  map_add' := by
    intro f g
    let S := M.toCochainComplex.sc (-k)
    letI : Mono (M.iCycles (-k)) := by
      change Mono S.iCycles
      rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i S]
      infer_instance
    apply ((ModuleCat.mono_iff_injective (M.iCycles (-k))).mp inferInstance)
    simp only [map_add]
    rw [cycleOfHom_iCycles, cycleOfHom_iCycles, cycleOfHom_iCycles]
    change cast _ ((f.val.1 (-k) + g.val.1 (-k)) (shiftedUnit A k)) = _
    simp only [LinearMap.add_apply]
    have hc {i j : ℤ} (h : i = j) (a b : M.X i) :
        cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) (a + b) =
          cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) a +
            cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) b := by
      cases h
      rfl
    exact hc (add_zero (-k)) _ _
  map_smul' := by
    intro r f
    let S := M.toCochainComplex.sc (-k)
    letI : Mono (M.iCycles (-k)) := by
      change Mono S.iCycles
      rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i S]
      infer_instance
    apply ((ModuleCat.mono_iff_injective (M.iCycles (-k))).mp inferInstance)
    simp only [map_smul]
    rw [cycleOfHom_iCycles, cycleOfHom_iCycles]
    change cast _ ((r • f.val.1 (-k)) (shiftedUnit A k)) = _
    simp only [LinearMap.smul_apply]
    have hc {i j : ℤ} (h : i = j) (a : M.X i) :
        cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) (r • a) =
          r • cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) a := by
      cases h
      rfl
    exact hc (add_zero (-k)) _

/-- Applying the linear evaluation map agrees with `cycleOfHom`. -/
@[simp]
theorem cycleEvaluation_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    cycleEvaluation A M k f = cycleOfHom A M k f := rfl

/-- Evaluation followed by the cycles inclusion is literal evaluation on the shifted unit. -/
@[simp]
theorem cycleEvaluation_iCycles (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    ModuleCat.Hom.hom (M.iCycles (-k)) (cycleEvaluation A M k f) =
      cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k)))
        (f.val.1 (-k) (shiftedUnit A k)) := by
  simpa only [cycleEvaluation_apply] using cycleOfHom_iCycles A M k f

/-- Evaluation on the shifted unit is natural under postcomposition in the target DG module. -/
theorem cycleEvaluation_naturality (A : CochainDGAlgebra.{u, v} R)
    {M N : DifferentialGradedModule.{u, v} A} (k : ℤ) (g : M ⟶ N)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    cycleEvaluation A N k (f ≫ (DifferentialGradedModule.toComp A).map g) =
      ModuleCat.Hom.hom ((DifferentialGradedModule.cyclesFunctor A (-k)).map g)
        (cycleEvaluation A M k f) := by
  let S := N.toCochainComplex.sc (-k)
  letI : Mono (N.iCycles (-k)) := by
    change Mono S.iCycles
    rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i S]
    infer_instance
  apply ((ModuleCat.mono_iff_injective (N.iCycles (-k))).mp inferInstance)
  rw [cycleEvaluation_iCycles]
  have h := congrArg (fun q ↦ ModuleCat.Hom.hom q (cycleEvaluation A M k f))
    (HomologicalComplex.cyclesMap_i (DifferentialGradedModule.Hom.toCochainMap g) (-k))
  simp only [ModuleCat.comp_apply] at h
  change _ = _ at h
  erw [cycleEvaluation_iCycles] at h
  erw [h]
  exact closedComp_apply g f (-k) (shiftedUnit A k)

/-- The degree equality used to let a cycle generate a degree-zero map from a shifted regular
module. -/
theorem cycleActionIndex (k n : ℤ) : (-k : ℤ) + (n + k) = n + 0 := by ring

/-- The underlying element of the degree-`-k` module represented by a cycle. -/
def cycleValue {A : CochainDGAlgebra.{u, v} R} (M : DifferentialGradedModule.{u, v} A)
    (k : ℤ) (z : M.cycles (-k)) :
    M.X (-k) :=
  ModuleCat.Hom.hom (M.iCycles (-k)) z

private theorem shift_action_apply (A : CochainDGAlgebra.{u, v} R) (k n m : ℤ)
    (x : A.X (n + k)) (a : A.X m) :
    (A.regularModule[k]).smul n m x a =
      cast (congrArg (fun t : ℤ ↦ (A.X t : Type v))
        (DifferentialGradedModule.shift_smul_index n m k)) (A.mul (n + k) m x a) := by
  have ht {P Q N N' : ModuleCat.{v} R} (h : N = N')
      (f : P →ₗ[R] Q →ₗ[R] N) (x : P) (y : Q) :
      ModuleCat.castLinearMap
        (congrArg (fun X : ModuleCat.{v} R ↦ ModuleCat.of R (Q →ₗ[R] X)) h) f x y =
        cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x y) := by
    cases h
    rfl
  exact ht (congrArg A.X (DifferentialGradedModule.shift_smul_index n m k))
    (A.mul (n + k) m) x a

private theorem actionFamily_linear (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (z : M.cycles (-k)) :
    (fun n ↦ ModuleCat.castLinearMap
        (congrArg M.X ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm))
        (M.smul (-k) (n + k) (cycleValue M k z))) ∈
      DifferentialGradedModule.gradedHomSubmodule A (A.regularModule[k]) M 0 := by
  intro n m x a
  change A.X (n + k) at x
  erw [castLinearMap_apply
    (congrArg M.X ((neg_add_cancel_comm_assoc k (n + m)).trans (add_zero (n + m)).symm))]
  erw [castLinearMap_apply
    (congrArg M.X ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm))]
  erw [shift_action_apply A k n m x a,
    smul_cast_right M (-k) (DifferentialGradedModule.shift_smul_index n m k),
    smul_cast_left M ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm),
    M.smul_mul]
  simp only [cast_cast]

private theorem module_cast_smul (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (r : R) (x : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x := by
  cases h
  rfl

private theorem cycleValue_closed {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (z : M.cycles (-k)) :
    M.d (-k) (cycleValue M k z) = 0 := by
  have h := congrArg (fun q ↦ ModuleCat.Hom.hom q z)
    (M.toCochainComplex.iCycles_d (-k) (-k + 1))
  simp only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
    DifferentialGradedModule.toCochainComplex_d] at h
  exact h

private theorem shift_d_apply (A : CochainDGAlgebra.{u, v} R) (k n : ℤ)
    (x : A.X (n + k)) :
    (A.regularModule[k]).d n x =
      cast (congrArg (fun t : ℤ ↦ (A.X t : Type v))
        (DifferentialGradedModule.shift_d_index n k))
        ((k.negOnePow : R) • A.d (n + k) x) := by
  exact castLinearMap_apply
    (congrArg A.X (DifferentialGradedModule.shift_d_index n k))
    ((k.negOnePow : R) • ModuleCat.Hom.hom (A.d (n + k))) x

private theorem cycle_action_d {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (k n : ℤ) (z : M.cycles (-k))
    (x : A.X (n + k)) :
    M.d (-k + (n + k)) (M.smul (-k) (n + k) (cycleValue M k z) x) =
      ((-k).negOnePow : R) •
        cast (DifferentialGradedModule.dRightActionTarget (-k) (n + k))
          (M.smul (-k) (n + k + 1) (cycleValue M k z) (A.d (n + k) x)) := by
  have h := M.comm_d (-k) (n + k) (cycleValue M k z) x
  rw [cycleValue_closed] at h
  simp only [map_zero, LinearMap.zero_apply] at h
  have hz : cast (DifferentialGradedModule.dLeftActionTarget (M := M.X) (-k) (n + k))
      (0 : M.X ((-k + 1) + (n + k))) = (0 : M.X (-k + (n + k) + 1)) := by
    have ht : (-k + 1) + (n + k) = -k + (n + k) + 1 := by ring
    have hzero (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (e : i = j) :
        cast (congrArg (fun n : ℤ ↦ (X n : Type v)) e) (0 : X i) = (0 : X j) := by
      cases e
      rfl
    exact hzero M.X ht
  simpa only [hz, zero_add] using h

private theorem actionFamily_closed (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (z : M.cycles (-k)) :
    DifferentialGradedModule.gradedHomDifferential (L := A.regularModule[k]) (M := M) 0
      ⟨fun n ↦ ModuleCat.castLinearMap
        (congrArg M.X ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm))
        (M.smul (-k) (n + k) (cycleValue M k z)), actionFamily_linear A M k z⟩ = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  change A.X (n + k) at x
  simp only [DifferentialGradedModule.gradedHomDifferential,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    castLinearMap_apply, Pi.zero_apply, LinearMap.zero_apply]
  erw [module_cast_d M ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm),
    cycle_action_d M k n z x, shift_d_apply A k n x,
    smul_cast_right M (-k) (DifferentialGradedModule.shift_d_index n k), map_smul]
  simp only [cast_cast]
  rw [module_cast_smul M.X (by ring : -k + (n + k) + 1 = n + (0 + 1)),
    module_cast_smul M.X (by ring : -k + (n + k + 1) = n + (0 + 1))]
  simp only [cast_cast, Int.negOnePow_neg, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, one_smul, sub_self]
  rfl


/-- A cycle generates a closed degree-zero map from the shifted regular module. -/
def homOfCycle (A : CochainDGAlgebra.{u, v} R) (M : DifferentialGradedModule.{u, v} A)
    (k : ℤ) (z : M.cycles (-k)) :
    shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A)) :=
  ⟨⟨fun n ↦
      ModuleCat.castLinearMap
        (congrArg M.X ((neg_add_cancel_comm_assoc k n).trans (add_zero n).symm))
        (M.smul (-k) (n + k) (cycleValue M k z)),
      by exact actionFamily_linear A M k z⟩,
    by exact actionFamily_closed A M k z⟩

/-- Lemma 22.16.2 (1) (09K1): closed maps from the shifted regular module are canonically
`R`-linearly equivalent to the cycles in degree `-k`. -/
@[stacks 09K1 "closed maps from a shifted free module are cycles"]
noncomputable def homLinearEquivCycles (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) ≃ₗ[R]
      M.cycles (-k) where
  toLinearMap := cycleEvaluation A M k
  invFun := homOfCycle A M k
  left_inv := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    have hx : cast
        (congrArg (fun t : ℤ ↦ ((A.regularModule[k]).X t : Type v))
          (neg_add_cancel_comm_assoc k n))
        ((A.regularModule[k]).smul (-k) (n + k) (shiftedUnit A k) x) = x :=
      shiftedUnit_smul A k n x
    have hf := congrArg (fun x ↦ f.val.1 n x) hx
    rw [map_cast (fun n x ↦ f.val.1 n x) (neg_add_cancel_comm_assoc k n)] at hf
    rw [f.val.property (-k) (n + k) (shiftedUnit A k) x] at hf
    dsimp only [homOfCycle]
    erw [castLinearMap_apply]
    unfold cycleValue
    erw [cycleEvaluation_iCycles, smul_cast_left M (add_zero (-k)) (n + k)]
    simpa only [cast_cast] using hf
  right_inv := by
    intro z
    let S := M.toCochainComplex.sc (-k)
    letI : Mono (M.iCycles (-k)) := by
      change Mono S.iCycles
      rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i S]
      infer_instance
    apply ((ModuleCat.mono_iff_injective (M.iCycles (-k))).mp inferInstance)
    erw [cycleEvaluation_iCycles]
    change cast _ (ModuleCat.castLinearMap
      (congrArg M.X ((neg_add_cancel_comm_assoc k (-k)).trans (add_zero (-k)).symm))
      (M.smul (-k) (-k + k) (cycleValue M k z)) (shiftedUnit A k)) = _
    erw [castLinearMap_apply]
    unfold shiftedUnit
    erw [smul_cast_right M (-k) (neg_add_cancel k).symm]
    have h := congrArg (fun t ↦
      cast (congrArg (fun i : ℤ ↦ (M.X i : Type v)) (add_zero (-k))) t)
      (M.smul_one 1 (-k) (cycleValue M k z))
    simpa only [one_smul, cast_cast, cast_eq, cycleValue] using h

/-- The forward map of `homLinearEquivCycles` is evaluation on the shifted unit. -/
@[simp]
theorem homLinearEquivCycles_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    homLinearEquivCycles A M k f = cycleEvaluation A M k f := rfl

/-- The inverse linear equivalence is the closed map generated by a cycle. -/
@[simp]
theorem homLinearEquivCycles_symm_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (z : M.cycles (-k)) :
    (homLinearEquivCycles A M k).symm z = homOfCycle A M k z := rfl

/-- The underlying set equivalence of `homLinearEquivCycles`. -/
noncomputable def homEquivCycles (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) ≃
      M.cycles (-k) :=
  (homLinearEquivCycles A M k).toEquiv

/-- The underlying cycles equivalence evaluates a closed map on the shifted unit. -/
@[simp]
theorem homEquivCycles_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    homEquivCycles A M k f = cycleOfHom A M k f := rfl

/-- The inverse underlying cycles equivalence is the map generated by the chosen cycle. -/
@[simp]
theorem homEquivCycles_symm_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (z : M.cycles (-k)) :
    (homEquivCycles A M k).symm z = homOfCycle A M k z := rfl

/-- Homotopic closed maps have evaluations representing the same homology class. -/
theorem homotopic_cycleEvaluation (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f g : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A)))
    (hfg : Homotopic (A.regularModule[k]) M f g) :
    ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k f) =
      ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k g) := by
  obtain ⟨h, hh⟩ := hfg
  have he := congrArg (fun q : DifferentialGradedModule.GradedHom A
      (A.regularModule[k]) M 0 ↦ q.1 (-k) (shiftedUnit A k)) hh
  change f.val.1 (-k) (shiftedUnit A k) - g.val.1 (-k) (shiftedUnit A k) =
    (DifferentialGradedModule.gradedHomDifferential (-1) h).1 (-k)
      (shiftedUnit A k) at he
  simp only [DifferentialGradedModule.gradedHomDifferential,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    castLinearMap_apply, shiftedUnit_closed, map_zero] at he
  have hz := cast_zero (congrArg M.X
    (DifferentialGradedModule.gradedHom_differential_right_index (-k) (-1)))
  rw [hz, smul_zero, sub_zero] at he
  let S := M.toCochainComplex.sc (-k)
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  have hπ (z : M.cycles (-k)) := congrArg (fun q ↦ ModuleCat.Hom.hom q z)
    S.homology_π_ι
  simp only [ModuleCat.comp_apply] at hπ
  change ModuleCat.Hom.hom S.homologyι
      (ModuleCat.Hom.hom S.homologyπ (cycleEvaluation A M k f)) =
    ModuleCat.Hom.hom S.homologyι
      (ModuleCat.Hom.hom S.homologyπ (cycleEvaluation A M k g))
  erw [hπ, hπ]
  erw [cycleEvaluation_iCycles, cycleEvaluation_iCycles]
  apply (S.moduleCat_pOpcycles_eq_iff _ _).mpr
  have hp : (ComplexShape.up ℤ).prev (-k) = -k + -1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (-k + -1) + 1 = -k; omega)
  change ∃ y : M.toCochainComplex.X ((ComplexShape.up ℤ).prev (-k)),
    M.toCochainComplex.d _ (-k) y = _
  rw [hp]
  refine ⟨h.1 (-k) (shiftedUnit A k), ?_⟩
  have he' := congrArg (fun x ↦
    cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k))) x) he
  have cast_sub {i j : ℤ} (e : i = j) (x y : M.X i) :
      cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) e) (x - y) =
        cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) e) x -
          cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) e) y := by
    cases e
    rfl
  rw [cast_sub (add_zero (-k))] at he'
  rw [he']
  simp only [cast_cast]
  dsimp [DifferentialGradedModule.toCochainComplex]
  simp [CochainComplex.of.d, eqToHom_apply]

private theorem homotopyActionIndex (k n : ℤ) : (-k + -1) + (n + k) = n + -1 := by
  omega

/-- A boundary between unit evaluations generates a homotopy between the closed maps. -/
theorem homotopic_of_cycleEvaluation_homology_eq (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f g : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A)))
    (hfg : ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k f) =
      ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k g)) :
    Homotopic (A.regularModule[k]) M f g := by
  let S := M.toCochainComplex.sc (-k)
  have hπ (z : M.cycles (-k)) := congrArg (fun q ↦ ModuleCat.Hom.hom q z)
    S.homology_π_ι
  simp only [ModuleCat.comp_apply] at hπ
  have he := congrArg (fun z ↦ ModuleCat.Hom.hom S.homologyι z) hfg
  change ModuleCat.Hom.hom S.homologyι
      (ModuleCat.Hom.hom S.homologyπ (cycleEvaluation A M k f)) =
    ModuleCat.Hom.hom S.homologyι
      (ModuleCat.Hom.hom S.homologyπ (cycleEvaluation A M k g)) at he
  erw [hπ, hπ, cycleEvaluation_iCycles, cycleEvaluation_iCycles] at he
  have hr := (S.moduleCat_pOpcycles_eq_iff _ _).mp he
  have hp : (ComplexShape.up ℤ).prev (-k) = -k + -1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (-k + -1) + 1 = -k; omega)
  change ∃ y : M.toCochainComplex.X ((ComplexShape.up ℤ).prev (-k)),
    M.toCochainComplex.d _ (-k) y = _ at hr
  rw [hp] at hr
  obtain ⟨y, hy⟩ := hr
  let h : DifferentialGradedModule.GradedHom A (A.regularModule[k]) M (-1) :=
    ⟨fun n ↦ ModuleCat.castLinearMap
      (congrArg M.X (homotopyActionIndex k n))
      (M.smul (-k + -1) (n + k) y), by
        intro n m x a
        change A.X (n + k) at x
        erw [castLinearMap_apply (congrArg M.X (homotopyActionIndex k (n + m)))]
        erw [castLinearMap_apply (congrArg M.X (homotopyActionIndex k n))]
        erw [shift_action_apply A k n m x a,
          smul_cast_right M (-k + -1) (DifferentialGradedModule.shift_smul_index n m k),
          smul_cast_left M (homotopyActionIndex k n),
          M.smul_mul]
        simp only [cast_cast]
        rfl⟩
  have hu : h.1 (-k) (shiftedUnit A k) = y := by
    dsimp only [h]
    erw [castLinearMap_apply]
    unfold shiftedUnit
    erw [smul_cast_right M (-k + -1) (neg_add_cancel k).symm]
    have hone := congrArg (fun x ↦ cast
      (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k + -1))) x)
      (M.smul_one 1 (-k + -1) y)
    simpa only [one_smul, cast_cast, cast_eq] using hone
  let b : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A)) :=
    ⟨DifferentialGradedModule.gradedHomDifferential (-1) h, by
      exact DifferentialGradedCategory.d_sq (R := R) (X := A.regularModule[k]) (Y := M)
        (-1) h⟩
  have hb : f - g = b := by
    apply (homLinearEquivCycles A M k).injective
    change cycleEvaluation A M k (f - g) = cycleEvaluation A M k b
    letI : Mono (M.iCycles (-k)) := by
      change Mono S.iCycles
      rw [← CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i S]
      infer_instance
    apply (ModuleCat.mono_iff_injective (M.iCycles (-k))).mp inferInstance
    simp only [map_sub]
    rw [cycleEvaluation_iCycles, cycleEvaluation_iCycles, cycleEvaluation_iCycles]
    change _ = cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (-k)))
      ((DifferentialGradedModule.gradedHomDifferential (-1) h).1 (-k) (shiftedUnit A k))
    simp only [DifferentialGradedModule.gradedHomDifferential,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      castLinearMap_apply, shiftedUnit_closed, map_zero, hu]
    have hz := cast_zero (congrArg M.X
      (DifferentialGradedModule.gradedHom_differential_right_index (-k) (-1)))
    rw [hz, smul_zero, sub_zero, ← hy]
    simp only [cast_cast]
    dsimp [DifferentialGradedModule.toCochainComplex]
    simp [CochainComplex.of.d, eqToHom_apply]
  refine ⟨h, ?_⟩
  exact congrArg Subtype.val hb

/-- Evaluation on the shifted unit followed by the homology projection, as an `R`-linear map
on homotopy classes. -/
noncomputable def homologyEvaluation (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) →ₗ[R]
      M.homology (-k) where
  toFun := Quotient.lift
    (fun f ↦ ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k f))
    (homotopic_cycleEvaluation A M k)
  map_add' := by
    intro f g
    refine Quotient.inductionOn₂ f g ?_
    intro f g
    change (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) at f g
    exact (ModuleCat.Hom.hom (M.homologyπ (-k))).comp
      (cycleEvaluation A M k) |>.map_add f g
  map_smul' := by
    intro r f
    refine Quotient.inductionOn f ?_
    intro f
    change (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) at f
    exact (ModuleCat.Hom.hom (M.homologyπ (-k))).comp
      (cycleEvaluation A M k) |>.map_smul r f

/-- The compatibility function underlying `homologyEvaluation`. -/
noncomputable abbrev homotopyToHomology (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) →
      M.homology (-k) :=
  homologyEvaluation A M k

/-- On a represented closed map, `homotopyToHomology` is its cycle followed by the homology
projection. -/
theorem homotopyToHomology_inK (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    homotopyToHomology A M k f.inK =
      ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleOfHom A M k f) := by
  rfl

/-- On a represented closed map, linear homology evaluation is the class of its evaluated
cycle. -/
@[simp]
theorem homologyEvaluation_inK (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) :
    homologyEvaluation A M k f.inK =
      ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleEvaluation A M k f) := by
  rfl

/-- Evaluation on homotopy classes is natural under postcomposition in the target DG module. -/
theorem homologyEvaluation_naturality (A : CochainDGAlgebra.{u, v} R)
    {M N : DifferentialGradedModule.{u, v} A} (k : ℤ) (g : M ⟶ N)
    (f : shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) :
    homologyEvaluation A N k (f ≫ (DifferentialGradedModule.toK A).map g) =
      ModuleCat.Hom.hom ((DifferentialGradedModule.homologyFunctor A (-k)).map g)
        (homologyEvaluation A M k f) := by
  refine Quotient.inductionOn f ?_
  intro f
  change (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) at f
  change ModuleCat.Hom.hom (N.homologyπ (-k))
      (cycleEvaluation A N k (f ≫ (DifferentialGradedModule.toComp A).map g)) = _
  rw [cycleEvaluation_naturality]
  have h := congrArg (fun q ↦ ModuleCat.Hom.hom q (cycleEvaluation A M k f))
    (HomologicalComplex.homologyπ_naturality (DifferentialGradedModule.Hom.toCochainMap g) (-k))
  simp only [ModuleCat.comp_apply] at h
  exact h.symm

/-- Choose a cycle representative through ModuleCat's explicit kernel-quotient homology model. -/
noncomputable def cycleOfHomology {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (x : M.homology (-k)) : M.cycles (-k) :=
  (M.toCochainComplex.sc (-k)).moduleCatCyclesIso.inv
    (Quotient.out
      (((M.toCochainComplex.sc (-k)).moduleCatHomologyIso.hom x)))

/-- The chosen cycle representative projects to the original homology class. -/
@[simp]
theorem cycleOfHomology_homologyπ {A : CochainDGAlgebra.{u, v} R}
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (x : M.homology (-k)) :
    ModuleCat.Hom.hom (M.homologyπ (-k)) (cycleOfHomology M k x) = x := by
  let S := M.toCochainComplex.sc (-k)
  change ConcreteCategory.hom S.homologyπ (cycleOfHomology M k x) = x
  let q := Quotient.out (S.moduleCatHomologyIso.hom x)
  have hq : S.moduleCatLeftHomologyData.π q = S.moduleCatHomologyIso.hom x := by
    change Submodule.Quotient.mk q = S.moduleCatHomologyIso.hom x
    exact Quotient.out_eq _
  have h := CategoryTheory.ShortComplex.moduleCatCyclesIso_inv_π S
  have hx := congrArg (fun m ↦ m q) h
  simp only [ModuleCat.comp_apply] at hx
  rw [hq] at hx
  change ConcreteCategory.hom S.homologyπ
      (S.moduleCatCyclesIso.inv (Quotient.out (S.moduleCatHomologyIso.hom x))) = x
  exact hx.trans (S.moduleCatHomologyIso.hom_inv_id_apply x)

/-- A homology class determines the homotopy class generated by a chosen cycle representative. -/
noncomputable def homotopyOfHomology (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (x : M.homology (-k)) :
    shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A)) :=
  (homOfCycle A M k (cycleOfHomology M k x)).inK

/-- Lemma 22.16.2 (2) (09K1): morphisms in the homotopy category from the shifted regular
module are canonically `R`-linearly equivalent to the homology classes in degree `-k`. -/
@[stacks 09K1 "homotopy classes from a shifted free module are homology classes"]
noncomputable def homotopyLinearEquivHomology (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) ≃ₗ[R]
      M.homology (-k) where
  toLinearMap := homologyEvaluation A M k
  invFun := homotopyOfHomology A M k
  left_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro f
    change (shiftComp A k ⟶ (⟨M⟩ : Comp R (DifferentialGradedModule.{u, v} A))) at f
    apply Quotient.sound
    apply homotopic_of_cycleEvaluation_homology_eq A M k
    change ModuleCat.Hom.hom (M.homologyπ (-k))
      (cycleEvaluation A M k (homOfCycle A M k
        (cycleOfHomology M k (homologyEvaluation A M k f.inK)))) = _
    change ModuleCat.Hom.hom (M.homologyπ (-k))
      (homLinearEquivCycles A M k ((homLinearEquivCycles A M k).symm
        (cycleOfHomology M k (homologyEvaluation A M k f.inK)))) = _
    rw [LinearEquiv.apply_symm_apply, cycleOfHomology_homologyπ, homologyEvaluation_inK]
  right_inv := by
    intro x
    change homologyEvaluation A M k (homOfCycle A M k (cycleOfHomology M k x)).inK = x
    rw [homologyEvaluation_inK]
    change ModuleCat.Hom.hom (M.homologyπ (-k))
      (homLinearEquivCycles A M k ((homLinearEquivCycles A M k).symm
        (cycleOfHomology M k x))) = x
    rw [LinearEquiv.apply_symm_apply, cycleOfHomology_homologyπ]

/-- The forward map of `homotopyLinearEquivHomology` is evaluation on the shifted unit. -/
@[simp]
theorem homotopyLinearEquivHomology_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) :
    homotopyLinearEquivHomology A M k f = homologyEvaluation A M k f := rfl

/-- The inverse linear equivalence is represented by a chosen cycle. -/
@[simp]
theorem homotopyLinearEquivHomology_symm_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (x : M.homology (-k)) :
    (homotopyLinearEquivHomology A M k).symm x = homotopyOfHomology A M k x := rfl

/-- The underlying set equivalence of `homotopyLinearEquivHomology`. -/
noncomputable def homotopyEquivHomology (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) ≃
      M.homology (-k) :=
  (homotopyLinearEquivHomology A M k).toEquiv

/-- The underlying homotopy-to-homology equivalence is the canonical evaluation map. -/
@[simp]
theorem homotopyEquivHomology_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : shiftK A k ⟶ (⟨M⟩ : K R (DifferentialGradedModule.{u, v} A))) :
    homotopyEquivHomology A M k f = homotopyToHomology A M k f := rfl

/-- The inverse underlying equivalence is represented by a chosen cycle. -/
@[simp]
theorem homotopyEquivHomology_symm_apply (A : CochainDGAlgebra.{u, v} R)
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) (x : M.homology (-k)) :
    (homotopyEquivHomology A M k).symm x = homotopyOfHomology A M k x := rfl

end RegularModule

end CochainDGAlgebra
