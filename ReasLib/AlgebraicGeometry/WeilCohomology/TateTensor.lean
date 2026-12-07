module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.GradedObject.Duality
public import ReasLib.CategoryTheory.GradedObject.Monoidal.Closed
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower

/-!
# Fixed tensor powers for motivic realization

The inverse object is the graded internal Hom into the unit. All comparison
maps use that object and the specified evaluation. This common owner is
independent of correspondences and of classical Weil realization data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.MonoidalCategory TensorProduct

noncomputable section

universe u v

namespace WeilCohomology.MotivicRealization.TateTensor

variable {F : Type v} [Field F]

/-- Use mathlib's existing convolution structure also when elaboration asks
only for its data parent. This fixes the same canonical structure locally. -/
local instance gradedTensorStructure :
    MonoidalCategoryStruct (GradedObject ℤ (ModuleCat.{v} F)) :=
  (GradedObject.monoidalCategory (I := ℤ) (C := ModuleCat.{v} F)).toMonoidalCategoryStruct

/-- The fixed inverse-line candidate is the graded internal Hom into the unit.
Its components are products of ordinary internal Homs. In particular, the object
does not come from choosing a tensor inverse using an invertibility hypothesis. -/
abbrev inverseLine (L : GradedObject ℤ (ModuleCat.{v} F)) :
    GradedObject ℤ (ModuleCat.{v} F) :=
  GradedObject.InternalHom.obj L (𝟙_ (GradedObject ℤ (ModuleCat.{v} F)))

/-- Evaluation of the fixed graded internal Hom, in tensor-left order. -/
def evaluation (L : GradedObject ℤ (ModuleCat.{v} F)) :
    L ⊗ inverseLine L ⟶ 𝟙_ (GradedObject ℤ (ModuleCat.{v} F)) :=
  GradedObject.InternalHom.uncurry (𝟙 (inverseLine L))

/-- Tensor-invertibility makes the specified evaluation an isomorphism: it is
the counit of the explicit graded tensor/internal-Hom adjunction. -/
theorem evaluation_isIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] : IsIso (evaluation L) := by
  change IsIso ((GradedObject.InternalHom.adjunction L).counit.app
    (𝟙_ (GradedObject ℤ (ModuleCat.{v} F))))
  infer_instance

/-- A formula for the reverse evaluation. The auxiliary tensor inverse and its
comparison come from the canonical invertible-object owner and the explicit
invertibility input. Currying its comparison lands in the fixed internal Hom;
no inverse is extracted from `evaluation_isIso`. -/
def evaluationInverse (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    𝟙_ (GradedObject ℤ (ModuleCat.{v} F)) ⟶ L ⊗ inverseLine L :=
  let r := MonoidalCategory.isInvertibleObject.tensorInverseIso L
  r.inv ≫ L ◁ (fun n => Pi.lift fun i =>
    MonoidalClosed.curry
      (GradedObject.Monoidal.ιTensorObj L
        (MonoidalCategory.isInvertibleObject.inverse L) i n (i + n) rfl ≫
          r.hom (i + n)))

/-- The componentwise formula is the canonical graded currying map. The
degree witness in the data formula is `rfl`, so its data do not depend on the
degree or adjunction proofs of the graded closed interface. -/
theorem evaluationInverse_eq (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    evaluationInverse L =
      (MonoidalCategory.isInvertibleObject.tensorInverseIso L).inv ≫
        L ◁ GradedObject.InternalHom.curry
          (MonoidalCategory.isInvertibleObject.tensorInverseIso L).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The explicit reverse evaluation is a right inverse to evaluation. -/
@[reassoc] theorem evaluationInverse_evaluation
    (L : GradedObject ℤ (ModuleCat.{v} F)) [MonoidalCategory.isInvertibleObject L] :
    evaluationInverse L ≫ evaluation L = 𝟙 _ := by
  let r := MonoidalCategory.isInvertibleObject.tensorInverseIso L
  let adj := GradedObject.InternalHom.adjunction L
  have hh : (adj.homEquiv _ _) r.hom = GradedObject.InternalHom.curry r.hom := by
    dsimp only [adj, GradedObject.InternalHom.adjunction]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [evaluationInverse_eq]
  change (r.inv ≫ (tensorLeft L).map (GradedObject.InternalHom.curry r.hom)) ≫
    adj.counit.app (𝟙_ (GradedObject ℤ (ModuleCat.{v} F))) = _
  have he : (tensorLeft L).map ((adj.homEquiv _ _) r.hom) ≫
      adj.counit.app (𝟙_ (GradedObject ℤ (ModuleCat.{v} F))) = r.hom :=
    (adj.homEquiv _ _).symm_apply_apply r.hom
  rw [← hh, Category.assoc]
  exact (congrArg (fun f => r.inv ≫ f) he).trans r.inv_hom_id

/-- The other inverse law is a proposition; it is not used to select the
reverse map, which is already given by `evaluationInverse`. -/
@[reassoc] theorem evaluation_evaluationInverse
    (L : GradedObject ℤ (ModuleCat.{v} F)) [MonoidalCategory.isInvertibleObject L] :
    evaluation L ≫ evaluationInverse L = 𝟙 _ := by
  letI := evaluation_isIso L
  apply (cancel_mono (evaluation L)).mp
  simp only [Category.assoc, evaluationInverse_evaluation, Category.comp_id, Category.id_comp]

/-- Cancel the line against its fixed internal-Hom inverse. Both maps are
specified formulas; the equation proofs do not supply data by selection. -/
def evaluationIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    L ⊗ inverseLine L ≅ 𝟙_ (GradedObject ℤ (ModuleCat.{v} F)) where
  hom := evaluation L
  inv := evaluationInverse L
  hom_inv_id := evaluation_evaluationInverse L
  inv_hom_id := evaluationInverse_evaluation L

@[simp] theorem evaluationIso_hom (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (evaluationIso L).hom = evaluation L := rfl

/-- The inverse evaluation uses the explicit currying formula. -/
@[simp] theorem evaluationIso_inv (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (evaluationIso L).inv = evaluationInverse L := rfl

/-- The fixed inverse line really is tensor-invertible. This is a property of
the internal-Hom object, rather than a choice of another inverse object. -/
theorem inverseLine_invertible (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    MonoidalCategory.isInvertibleObject (inverseLine L) := by
  apply (MonoidalCategory.isInvertibleObject.iff_exists_tensorInverse _).mpr
  exact ⟨L, ⟨β_ (inverseLine L) L ≪≫ evaluationIso L⟩, ⟨evaluationIso L⟩⟩

/-- Left-associated iteration is fixed by this recursion; exponent zero is
the tensor unit, and each successor tensors the previous power on the right. -/
def natPower (L : GradedObject ℤ (ModuleCat.{v} F)) :
    ℕ → GradedObject ℤ (ModuleCat.{v} F)
  | 0 => 𝟙_ _
  | n + 1 => natPower L n ⊗ L

/-- Integer tensor powers of a graded line. Negative powers use the fixed
internal-Hom inverse, with the same recursion as positive powers. -/
def power (L : GradedObject ℤ (ModuleCat.{v} F)) :
    ℤ → GradedObject ℤ (ModuleCat.{v} F)
  | .ofNat n => natPower L n
  | .negSucc n => natPower (inverseLine L) (n + 1)

@[simp] theorem power_zero (L : GradedObject ℤ (ModuleCat.{v} F)) :
    power L 0 = 𝟙_ _ := rfl

@[simp] theorem power_natCast (L : GradedObject ℤ (ModuleCat.{v} F)) (n : ℕ) :
    power L (n : ℤ) = natPower L n := rfl

@[simp] theorem power_negSucc (L : GradedObject ℤ (ModuleCat.{v} F)) (n : ℕ) :
    power L (Int.negSucc n) = natPower (inverseLine L) (n + 1) := rfl

/-- One negative tensor power is the fixed inverse line, through the left unitor. -/
def powerNegOneIso (L : GradedObject ℤ (ModuleCat.{v} F)) :
    power L (-1) ≅ inverseLine L := λ_ _

/-- One positive tensor power is the original line, through the left unitor. -/
def powerOneIso (L : GradedObject ℤ (ModuleCat.{v} F)) :
    power L 1 ≅ L := λ_ _

/-- Cancel one original line against a successor power of the fixed inverse.
The comparison is built only from associators, the ordinary graded swap,
and the specified evaluation; it chooses no trivialization of the line. -/
def cancelInverseSuccIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] (n : ℕ) :
    L ⊗ natPower (inverseLine L) (n + 1) ≅ natPower (inverseLine L) n :=
  (α_ L (natPower (inverseLine L) n) (inverseLine L)).symm ≪≫
    ((β_ L (natPower (inverseLine L) n)) ⊗ᵢ Iso.refl (inverseLine L)) ≪≫
    α_ (natPower (inverseLine L) n) L (inverseLine L) ≪≫
    (Iso.refl (natPower (inverseLine L) n) ⊗ᵢ evaluationIso L) ≪≫
    ρ_ (natPower (inverseLine L) n)

/-- Nonpositive powers are powers of the same fixed inverse, including zero. -/
theorem power_neg_natCast (L : GradedObject ℤ (ModuleCat.{v} F)) (n : ℕ) :
    power L (-(n : ℤ)) = natPower (inverseLine L) n := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Canonical normalization after adding one Lefschetz factor at a
nonnegative stage. The inverse map is fixed by evaluation, not a free Iso. -/
def cancelNegativePowerIso (L V : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] (n : ℕ) :
    (V ⊗ L) ⊗ power L (-((n : ℤ) + 1)) ≅ V ⊗ power L (-(n : ℤ)) :=
  eqToIso (congrArg (fun W => (V ⊗ L) ⊗ W)
      (by simpa only [Nat.cast_add, Nat.cast_one] using power_neg_natCast L (n + 1))) ≪≫
    α_ V L (natPower (inverseLine L) (n + 1)) ≪≫
    (Iso.refl V ⊗ᵢ cancelInverseSuccIso L n) ≪≫
    eqToIso (congrArg (fun W => V ⊗ W) (power_neg_natCast L n).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Cancelling a negative power is natural in the cohomology factor. The
evaluation and the parenthesization are the same on both sides. -/
@[reassoc] theorem cancelNegativePowerIso_naturality
    (L : GradedObject ℤ (ModuleCat.{v} F)) [MonoidalCategory.isInvertibleObject L]
    {V W : GradedObject ℤ (ModuleCat.{v} F)} (f : V ⟶ W) (n : ℕ) :
    ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 (power L (-((n : ℤ) + 1)))) ≫
        (cancelNegativePowerIso L W n).hom =
      (cancelNegativePowerIso L V n).hom ≫ (f ⊗ₘ 𝟙 (power L (-(n : ℤ)))) := by
  have heq {A B : GradedObject ℤ (ModuleCat.{v} F)} (h : A = B)
      {X Y : GradedObject ℤ (ModuleCat.{v} F)} (g : X ⟶ Y) :
      (g ⊗ₘ 𝟙 A) ≫ eqToHom (congrArg (fun T => Y ⊗ T) h) =
        eqToHom (congrArg (fun T => X ⊗ T) h) ≫ (g ⊗ₘ 𝟙 B) := by
    subst B
    simp
  simp only [cancelNegativePowerIso, Iso.trans_hom, eqToIso.hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom, Category.assoc]
  simp only [← Category.assoc]
  rw [heq (by simpa only [Nat.cast_add, Nat.cast_one] using power_neg_natCast L (n + 1))
    (f ⊗ₘ 𝟙 L)]
  simp only [Category.assoc]
  rw [associator_naturality_assoc]
  rw [← heq (power_neg_natCast L n).symm f]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- Every nonnegative power of an invertible graded line is invertible. -/
theorem natPower_invertible (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] (n : ℕ) :
    MonoidalCategory.isInvertibleObject (natPower L n) := by
  induction n with
  | zero => exact MonoidalCategory.isInvertibleObject.unit
  | succ n hn =>
    letI := hn
    exact MonoidalCategory.isInvertibleObject.tensor (natPower L n) L

/-- All integer powers are invertible under the original line-invertibility
hypothesis. The negative branch uses the proved property of `inverseLine`. -/
theorem power_invertible (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] (n : ℤ) :
    MonoidalCategory.isInvertibleObject (power L n) := by
  cases n with
  | ofNat n => exact natPower_invertible L n
  | negSucc n =>
    letI := inverseLine_invertible L
    exact natPower_invertible (inverseLine L) (n + 1)

/-- The fixed interchange of the two middle factors, using the ordinary graded
symmetry. This specifies both directions without choosing a comparison map. -/
def tensorShuffleIso (A B C D : GradedObject ℤ (ModuleCat.{v} F)) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫
    (Iso.refl A ⊗ᵢ (α_ B C D).symm) ≪≫
    (Iso.refl A ⊗ᵢ ((β_ B C) ⊗ᵢ Iso.refl D)) ≪≫
    (Iso.refl A ⊗ᵢ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

/-- Concatenate the fixed left-associated nonnegative powers. -/
def natPowerAddIso (L : GradedObject ℤ (ModuleCat.{v} F)) (a : ℕ) :
    (b : ℕ) → natPower L a ⊗ natPower L b ≅ natPower L (a + b)
  | 0 => ρ_ (natPower L a)
  | b + 1 =>
    (α_ (natPower L a) (natPower L b) L).symm ≪≫
      (natPowerAddIso L a b ⊗ᵢ Iso.refl L)

set_option backward.isDefEq.respectTransparency false in
/-- Cancel positive powers against powers of the specified internal-Hom inverse.
Every successor cancels the same evaluation map after the fixed middle swap. -/
def cancelNatPowersIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (a b : ℕ) → natPower L a ⊗ natPower (inverseLine L) b ≅
      power L ((a : ℤ) - (b : ℤ))
  | 0, b => by
    simpa only [Nat.cast_zero, zero_sub, natPower] using
      ((λ_ (natPower (inverseLine L) b)) ≪≫ (eqToIso (power_neg_natCast L b)).symm)
  | a + 1, 0 => by
    simpa only [Nat.cast_zero, sub_zero, natPower] using
      ((ρ_ (natPower L (a + 1))) ≪≫ (eqToIso (power_natCast L (a + 1))).symm)
  | a + 1, b + 1 =>
    tensorShuffleIso (natPower L a) L (natPower (inverseLine L) b) (inverseLine L) ≪≫
      (Iso.refl _ ⊗ᵢ evaluationIso L) ≪≫ ρ_ _ ≪≫
      cancelNatPowersIso L a b ≪≫
      eqToIso (congrArg (power L)
        (by omega : (a : ℤ) - (b : ℤ) = ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ)))

set_option backward.isDefEq.respectTransparency false in
/-- The fixed addition comparison for arbitrary integer powers. Mixed signs
use evaluation against the specified inverse, including cancellation to zero. -/
def powerAddIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (m n : ℤ) → power L m ⊗ power L n ≅ power L (m + n)
  | .ofNat a, .ofNat b => by
    change natPower L a ⊗ natPower L b ≅ natPower L (a + b)
    exact natPowerAddIso L a b
  | .ofNat a, .negSucc b =>
    cancelNatPowersIso L a (b + 1) ≪≫
      eqToIso (congrArg (power L)
        (by omega : (a : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) + Int.negSucc b))
  | .negSucc a, .ofNat b =>
    β_ (natPower (inverseLine L) (a + 1)) (natPower L b) ≪≫
      cancelNatPowersIso L b (a + 1) ≪≫
      eqToIso (congrArg (power L)
        (by omega : (b : ℤ) - ((a + 1 : ℕ) : ℤ) = Int.negSucc a + (b : ℤ)))
  | .negSucc a, .negSucc b =>
    natPowerAddIso (inverseLine L) (a + 1) (b + 1) ≪≫
      (eqToIso (power_neg_natCast L ((a + 1) + (b + 1)))).symm ≪≫
      eqToIso (congrArg (power L)
        (by omega : -(((a + 1) + (b + 1) : ℕ) : ℤ) = Int.negSucc a + Int.negSucc b))

/-- Compare the fixed internal-Hom inverse with the categorical power owner's
degree-minus-one object by the explicit right-dual comparison. Both pairings
use their specified evaluations; no isomorphism is selected by existence. -/
def inverseLinePowerIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    inverseLine L ≅ InvertiblePower.obj L (-1) :=
  rightDualIso
    (ExactPairing.ofTensorInverse (evaluationIso L)
      (β_ (inverseLine L) L ≪≫ evaluationIso L))
    (ExactPairing.ofTensorInverse (InvertiblePower.evaluationIso L)
      (InvertiblePower.rightEvaluationIso L))

/-- The fixed nonnegative powers agree with the canonical categorical owner. -/
def natPowerOwnerIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (n : ℕ) → natPower L n ≅ InvertiblePower.obj L (n : ℤ)
  | 0 => (InvertiblePower.zeroIso L).symm
  | n + 1 =>
    (natPowerOwnerIso L n ⊗ᵢ Iso.refl L) ≪≫
      InvertiblePower.rightSuccIso L (n : ℤ) ≪≫
      InvertiblePower.indexIso L (by omega : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ))

/-- Negative powers use the same fixed inverse comparison at every successor. -/
def negPowerOwnerIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (n : ℕ) → natPower (inverseLine L) (n + 1) ≅ InvertiblePower.obj L (Int.negSucc n)
  | 0 => λ_ (inverseLine L) ≪≫ inverseLinePowerIso L
  | n + 1 =>
    (negPowerOwnerIso L n ⊗ᵢ inverseLinePowerIso L) ≪≫
      InvertiblePower.rightPredIso L (Int.negSucc n) ≪≫
      InvertiblePower.indexIso L (by omega : Int.negSucc n - 1 = Int.negSucc (n + 1))

/-- An explicit object comparison to the existing categorical integer-power
owner. This retains the fixed internal-Hom normalization of the public powers. -/
def powerOwnerIso (L : GradedObject ℤ (ModuleCat.{v} F))
    [MonoidalCategory.isInvertibleObject L] :
    (n : ℤ) → power L n ≅ InvertiblePower.obj L n
  | .ofNat n => natPowerOwnerIso L n
  | .negSucc n => negPowerOwnerIso L n

end WeilCohomology.MotivicRealization.TateTensor
