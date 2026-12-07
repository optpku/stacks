module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.DualSheafTracePairing
public import Mathlib.Algebra.Module.CharacterModule

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualGeometricTraceCharacter
/-- The normalized embedding of degree modulo n into rational characters. -/
def normalizedCharacter (n : ℕ) : ZMod n →+ AddCircle (1 : ℚ) where
  toFun z := ↑((z.val : ℚ) / (n : ℚ))
  map_zero' := by
    simp only [ZMod.val_zero, Nat.cast_zero, zero_div, AddCircle.coe_zero]
  map_add' x y := by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, div_zero, AddCircle.coe_zero, add_zero]
    letI : NeZero n := ⟨hn⟩
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [ZMod.val_add, ← AddCircle.coe_add, ← add_div, ← Nat.cast_add]
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(((x.val + y.val) / n : ℕ) : ℤ), ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, mul_one]
    rw [← sub_div, eq_div_iff hnq]
    have h := congrArg (fun t : ℕ ↦ (t : ℚ)) (Nat.mod_add_div (x.val + y.val) n)
    push_cast at h ⊢
    nlinarith only [h]


variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X C : SchemeOverField k) [Curve C] [Smooth C.hom] [Projective C.hom]
variable (j : X.left ⟶ C.left) [IsOpenImmersion j]
variable (n : ℕ) (hpos : 0 < n) (hn : IsUnit (n : k))
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [X.left.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)) AddCommGrpCat.{u + 1})]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasSheafify C.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf C.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (etaleRestriction j).op.HasLeftKanExtension G]
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))
variable [Sheaf.IsFiniteTypeLocallyConstantModule F]


/-- The geometric compact-support class determines its actual trace character
on dual-sheaf cohomology. All maps precede the perfection theorem. -/
def traceCharacterMap (a b : ℕ) (hab : a + b = 2) :
    ((etaleExtensionByZero j AddCommGrpCat.{u + 1}).obj
      ((ActualSiteExt.moduleForget X.left (ActualRootsModule.Coeff.{u} n)).obj F)).H a →+
    CharacterModule (((ActualSiteExt.moduleForget X.left (ActualRootsModule.Coeff.{u} n)).obj
      (ActualRootsHomCohomology.dualSheaf X n F)).H b) where
  toFun x :=
    { toFun := fun c ↦ normalizedCharacter n
        (ActualDualSheafTrace.pairing X C j n hpos hn F a b hab x c)
      map_zero' := sorry
      map_add' := sorry }
  map_zero' := sorry
  map_add' := sorry

/-- Poincare perfection for the specified normalized geometric evaluation.
The finite local coefficient, invertible n, smooth projective ambient curve,
and open immersion are retained. No group-cohomology comparison is an input. -/
theorem traceCharacterMap_bijective (a b : ℕ) (hab : a + b = 2) :
    Function.Bijective (traceCharacterMap X C j n hpos hn F a b hab) := sorry

/-- The inverse is determined by bijectivity of the constructed trace map. -/
def traceCharacterEquiv (a b : ℕ) (hab : a + b = 2) :
    ((etaleExtensionByZero j AddCommGrpCat.{u + 1}).obj
      ((ActualSiteExt.moduleForget X.left (ActualRootsModule.Coeff.{u} n)).obj F)).H a ≃+
    CharacterModule (((ActualSiteExt.moduleForget X.left (ActualRootsModule.Coeff.{u} n)).obj
      (ActualRootsHomCohomology.dualSheaf X n F)).H b) :=
  AddEquiv.ofBijective (traceCharacterMap X C j n hpos hn F a b hab)
    (traceCharacterMap_bijective X C j n hpos hn F a b hab)

end ActualGeometricTraceCharacter
