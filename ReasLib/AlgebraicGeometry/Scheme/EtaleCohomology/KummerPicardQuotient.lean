module

public import ReasLib.Algebra.Category.Ring.Sheaf.Kummer
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.GroupTheory.QuotientGroup.Defs
import all ReasLib.Algebra.Category.Ring.Sheaf.Kummer
import all ReasLib.Algebra.Category.Ring.Sheaf.Units

/-!
# The quotient induced by a Kummer boundary

The kernel calculation is valid on any ringed site. Surjectivity additionally
requires vanishing of second cohomology of the units sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w a

namespace AlgebraicGeometry.KummerPicardQuotient

/-- The subgroup of multiples, with its canonical range presentation. -/
def nsmulSubgroup (A : Type a) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) n).range

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{max u v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{max u v})]
  (𝒪 : Sheaf J CommRingCat.{max u v}) (n : ℕ)

/-- Cohomology takes the sheaf power map to multiplication by `n`. -/
theorem unitsNsmul_map (q : ℕ) (x : (Sheaf.unitsAddSheaf 𝒪).H q) :
    Sheaf.H.map (Sheaf.unitsNsmul 𝒪 n) q x = n • x := by
  change ((Sheaf.functorH J q).map (n • 𝟙 (Sheaf.unitsAddSheaf 𝒪))) x = _
  rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

variable (hS : (Sheaf.kummerAddShortComplex 𝒪 n).ShortExact)

/-- The connecting homomorphism, using exactly the extension class of Kummer. -/
def boundary : (Sheaf.unitsAddSheaf 𝒪).H 1 →+
    (Sheaf.rootsOfUnityAddSheaf 𝒪 n).H 2 :=
  hS.extClass.postcomp
    ((constantSheaf J AddCommGrpCat.{max u v}).obj (AddCommGrpCat.of (ULift ℤ))) rfl

/-- Consecutive arrows in the Kummer long exact sequence compose to zero. -/
theorem boundary_nsmul (x : (Sheaf.unitsAddSheaf 𝒪).H 1) :
    boundary 𝒪 n hS (n • x) = 0 := by
  rw [← unitsNsmul_map 𝒪 n 1 x]
  change (x.comp (Ext.mk₀ (Sheaf.kummerAddShortComplex 𝒪 n).g) (add_zero 1)).comp
    hS.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero]
  exact (congrArg (fun z : Ext (Sheaf.unitsAddSheaf 𝒪)
    (Sheaf.rootsOfUnityAddSheaf 𝒪 n) 1 => x.comp z (rfl : 1 + 1 = 2))
      hS.comp_extClass).trans (Ext.comp_zero x _ 1 2 rfl)

variable {P : Type a} [AddCommGroup P]
  (e : P →+ (Sheaf.unitsAddSheaf 𝒪).H 1)

/-- The boundary kills multiples in any additive presentation of `H¹(Gₘ)`. -/
theorem nsmulSubgroup_le_ker :
    nsmulSubgroup P n ≤ ((boundary 𝒪 n hS).comp e).ker := by
  rintro _ ⟨x, rfl⟩
  change boundary 𝒪 n hS (e (n • x)) = 0
  rw [map_nsmul, boundary_nsmul]

/-- Exactness identifies the boundary kernel with the subgroup of multiples. -/
theorem ker_eq_nsmulSubgroup (he : Function.Bijective e) :
    ((boundary 𝒪 n hS).comp e).ker = nsmulSubgroup P n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS (e x) (rfl : 1 + 1 = 2) hx
    obtain ⟨z, rfl⟩ := he.2 y
    refine ⟨z, he.1 ?_⟩
    change e (n • z) = e x
    rw [map_nsmul]
    exact (unitsNsmul_map 𝒪 n 1 (e z)).symm.trans hy
  · exact nsmulSubgroup_le_ker 𝒪 n hS e

/-- Vanishing of `H²(Gₘ)` makes the Kummer boundary surjective. -/
theorem boundary_surjective
    (hzero : Subsingleton ((Sheaf.unitsAddSheaf 𝒪).H 2)) :
    Function.Surjective (boundary 𝒪 n hS) := by
  letI := hzero
  intro x
  have hx : Sheaf.H.map (kernel.ι (Sheaf.unitsNsmul 𝒪 n)) 2 x = 0 :=
    hzero.elim _ _
  exact Ext.covariant_sequence_exact₁ _ hS x hx (rfl : 1 + 1 = 2)

/-- The quotient universal property and Kummer exactness give bijectivity. -/
theorem quotient_bijective (he : Function.Bijective e)
    (hzero : Subsingleton ((Sheaf.unitsAddSheaf 𝒪).H 2)) :
    Function.Bijective (QuotientAddGroup.lift (nsmulSubgroup P n)
      ((boundary 𝒪 n hS).comp e) (nsmulSubgroup_le_ker 𝒪 n hS e)) := by
  constructor
  · apply (QuotientAddGroup.injective_lift_iff _ _ _).2
    exact (ker_eq_nsmulSubgroup 𝒪 n hS e he).symm
  · apply QuotientAddGroup.lift_surjective_of_surjective
    exact (boundary_surjective 𝒪 n hS hzero).comp he.2

end AlgebraicGeometry.KummerPicardQuotient
