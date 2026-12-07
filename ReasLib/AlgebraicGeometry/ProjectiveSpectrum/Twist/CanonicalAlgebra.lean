module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit

/-!
# The graded algebra of the actual Serre twisting sheaves

The objects are the associated sheaves of the translated regular grading.
The unit is the constant fraction1, and multiplication is multiplication of
homogeneous localized fractions at every point. Neither the modules nor their
algebra operations are supplied as arbitrary presentation data.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u v

namespace AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra

section GradedRing

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The regular module grading of an arbitrary graded ring, with its canonical integer
scalar action. The homogeneous subsets are unchanged. -/
def regularModuleGrading (d : ℕ) : Submodule ℤ A where
  carrier := 𝒜 d
  zero_mem' := zero_mem _
  add_mem' := fun hx hy ↦ add_mem hx hy
  smul_mem' := fun n _ hx ↦ zsmul_mem hx n

/-- Multiplication is the graded action on the regular module. -/
instance regularModuleGrading_gradedSMul :
    SetLike.GradedSMul 𝒜 (regularModuleGrading 𝒜) where
  smul_mem := fun {i j a x} ha hm ↦ SetLike.GradedMul.mul_mem (A := 𝒜) ha hm

/-- The regular graded action remains homogeneous after translating module degrees. -/
instance regularModuleShift_gradedSMul (n : ℤ) :
    SetLike.GradedSMul 𝒜 (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading (regularModuleGrading 𝒜)) n) := by
  letI : SetLike.GradedSMul (regularModuleGrading 𝒜) (regularModuleGrading 𝒜) :=
    ⟨fun {i j a x} ha hm ↦ SetLike.GradedMul.mul_mem (A := 𝒜) ha hm⟩
  exact ⟨fun {i j a x} ha hm ↦ SetLike.GradedSMul.smul_mem
    (A := regularModuleGrading 𝒜) ha hm⟩

/-- The Serre twist of an arbitrary graded ring is the existing associated sheaf of its
translated regular module. This does not require a chosen absolute twist presentation. -/
def twistOfGradedRing (n : ℤ) : (Proj 𝒜).Modules :=
  sheaf 𝒜 (GradedModule.shiftGrading
    (DirectSum.Decomposition.natToIntGrading (regularModuleGrading 𝒜)) n)

end GradedRing

namespace WithScalars

variable {R : Type v} {A σ : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (ℬ : ℕ → Submodule R A)
variable [∀ n : ℤ, SetLike.GradedSMul 𝒜 (GradedMap.regularShift ℬ n)]
variable (hℬ : ∀ d : ℕ, (ℬ d : Set A) = @SetLike.coe σ A _ (𝒜 d))

/-- The actual section presentation of the specified Serre twist. -/
def sectionEquiv (n : ℤ) (U : (Proj 𝒜).Opens) :
    (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ n)).val.obj (op U) ≃
      sections 𝒜 (GradedMap.regularShift.{u, v} ℬ n) U := Equiv.refl _

/-- The unit fraction has shifted homogeneous degree zero. This is the former proof
field of `oneAtPoint`, exposed as a named proposition for all regular scalar models. -/
theorem oneAtPoint_mem (hℬ : ∀ d : ℕ, (ℬ d : Set A) = @SetLike.coe σ A _ (𝒜 d))
    (x : Proj 𝒜) :
    (1 : LocalizedModule x.asHomogeneousIdeal.toIdeal.primeCompl A) ∈
      localization 𝒜 (GradedMap.regularShift ℬ 0)
        x.asHomogeneousIdeal.toIdeal.primeCompl := sorry

/-- The degree-zero homogeneous fraction1 at a projective point. -/
def oneAtPoint (hℬ : ∀ d : ℕ, (ℬ d : Set A) = @SetLike.coe σ A _ (𝒜 d)) (x : Proj 𝒜) : atPoint 𝒜 (GradedMap.regularShift.{u, v} ℬ 0) x :=
  ⟨1, oneAtPoint_mem 𝒜 ℬ hℬ x⟩

/-- The constant fraction1 is locally represented on positive standard opens. -/
theorem one_locallyRepresentable (U : (Proj 𝒜).Opens) :
    IsLocallyRepresentable 𝒜 (GradedMap.regularShift.{u, v} ℬ 0) U
      (fun x ↦ oneAtPoint 𝒜 ℬ hℬ x.1) := sorry

/-- The degree-zero unit section on an arbitrary open. -/
def one (U : ((Proj 𝒜).Opens)ᵒᵖ) : (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ 0)).val.obj U :=
  (sectionEquiv 𝒜 ℬ 0 U.unop).symm
    ⟨fun x ↦ oneAtPoint 𝒜 ℬ hℬ x.1, one_locallyRepresentable 𝒜 ℬ hℬ U.unop⟩

/-- The product fraction has the sum of the shifted homogeneous degrees. -/
theorem mulAtPoint_mem (hℬ : ∀ d : ℕ, (ℬ d : Set A) = @SetLike.coe σ A _ (𝒜 d))
    (a b : ℤ) (x : Proj 𝒜)
    (s : atPoint 𝒜 (GradedMap.regularShift ℬ a) x)
    (t : atPoint 𝒜 (GradedMap.regularShift ℬ b) x) :
    s.1 * t.1 ∈ localization 𝒜 (GradedMap.regularShift ℬ (a + b))
      x.asHomogeneousIdeal.toIdeal.primeCompl := sorry

/-- Multiply the actual localized fractions in shifted homogeneous degrees. -/
def mulAtPoint (hℬ : ∀ d : ℕ, (ℬ d : Set A) = @SetLike.coe σ A _ (𝒜 d)) (a b : ℤ) (x : Proj 𝒜)
    (s : atPoint 𝒜 (GradedMap.regularShift.{u, v} ℬ a) x)
    (t : atPoint 𝒜 (GradedMap.regularShift.{u, v} ℬ b) x) :
    atPoint 𝒜 (GradedMap.regularShift.{u, v} ℬ (a + b)) x :=
  ⟨s.1 * t.1, mulAtPoint_mem 𝒜 ℬ hℬ a b x s t⟩

/-- Products of local homogeneous fractions are locally represented on intersections. -/
theorem mul_locallyRepresentable (a b : ℤ) (U : (Proj 𝒜).Opens)
    (s : sections 𝒜 (GradedMap.regularShift.{u, v} ℬ a) U)
    (t : sections 𝒜 (GradedMap.regularShift.{u, v} ℬ b) U) :
    IsLocallyRepresentable 𝒜 (GradedMap.regularShift.{u, v} ℬ (a + b)) U
      (fun x ↦ mulAtPoint 𝒜 ℬ hℬ a b x.1 (s.1 x) (t.1 x)) := sorry

/-- The actual sectionwise product, transported only through definitional section presentations. -/
def mulSection (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b : ℤ)
    (s : (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ a)).val.obj U) (t : (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ b)).val.obj U) :
    (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ (a + b))).val.obj U :=
  let s' := sectionEquiv 𝒜 ℬ a U.unop s
  let t' := sectionEquiv 𝒜 ℬ b U.unop t
  (sectionEquiv 𝒜 ℬ (a + b) U.unop).symm
    ⟨fun x ↦ mulAtPoint 𝒜 ℬ hℬ a b x.1 (s'.1 x) (t'.1 x),
      mul_locallyRepresentable 𝒜 ℬ hℬ a b U.unop s' t'⟩

/-- The four bilinearity laws for multiplication of the actual fraction sections. -/
theorem mulSection_bilinear (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b : ℤ) :
    (∀ (x y : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U) (z : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U),
      mulSection 𝒜 ℬ hℬ U a b (x + y) z =
        mulSection 𝒜 ℬ hℬ U a b x z + mulSection 𝒜 ℬ hℬ U a b y z) ∧
    (∀ (r : (Proj 𝒜).sheaf.obj.obj U) (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U) (y : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U),
      mulSection 𝒜 ℬ hℬ U a b (r • x) y = r • mulSection 𝒜 ℬ hℬ U a b x y) ∧
    (∀ (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U) (y z : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U),
      mulSection 𝒜 ℬ hℬ U a b x (y + z) =
        mulSection 𝒜 ℬ hℬ U a b x y + mulSection 𝒜 ℬ hℬ U a b x z) ∧
    (∀ (r : (Proj 𝒜).sheaf.obj.obj U) (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U) (y : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U),
      mulSection 𝒜 ℬ hℬ U a b x (r • y) = r • mulSection 𝒜 ℬ hℬ U a b x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    apply Subtype.ext
    funext p
    apply Subtype.ext
    exact add_mul (x.1 p).1 (y.1 p).1 (z.1 p).1
  · intro r x y
    apply Subtype.ext
    funext p
    apply Subtype.ext
    let q := (Proj.stalkIso 𝒜 p.1).hom.hom
      (((Proj 𝒜).presheaf.germ U.unop p.1 p.2).hom r)
    change (q.val * (x.1 p).1) * (y.1 p).1 =
      q.val * ((x.1 p).1 * (y.1 p).1)
    exact mul_assoc _ _ _
  · intro x y z
    apply Subtype.ext
    funext p
    apply Subtype.ext
    exact mul_add (x.1 p).1 (y.1 p).1 (z.1 p).1
  · intro r x y
    apply Subtype.ext
    funext p
    apply Subtype.ext
    let q := (Proj.stalkIso 𝒜 p.1).hom.hom
      (((Proj 𝒜).presheaf.germ U.unop p.1 p.2).hom r)
    change (x.1 p).1 * (q.val * (y.1 p).1) =
      q.val * ((x.1 p).1 * (y.1 p).1)
    exact mul_left_comm _ _ _

/-- Bilinearization uses the actual localized product. -/
def mul (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b : ℤ) :
    (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ a)).val.obj U →ₗ[(Proj 𝒜).sheaf.obj.obj U]
      (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ b)).val.obj U →ₗ[(Proj 𝒜).sheaf.obj.obj U]
        (sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ (a + b))).val.obj U :=
  LinearMap.mk₂ ((Proj 𝒜).sheaf.obj.obj U) (mulSection 𝒜 ℬ hℬ U a b)
    (mulSection_bilinear 𝒜 ℬ hℬ U a b).1
    (mulSection_bilinear 𝒜 ℬ hℬ U a b).2.1
    (mulSection_bilinear 𝒜 ℬ hℬ U a b).2.2.1
    (mulSection_bilinear 𝒜 ℬ hℬ U a b).2.2.2

/-- Equal underlying fractions give equality of sections after an arithmetic degree
transport. This makes the heterogeneous associativity and unit laws transparent. -/
theorem section_heq_of_val_eq {a b : ℤ} (hab : a = b)
    (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (s : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U)
    (t : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U)
    (hst : ∀ x : U.unop, (s.1 x).1 = (t.1 x).1) : HEq s t := by
  subst b
  apply heq_of_eq
  apply Subtype.ext
  funext x
  apply Subtype.ext
  exact hst x

/-- Restriction, associativity, and unit laws of the explicit homogeneous-fraction
operations. These are the former algebra-structure proof fields, grouped as a named proposition. -/
theorem algebra_laws :
    (∀ {U V : ((Proj 𝒜).Opens)ᵒᵖ} (f : U ⟶ V),
      ((sheaf 𝒜 (GradedMap.regularShift ℬ 0)).val.map f).hom (one 𝒜 ℬ hℬ U) =
        one 𝒜 ℬ hℬ V) ∧
    (∀ {U V : ((Proj 𝒜).Opens)ᵒᵖ} (f : U ⟶ V) (a b : ℤ)
        (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U)
        (y : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U),
      ((sheaf 𝒜 (GradedMap.regularShift ℬ (a + b))).val.map f).hom
          (mul 𝒜 ℬ hℬ U a b x y) =
        mul 𝒜 ℬ hℬ V a b
          (((sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.map f).hom x)
          (((sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.map f).hom y)) ∧
    (∀ (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b c : ℤ)
        (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U)
        (y : (sheaf 𝒜 (GradedMap.regularShift ℬ b)).val.obj U)
        (z : (sheaf 𝒜 (GradedMap.regularShift ℬ c)).val.obj U),
      HEq (mul 𝒜 ℬ hℬ U (a + b) c (mul 𝒜 ℬ hℬ U a b x y) z)
        (mul 𝒜 ℬ hℬ U a (b + c) x (mul 𝒜 ℬ hℬ U b c y z))) ∧
    (∀ (U : ((Proj 𝒜).Opens)ᵒᵖ) (a : ℤ)
        (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U),
      HEq (mul 𝒜 ℬ hℬ U 0 a (one 𝒜 ℬ hℬ U) x) x) ∧
    (∀ (U : ((Proj 𝒜).Opens)ᵒᵖ) (a : ℤ)
        (x : (sheaf 𝒜 (GradedMap.regularShift ℬ a)).val.obj U),
      HEq (mul 𝒜 ℬ hℬ U a 0 x (one 𝒜 ℬ hℬ U)) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U V f
    apply Subtype.ext
    funext x
    rfl
  · intro U V f a b x y
    apply Subtype.ext
    funext p
    rfl
  · intro U a b c x y z
    apply section_heq_of_val_eq 𝒜 ℬ (add_assoc a b c) U
    intro p
    exact mul_assoc (x.1 p).1 (y.1 p).1 (z.1 p).1
  · intro U a x
    apply section_heq_of_val_eq 𝒜 ℬ (zero_add a) U
    intro p
    exact one_mul (x.1 p).1
  · intro U a x
    apply section_heq_of_val_eq 𝒜 ℬ (add_zero a) U
    intro p
    exact mul_one (x.1 p).1

/-- The canonical integral Serre-twist algebra with its actual module objects and operations. -/
def algebra : GradedAlgebraSheaf.{u, u} (Proj 𝒜).sheaf where
  obj := fun n ↦ sheaf 𝒜 (GradedMap.regularShift.{u, v} ℬ n)
  one := one 𝒜 ℬ hℬ
  mul := mul 𝒜 ℬ hℬ
  map_one := (algebra_laws 𝒜 ℬ hℬ).1
  map_mul := (algebra_laws 𝒜 ℬ hℬ).2.1
  mul_assoc := (algebra_laws 𝒜 ℬ hℬ).2.2.1
  one_mul := (algebra_laws 𝒜 ℬ hℬ).2.2.2.1
  mul_one := (algebra_laws 𝒜 ℬ hℬ).2.2.2.2

end WithScalars

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

local instance : ∀ n : ℤ,
    SetLike.GradedSMul 𝒜 (GradedMap.regularShift 𝒜 n) := fun _ ↦ inferInstance

/-- The original submodule-graded interface to the canonical fraction operations. -/
abbrev sectionEquiv (n : ℤ) (U : (Proj 𝒜).Opens) :=
  WithScalars.sectionEquiv 𝒜 𝒜 n U

abbrev oneAtPoint (x : Proj 𝒜) := WithScalars.oneAtPoint 𝒜 𝒜 (fun _ ↦ rfl) x

abbrev one_locallyRepresentable (U : (Proj 𝒜).Opens) :=
  WithScalars.one_locallyRepresentable 𝒜 𝒜 (fun _ ↦ rfl) U

abbrev one (U : ((Proj 𝒜).Opens)ᵒᵖ) := WithScalars.one 𝒜 𝒜 (fun _ ↦ rfl) U

abbrev mulAtPoint (a b : ℤ) (x : Proj 𝒜) :=
  WithScalars.mulAtPoint 𝒜 𝒜 (fun _ ↦ rfl) a b x

abbrev mul_locallyRepresentable (a b : ℤ) (U : (Proj 𝒜).Opens) :=
  WithScalars.mul_locallyRepresentable 𝒜 𝒜 (fun _ ↦ rfl) a b U

abbrev mulSection (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b : ℤ) :=
  WithScalars.mulSection 𝒜 𝒜 (fun _ ↦ rfl) U a b

abbrev mul (U : ((Proj 𝒜).Opens)ᵒᵖ) (a b : ℤ) :=
  WithScalars.mul 𝒜 𝒜 (fun _ ↦ rfl) U a b

/-- The canonical algebra, using the original submodule grading as its regular module. -/
def algebra : GradedAlgebraSheaf.{u, u} (Proj 𝒜).sheaf :=
  WithScalars.algebra 𝒜 𝒜 (fun _ ↦ rfl)

/-- The ordinary multiplication is commutative, since the localized rings are commutative. -/
instance algebra_isCommutative : (algebra 𝒜).IsCommutative where
  mul_comm := by
    intro U a b x y
    apply WithScalars.section_heq_of_val_eq 𝒜 𝒜 (add_comm a b) U
    intro p
    exact mul_comm (x.1 p).1 (y.1 p).1

/-- Every Serre twist is quasi-coherent, with no generation-in-degree-one assumption. -/
theorem algebra_isQuasicoherent : (algebra 𝒜).IsQuasicoherent := sorry

/-- The unit module maps to degree zero by scalar multiplication on the actual section1. -/
def unitHom : SheafOfModules.unit (Proj 𝒜).ringCatSheaf ⟶ twistingSheaf 𝒜 0 where
  val :=
    { app := fun U ↦ by
        let M := (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj U
        let N := (twistingSheaf 𝒜 0).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := fun r ↦ (show (Proj 𝒜).ringCatSheaf.obj.obj U from r) • one 𝒜 U
            map_add' := sorry
            map_smul' := sorry }
      naturality := sorry }

/-- A degree-zero regular-module fraction is the same fraction in the homogeneous ring
localization. This existence proof uses the input's defining membership, not an admitted
surjectivity theorem. -/
theorem exists_zeroLocalization (P : Submonoid A) (s : LocalizedModule P A)
    (hs : ∃ i, ∃ m : 𝒜 i, ∃ t : 𝒜 i, ∃ ht : (t : A) ∈ P,
      s = LocalizedModule.mk (m : A) ⟨(t : A), ht⟩) :
    ∃ t : HomogeneousLocalization 𝒜 P, t.val = s := by
  rcases hs with ⟨i, m, t, ht, hs⟩
  refine ⟨HomogeneousLocalization.mk ⟨i, m, t, ht⟩, ?_⟩
  exact hs.symm

/-- The same localized fraction, now regarded as a homogeneous ring element. The choice is
from the proved representation above; injectivity of `HomogeneousLocalization.val` makes
the resulting element independent of the representative. -/
def zeroLocalization (P : Submonoid A)
    (s : localization 𝒜 (GradedMap.regularShift.{u, v} 𝒜 0) P) :
    HomogeneousLocalization 𝒜 P :=
  Classical.choose (exists_zeroLocalization 𝒜 P s.1 s.2)

/-- The degree-zero comparison preserves the underlying localized fraction. -/
@[simp] theorem zeroLocalization_val (P : Submonoid A)
    (s : localization 𝒜 (GradedMap.regularShift.{u, v} 𝒜 0) P) :
    (zeroLocalization 𝒜 P s).val = s.1 :=
  Classical.choose_spec (exists_zeroLocalization 𝒜 P s.1 s.2)

/-- Regard an actual section of O(0) as the same locally fractional structure-sheaf section. -/
def zeroSection (U : ((Proj 𝒜).Opens)ᵒᵖ) (s : (twistingSheaf 𝒜 0).val.obj U) :
    (Proj 𝒜).ringCatSheaf.obj.obj U :=
  let s' := sectionEquiv 𝒜 0 U.unop s
  ⟨fun x ↦ zeroLocalization 𝒜 x.1.asHomogeneousIdeal.toIdeal.primeCompl (s'.1 x), sorry⟩

/-- The inverse of the degree-zero unit map sends each pointwise fraction to itself. -/
def unitInv : twistingSheaf 𝒜 0 ⟶ SheafOfModules.unit (Proj 𝒜).ringCatSheaf where
  val :=
    { app := fun U ↦ by
        let M := (twistingSheaf 𝒜 0).val.obj U
        let N := (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := zeroSection 𝒜 U
            map_add' := sorry
            map_smul' := sorry }
      naturality := sorry }

/-- Scalar multiplication by the constant fraction one leaves each underlying fraction
unchanged. The stalk action is evaluated using the actual structure-sheaf germ formula. -/
theorem smul_one_val (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (r : (Proj 𝒜).ringCatSheaf.obj.obj U) (x : U.unop) :
    ((r • one 𝒜 U).1 x).1 = (r.1 x).val := by
  change (((Proj.stalkIso 𝒜 x.1).hom.hom
    (((Proj 𝒜).presheaf.germ U.unop x.1 x.2).hom r)) • (oneAtPoint 𝒜 x.1)).1 = _
  calc
    _ = ((r.1 x) • oneAtPoint 𝒜 x.1).1 :=
      congrArg (fun z : HomogeneousLocalization 𝒜 x.1.asHomogeneousIdeal.toIdeal.primeCompl ↦
        (z • oneAtPoint 𝒜 x.1).1) (Proj.stalkIso'_germ 𝒜 U.unop x.1 x.2 r)
    _ = _ := by
      change (r.1 x).val * 1 = _
      exact mul_one _

/-- Scalar multiplication by the constant fraction one, followed by forgetting the
shifted presentation, recovers the original structure-sheaf section. -/
theorem unitHom_unitInv : unitHom 𝒜 ≫ unitInv 𝒜 = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  exact (zeroLocalization_val 𝒜 _ ((r • one 𝒜 U).1 x)).trans
    (smul_one_val 𝒜 U r x)

/-- Forgetting a degree-zero shifted fraction and then multiplying it by the constant
fraction one recovers the original twist section. -/
theorem unitInv_unitHom : unitInv 𝒜 ≫ unitHom 𝒜 = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  apply Subtype.ext
  exact (smul_one_val 𝒜 U (zeroSection 𝒜 U s) x).trans
    (zeroLocalization_val 𝒜 _ (s.1 x))

/-- The degree-zero comparison has the explicitly specified same-fraction inverse.
No inverse is selected from an `IsIso` proposition. -/
def unitIso : SheafOfModules.unit (Proj 𝒜).ringCatSheaf ≅ twistingSheaf 𝒜 0 where
  hom := unitHom 𝒜
  inv := unitInv 𝒜
  hom_inv_id := unitHom_unitInv 𝒜
  inv_hom_id := unitInv_unitHom 𝒜

/-- The forward map of the explicit degree-zero comparison. -/
@[simp] theorem unitIso_hom : (unitIso 𝒜).hom = unitHom 𝒜 := rfl

/-- The inverse map of the explicit degree-zero comparison. -/
@[simp] theorem unitIso_inv : (unitIso 𝒜).inv = unitInv 𝒜 := rfl

/-- The specified degree-zero unit map identifies O with its actual Serre twist O(0). -/
instance unitHom_isIso : IsIso (unitHom 𝒜) := (unitIso 𝒜).isIso_hom

/-- The unit as a morphism from the monoidal tensor unit. -/
def oneHom : (𝟙_ (Proj 𝒜).Modules) ⟶ twistingSheaf 𝒜 0 :=
  (RingedSpace.unitIsoTensorUnit (Proj 𝒜).toRingedSpace).inv ≫ unitHom 𝒜

/-- Multiplication as a morphism from the actual tensor product of the two Serre twists. -/
def mulHom (a b : ℤ) : twistingSheaf 𝒜 a ⊗ twistingSheaf 𝒜 b ⟶ twistingSheaf 𝒜 (a + b) :=
  GradedAlgebraSheaf.mulHom (algebra 𝒜) a b

end AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra

namespace AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra

section GradedRing

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The canonical integral algebra of Serre twists for an arbitrary graded ring. Its
operations are the existing multiplication and unit of homogeneous localized fractions. -/
def algebraOfGradedRing : GradedAlgebraSheaf.{u, u} (Proj 𝒜).sheaf := by
  letI : ∀ n : ℤ, SetLike.GradedSMul 𝒜
      (GradedMap.regularShift (regularModuleGrading 𝒜) n) :=
    fun n ↦ regularModuleShift_gradedSMul 𝒜 n
  exact WithScalars.algebra 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl)

/-- The objects of the canonical graded algebra are the associated translated regular modules. -/
@[simp] theorem algebraOfGradedRing_obj (n : ℤ) :
    (algebraOfGradedRing 𝒜).obj n = twistOfGradedRing 𝒜 n := rfl

/-- A homogeneous element gives the global Serre-twist section represented by `a/1`. -/
def degreeSection (n : ℕ) : 𝒜 n →+ Γ(twistOfGradedRing 𝒜 (n : ℤ), ⊤) where
  toFun := fun a ↦
    degreeZeroToGlobalSections 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading (regularModuleGrading 𝒜)) (n : ℤ))
      ⟨a, by simpa [regularModuleGrading] using a.2⟩
  map_zero' := map_zero _
  map_add' := fun a b ↦
    (degreeZeroToGlobalSections 𝒜
      (GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading (regularModuleGrading 𝒜)) (n : ℤ))).map_add
      ⟨a, by simpa [regularModuleGrading] using a.2⟩
      ⟨b, by simpa [regularModuleGrading] using b.2⟩

/-- Evaluation of the canonical homogeneous section is the fraction with denominator one. -/
@[simp] theorem degreeSection_apply (n : ℕ) (a : 𝒜 n) (x : (⊤ : (Proj 𝒜).Opens)) :
    ((degreeSection 𝒜 n a).1 x).1 =
      LocalizedModule.mk (a : A) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := rfl

/-- A degree-zero regular-module fraction has a homogeneous-localization representative. -/
theorem exists_zeroLocalizationOfGradedRing (P : Submonoid A)
    (s : LocalizedModule P A)
    (hs : ∃ i, ∃ m : regularModuleGrading 𝒜 i, ∃ t : regularModuleGrading 𝒜 i,
      ∃ ht : (t : A) ∈ P,
      s = LocalizedModule.mk (m : A) ⟨(t : A), ht⟩) :
    ∃ t : HomogeneousLocalization 𝒜 P, t.val = s := by
  rcases hs with ⟨i, m, t, ht, hs⟩
  let m' : 𝒜 i := ⟨(m : A), m.2⟩
  let t' : 𝒜 i := ⟨(t : A), t.2⟩
  refine ⟨HomogeneousLocalization.mk ⟨i, m', t', ht⟩, ?_⟩
  exact hs.symm

/-- The canonical same-fraction representative for a degree-zero regular-module section. -/
noncomputable def zeroLocalizationOfGradedRing (P : Submonoid A)
    (s : localization 𝒜 (GradedMap.regularShift (regularModuleGrading 𝒜) 0) P) :
    HomogeneousLocalization 𝒜 P :=
  Classical.choose (exists_zeroLocalizationOfGradedRing 𝒜 P s.1 s.2)

@[simp] theorem zeroLocalizationOfGradedRing_val (P : Submonoid A)
    (s : localization 𝒜 (GradedMap.regularShift (regularModuleGrading 𝒜) 0) P) :
    (zeroLocalizationOfGradedRing 𝒜 P s).val = s.1 :=
  Classical.choose_spec (exists_zeroLocalizationOfGradedRing 𝒜 P s.1 s.2)

/-- Forget the regular-module presentation of a degree-zero section, pointwise. -/
noncomputable def zeroSectionOfGradedRing (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (s : (twistOfGradedRing 𝒜 0).val.obj U) :
    (Proj 𝒜).ringCatSheaf.obj.obj U := by
  letI : ∀ n : ℤ, SetLike.GradedSMul 𝒜
      (GradedMap.regularShift (regularModuleGrading 𝒜) n) :=
    fun n ↦ regularModuleShift_gradedSMul 𝒜 n
  let s' := WithScalars.sectionEquiv 𝒜 (regularModuleGrading 𝒜) 0 U.unop s
  exact ⟨fun x ↦ zeroLocalizationOfGradedRing 𝒜
    x.1.asHomogeneousIdeal.toIdeal.primeCompl (s'.1 x), by sorry⟩

/-- The explicit degree-zero map from the structure sheaf to the regular canonical twist. -/
noncomputable def unitHomOfGradedRing :
    SheafOfModules.unit (Proj 𝒜).ringCatSheaf ⟶ twistOfGradedRing 𝒜 0 where
  val :=
    { app := fun U ↦ by
        letI : ∀ n : ℤ, SetLike.GradedSMul 𝒜
            (GradedMap.regularShift (regularModuleGrading 𝒜) n) :=
          fun n ↦ regularModuleShift_gradedSMul 𝒜 n
        let M := (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj U
        let N := (twistOfGradedRing 𝒜 0).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := fun r ↦ (show (Proj 𝒜).ringCatSheaf.obj.obj U from r) •
              (WithScalars.one 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) U)
            map_add' := by sorry
            map_smul' := by sorry }
      naturality := by sorry }

/-- The explicit same-fraction inverse from the regular canonical twist to the structure sheaf. -/
noncomputable def unitInvOfGradedRing :
    twistOfGradedRing 𝒜 0 ⟶ SheafOfModules.unit (Proj 𝒜).ringCatSheaf where
  val :=
    { app := fun U ↦ by
        letI : ∀ n : ℤ, SetLike.GradedSMul 𝒜
            (GradedMap.regularShift (regularModuleGrading 𝒜) n) :=
          fun n ↦ regularModuleShift_gradedSMul 𝒜 n
        let M := (twistOfGradedRing 𝒜 0).val.obj U
        let N := (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj U
        exact @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
          M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
          { toFun := zeroSectionOfGradedRing 𝒜 U
            map_add' := by sorry
            map_smul' := by sorry }
      naturality := by sorry }

/-- Scalar multiplication by one preserves the underlying localized fraction. -/
theorem smul_oneOfGradedRing_val (U : ((Proj 𝒜).Opens)ᵒᵖ)
    (r : (Proj 𝒜).ringCatSheaf.obj.obj U) (x : U.unop) :
    ((r • WithScalars.one 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) U).1 x).1 =
      (r.1 x).val := by
  change (((Proj.stalkIso 𝒜 x.1).hom.hom
    (((Proj 𝒜).presheaf.germ U.unop x.1 x.2).hom r)) •
      WithScalars.oneAtPoint 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) x.1).1 = _
  calc
    _ = ((r.1 x) • WithScalars.oneAtPoint 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) x.1).1 :=
      congrArg (fun z : HomogeneousLocalization 𝒜 x.1.asHomogeneousIdeal.toIdeal.primeCompl ↦
        (z • WithScalars.oneAtPoint 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) x.1).1)
          (Proj.stalkIso'_germ 𝒜 U.unop x.1 x.2 r)
    _ = _ := by
      change (r.1 x).val * 1 = _
      exact mul_one _

/-- The same-fraction map is a left inverse to the specified unit. -/
theorem unitHomOfGradedRing_unitInv :
    unitHomOfGradedRing 𝒜 ≫ unitInvOfGradedRing 𝒜 = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  exact (zeroLocalizationOfGradedRing_val 𝒜 _
    ((r • WithScalars.one 𝒜 (regularModuleGrading 𝒜) (fun _ ↦ rfl) U).1 x)).trans
      (smul_oneOfGradedRing_val 𝒜 U r x)

/-- The same-fraction map is a right inverse to the specified unit. -/
theorem unitInvOfGradedRing_unitHom :
    unitInvOfGradedRing 𝒜 ≫ unitHomOfGradedRing 𝒜 = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  apply Subtype.ext
  exact (smul_oneOfGradedRing_val 𝒜 U (zeroSectionOfGradedRing 𝒜 U s) x).trans
    (zeroLocalizationOfGradedRing_val 𝒜 _ (s.1 x))

/-- The explicit degree-zero comparison for an arbitrary graded ring. -/
noncomputable def unitIsoOfGradedRing :
    SheafOfModules.unit (Proj 𝒜).ringCatSheaf ≅ twistOfGradedRing 𝒜 0 where
  hom := unitHomOfGradedRing 𝒜
  inv := unitInvOfGradedRing 𝒜
  hom_inv_id := unitHomOfGradedRing_unitInv 𝒜
  inv_hom_id := unitInvOfGradedRing_unitHom 𝒜

/-- The degree-zero unit as a morphism from the monoidal tensor unit. -/
noncomputable def oneHomOfGradedRing :
    (𝟙_ (Proj 𝒜).Modules) ⟶ twistOfGradedRing 𝒜 0 :=
  (RingedSpace.unitIsoTensorUnit (Proj 𝒜).toRingedSpace).inv ≫
    unitHomOfGradedRing 𝒜

/-- The explicit inverse of the tensor-unit map, sending each fraction to itself. -/
noncomputable def zeroLocalHom : twistOfGradedRing 𝒜 0 ⟶ (𝟙_ (Proj 𝒜).Modules) :=
  unitInvOfGradedRing 𝒜 ≫ (RingedSpace.unitIsoTensorUnit (Proj 𝒜).toRingedSpace).hom

/-- The degree-zero isomorphism with the explicit same-fraction forward map. -/
noncomputable def zeroLocalIso : twistOfGradedRing 𝒜 0 ≅ (𝟙_ (Proj 𝒜).Modules) :=
  (unitIsoOfGradedRing 𝒜).symm ≪≫ RingedSpace.unitIsoTensorUnit (Proj 𝒜).toRingedSpace

@[simp] theorem zeroLocalIso_hom : (zeroLocalIso 𝒜).hom = zeroLocalHom 𝒜 := rfl
@[simp] theorem zeroLocalIso_inv : (zeroLocalIso 𝒜).inv = oneHomOfGradedRing 𝒜 := rfl

/-- The canonical multiplication on arbitrary graded-ring twists. -/
noncomputable def mulHomOfGradedRing (a b : ℤ) :
    twistOfGradedRing 𝒜 a ⊗ twistOfGradedRing 𝒜 b ⟶ twistOfGradedRing 𝒜 (a + b) :=
  GradedAlgebraSheaf.mulHom (algebraOfGradedRing 𝒜) a b

/-- The explicit degree-zero map is invertible by the displayed comparison isomorphism. -/
instance unitHomOfGradedRing_isIso : IsIso (unitHomOfGradedRing 𝒜) :=
  (unitIsoOfGradedRing 𝒜).isIso_hom

end GradedRing

/-- For submodule gradings this is definitionally the existing canonical Serre twist. -/
@[simp] theorem twistOfGradedRing_eq_twistingSheaf
    {A : Type u} [CommRing A] (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] (n : ℤ) :
    twistOfGradedRing 𝒜 n = twistingSheaf 𝒜 n := rfl

end AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra
