module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# The quotient by the kernel of a locally surjective ring-sheaf morphism

A morphism of sheaves of commutative rings induces a canonical map from the quotient by its
kernel.  This map is an isomorphism when the original morphism is locally surjective.  Local
surjectivity is essential here: a categorical epimorphism of commutative rings need not be a
surjective ring homomorphism.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.KernelIdeal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {A Q : Sheaf J CommRingCat.{w}}
variable [HasWeakSheafify J CommRingCat.{w}]

/-- The canonical map `A / ker π ⟶ Q` induced by a morphism of ring sheaves `π : A ⟶ Q`. -/
@[stacks 0B8S "quotient comparison for a square-zero extension"]
noncomputable abbrev quotientComparison (π : A ⟶ Q) :
    IdealSheaf.Quotient.sheaf (subobject π) ⟶ Q :=
  IdealSheaf.Quotient.lift (subobject π) π le_rfl

/-- The quotient projection followed by `quotientComparison π` is `π`. -/
@[reassoc, simp, stacks 0B8S "quotient comparison factorization"]
theorem projection_comp_quotientComparison (π : A ⟶ Q) :
    IdealSheaf.Quotient.projection (subobject π) ≫ quotientComparison π = π :=
  IdealSheaf.Quotient.projection_comp_lift (subobject π) π le_rfl

/-- `quotientComparison π` is the unique map from `A / ker π` whose composite with the
quotient projection is `π`. -/
@[stacks 0B8S "uniqueness of the quotient comparison"]
theorem quotientComparison_unique (π : A ⟶ Q)
    (f : IdealSheaf.Quotient.sheaf (subobject π) ⟶ Q)
    (hf : IdealSheaf.Quotient.projection (subobject π) ≫ f = π) :
    f = quotientComparison π :=
  IdealSheaf.Quotient.lift_unique (subobject π) π le_rfl f hf

section LocalComparison

/-- Quotienting by the kernel makes the induced comparison locally injective. -/
@[stacks 0B8S "local injectivity of the quotient comparison"]
instance quotientComparison_isLocallyInjective (π : A ⟶ Q)
    [hW : J.WEqualsLocallyBijective CommRingCat.{w}] :
    Sheaf.IsLocallyInjective (quotientComparison π) := by
  let g := IdealSheaf.Quotient.presheafLift (subobject π) π le_rfl
  have hg : Presheaf.IsLocallyInjective J g := by
    apply Presheaf.isLocallyInjective_of_injective
    intro U
    change Function.Injective (Ideal.Quotient.lift _ (π.hom.app U).hom _)
    apply RingHom.lift_injective_of_ker_le_ideal
    exact le_of_eq (sections_eq_sectionIdeal π U).symm
  change Presheaf.IsLocallyInjective J
    (sheafifyLift J g Q.property)
  apply (Presheaf.comp_isLocallyInjective_iff J (toSheafify J _)
    (sheafifyLift J g Q.property)).mp
  rw [toSheafify_sheafifyLift]
  exact hg

/-- A locally surjective morphism induces a locally surjective quotient comparison. -/
@[stacks 0B8S "local surjectivity of the quotient comparison"]
instance quotientComparison_isLocallySurjective (π : A ⟶ Q)
    [Sheaf.IsLocallySurjective π] :
    Sheaf.IsLocallySurjective (quotientComparison π) := by
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (congrArg (fun f : A ⟶ Q => f.hom) (projection_comp_quotientComparison π))

/-- The underlying type-valued quotient comparison, retaining the original map on sections. -/
abbrev quotientComparisonTypes (π : A ⟶ Q) :=
  ((sheafCompose J (CategoryTheory.forget CommRingCat.{w})).map (quotientComparison π)).hom

/-- The actual quotient sheaf, with its ring structure forgotten to a type sheaf. -/
abbrev quotientTypeSheaf (π : A ⟶ Q) :=
  (sheafCompose J (CategoryTheory.forget CommRingCat.{w})).obj
    (IdealSheaf.Quotient.sheaf (subobject π))

/-- Local injectivity remains true after forgetting the quotient comparison's ring structure. -/
instance quotientComparisonTypes_isLocallyInjective (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] :
    Presheaf.IsLocallyInjective J (quotientComparisonTypes π) := by
  letI := quotientComparison_isLocallyInjective π
  infer_instance

/-- Local lifts to the quotient remain available after forgetting ring structure. -/
instance quotientComparisonTypes_isLocallySurjective (π : A ⟶ Q)
    [Sheaf.IsLocallySurjective π] :
    Presheaf.IsLocallySurjective J (quotientComparisonTypes π) := by
  letI := quotientComparison_isLocallySurjective π
  infer_instance

/-- The canonical comparison is invertible. Its inverse is uniquely determined by
`quotientComparison π`; no family of quotient lifts is selected here. -/
@[stacks 0B8S "first isomorphism theorem for a locally surjective ring-sheaf morphism"]
instance quotientComparison_isIso (π : A ⟶ Q)
    [hW : J.WEqualsLocallyBijective CommRingCat.{w}]
    [Sheaf.IsLocallySurjective π] : IsIso (quotientComparison π) := by
  exact (Sheaf.isLocallyBijective_iff_isIso (quotientComparison π)).mp
    ⟨inferInstance, inferInstance⟩

/-- The inverse of the specified canonical comparison, evaluated on a section.
The only inverse choice is the unique inverse of `quotientComparison π`.
Both local bijectivity certificates above are proved independently of this inverse. -/
def quotientInverseSection (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (U : Cᵒᵖ) (q : Q.obj.obj U) : (IdealSheaf.Quotient.sheaf (subobject π)).obj.obj U :=
  (inv (quotientComparison π)).hom.app U q

/-- The component ring homomorphism of the unique inverse comparison. -/
def quotientInverseApp (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (U : Cᵒᵖ) : Q.obj.obj U ⟶ (IdealSheaf.Quotient.sheaf (subobject π)).obj.obj U :=
  (inv (quotientComparison π)).hom.app U

/-- The unique inverse of the canonical quotient comparison. -/
def quotientComparisonInv (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π] :
    Q ⟶ IdealSheaf.Quotient.sheaf (subobject π) :=
  inv (quotientComparison π)

/-- The canonical quotient comparison and its unique inverse. -/
@[stacks 0B8S "actual quotient comparison isomorphism"]
def quotientComparisonIso (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π] :
    IdealSheaf.Quotient.sheaf (subobject π) ≅ Q :=
  asIso (quotientComparison π)

/-- The quotient comparison upgraded to an isomorphism using a caller-supplied invertibility
certificate. The inverse is uniquely determined by this canonical forward map. -/
@[stacks 0B8S "quotient comparison isomorphism"]
noncomputable def quotientIso (π : A ⟶ Q)
    (h : IsIso (quotientComparison π)) :
    IdealSheaf.Quotient.sheaf (subobject π) ≅ Q :=
  @asIso _ _ _ _ (quotientComparison π) h

/-- The forward map of `quotientIso π h` is the canonical quotient comparison. -/
@[simp, stacks 0B8S "quotient comparison isomorphism forward map"]
theorem quotientIso_hom (π : A ⟶ Q) (h : IsIso (quotientComparison π)) :
    (quotientIso π h).hom = quotientComparison π := rfl

/-- Under local surjectivity, every invertibility certificate has the same unique
inverse. This also specifies the value selected by the generic certificate interface. -/
@[simp]
theorem quotientIso_inv (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (h : IsIso (quotientComparison π)) :
    (quotientIso π h).inv = quotientComparisonInv π := rfl

/-- The quotient comparison isomorphism is independent of the chosen invertibility certificate. -/
@[stacks 0B8S "quotient comparison isomorphism proof independence"]
theorem quotientIso_eq (π : A ⟶ Q) (h₁ h₂ : IsIso (quotientComparison π)) :
    quotientIso π h₁ = quotientIso π h₂ := rfl

/-- The quotient comparison viewed as an isomorphism of the underlying `RingCat`-valued sheaves. -/
@[stacks 0B8S "underlying ring-sheaf quotient comparison isomorphism"]
noncomputable abbrev quotientRingIso (π : A ⟶ Q)
    (h : IsIso (quotientComparison π)) :
    ringSheaf J (IdealSheaf.Quotient.sheaf (subobject π)) ≅ ringSheaf J Q :=
  (sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).mapIso (quotientIso π h)

/-- The scalar-transport inverse acts on sections by the unique inverse comparison. -/
@[simp]
theorem quotientRingIso_inv_app (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (h : IsIso (quotientComparison π)) (U : Cᵒᵖ) (q : Q.obj.obj U) :
    (quotientRingIso π h).inv.hom.app U q = quotientInverseSection π U q := rfl

/-- Applying the canonical quotient comparison after its inverse recovers a section. -/
@[simp]
theorem quotientComparison_inverseSection (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (U : Cᵒᵖ) (q : Q.obj.obj U) :
    (quotientComparison π).hom.app U (quotientInverseSection π U q) = q := by
  exact congrArg (fun f : Q ⟶ Q => f.hom.app U q) (IsIso.inv_hom_id (quotientComparison π))

/-- The inverse comparison recovers every section of the quotient sheaf. -/
@[simp]
theorem quotientInverseSection_comparison (π : A ⟶ Q)
    [J.WEqualsLocallyBijective CommRingCat.{w}] [Sheaf.IsLocallySurjective π]
    (U : Cᵒᵖ) (q : (IdealSheaf.Quotient.sheaf (subobject π)).obj.obj U) :
    quotientInverseSection π U ((quotientComparison π).hom.app U q) = q := by
  exact congrArg (fun f : IdealSheaf.Quotient.sheaf (subobject π) ⟶
      IdealSheaf.Quotient.sheaf (subobject π) => f.hom.app U q) (IsIso.hom_inv_id (quotientComparison π))

end LocalComparison

end SheafOfModules.RingedSite.KernelIdeal
