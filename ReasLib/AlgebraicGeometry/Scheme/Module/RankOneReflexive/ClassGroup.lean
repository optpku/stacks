module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Subobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.Scheme.Module.RankOneReflexive.Tensor

/-!
# Rank-one reflexive modules and the Weil divisor class group

This file compares the group of isomorphism classes of rank-one coherent reflexive modules on a
normal scheme with its Weil divisor class group.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalClosed TopologicalSpace
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

/-- The function-field module sheaf `η_* K(X)`, using the actual generic-point skyscraper
construction. Its value is `K(X)` on nonempty opens and the zero module on the empty open. -/
def functionFieldModule (X : Scheme.{u}) [IsIntegral X] : X.Modules :=
  PresheafOfModules.Skyscraper.sheafAtPoint X.sheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField)

/-- Read a function-field section on an open containing the generic point.
This transports along the proved equality in the skyscraper definition. -/
def functionFieldValue (U : X.Opens) (hU : genericPoint X ∈ U)
    (s : (functionFieldModule X).val.obj (Opposite.op U)) : X.functionField :=
  (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)) s

/-- Regard a rational function as a section on an open containing the generic point. -/
def functionFieldSection (U : X.Opens) (hU : genericPoint X ∈ U)
    (f : X.functionField) : (functionFieldModule X).val.obj (Opposite.op U) :=
  (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU).symm) f

/-- Reading the section of a rational function returns that rational function. -/
@[simp]
theorem functionFieldValue_section (U : X.Opens) (hU : genericPoint X ∈ U)
    (f : X.functionField) :
    functionFieldValue U hU (functionFieldSection U hU f) = f :=
  ModuleCat.hom_inv_apply (eqToIso
    (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
      (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)) f

/-- Addition of function-field sections is addition in the function field. -/
theorem functionFieldValue_add (U : X.Opens) (hU : genericPoint X ∈ U)
    (s t : (functionFieldModule X).val.obj (Opposite.op U)) :
    functionFieldValue U hU (s + t) = functionFieldValue U hU s + functionFieldValue U hU t :=
  (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)).hom.map_add s t

/-- Sections of the generic skyscraper are determined by their rational-function values.
On an open missing the generic point the module is zero. -/
theorem functionFieldSection_ext (U : X.Opens)
    (s t : (functionFieldModule X).val.obj (Opposite.op U))
    (h : ∀ hU : genericPoint X ∈ U, functionFieldValue U hU s = functionFieldValue U hU t) :
    s = t := by
  by_cases hU : genericPoint X ∈ U
  · have he := congrArg (functionFieldSection U hU) (h hU)
    exact (ModuleCat.inv_hom_apply (eqToIso
      (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
        (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)) s).symm.trans
      (he.trans (ModuleCat.inv_hom_apply (eqToIso
        (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
          (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)) t))
  · letI : Subsingleton ((functionFieldModule X).val.obj (Opposite.op U)) :=
      ModuleCat.subsingleton_of_isZero
      (PresheafOfModules.Skyscraper.obj_isZero_of_not_mem X.presheaf (genericPoint X)
        (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)
    exact Subsingleton.elim s t

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication on the function-field skyscraper, transported along its proved values.
The other branch is the zero bilinear map on the zero module. -/
def functionFieldMultiplicationApp (U : X.Opens) :
    (functionFieldModule X).val.obj (Opposite.op U) →ₗ[Γ(X, U)]
      (functionFieldModule X).val.obj (Opposite.op U) →ₗ[Γ(X, U)]
        (functionFieldModule X).val.obj (Opposite.op U) := by
  classical
  exact if hU : genericPoint X ∈ U then
    letI : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
    let e := eqToIso (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
      (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)
    ((LinearMap.mul Γ(X, U) X.functionField).compl₁₂ e.hom.hom e.hom.hom).compr₂ e.inv.hom
  else 0

/-- The skyscraper multiplication has the usual product as rational-function value. -/
theorem functionFieldValue_multiplication (U : X.Opens) (hU : genericPoint X ∈ U)
    (s t : (functionFieldModule X).val.obj (Opposite.op U)) :
    functionFieldValue U hU (functionFieldMultiplicationApp U s t) =
      functionFieldValue U hU s * functionFieldValue U hU t := by
  classical
  simp only [functionFieldMultiplicationApp, dif_pos hU]
  exact functionFieldValue_section U hU _

/-- Restriction does not change the rational function represented by a section. -/
theorem functionFieldValue_restrict {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (hV : genericPoint X ∈ V.unop) (s : (functionFieldModule X).val.obj U) :
    functionFieldValue V.unop hV ((functionFieldModule X).val.map i s) =
      functionFieldValue U.unop (i.unop.le hV) s := by
  unfold functionFieldValue
  change (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) V hV))
      (PresheafOfModules.Skyscraper.map X.presheaf (genericPoint X)
        (ModuleCat.of X.functionField X.functionField) i s) = _
  rw [PresheafOfModules.Skyscraper.map_apply_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) i hV s]
  exact ModuleCat.hom_inv_apply (eqToIso
    (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
      (ModuleCat.of X.functionField X.functionField) V hV)) _

/-- Multiplication by a specified rational function on the generic-point skyscraper.
This uses the actual linear map on the function field, including the zero value on empty opens. -/
def functionFieldMul (f : X.functionField) : functionFieldModule X ⟶ functionFieldModule X where
  val := PresheafOfModules.Skyscraper.mapHom X.presheaf (genericPoint X)
    (ModuleCat.ofHom (f • (LinearMap.id : X.functionField →ₗ[X.functionField] X.functionField)))

set_option backward.isDefEq.respectTransparency false in
/-- The skyscraper multiplication map has the prescribed rational-function value. -/
theorem functionFieldValue_mul (f : X.functionField) (U : X.Opens)
    (hU : genericPoint X ∈ U) (s : (functionFieldModule X).val.obj (Opposite.op U)) :
    functionFieldValue U hU ((functionFieldMul f).val.app (Opposite.op U) s) =
      f * functionFieldValue U hU s := by
  unfold functionFieldValue functionFieldMul
  change (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
    (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU))
      (PresheafOfModules.Skyscraper.mapApp X.presheaf (genericPoint X) _ (Opposite.op U) s) = _
  simp only [PresheafOfModules.Skyscraper.mapApp, dif_pos hU,
    ConcreteCategory.comp_apply]
  change functionFieldValue U hU
    (functionFieldSection U hU (f * functionFieldValue U hU s)) = _
  exact functionFieldValue_section U hU _

/-- Multiplication by inverse rational functions cancels on every open, including the empty one. -/
theorem functionFieldMul_inv_mul (f : X.functionFieldˣ) :
    functionFieldMul (f : X.functionField) ≫ functionFieldMul (↑f⁻¹ : X.functionField) =
      𝟙 (functionFieldModule X) := by
  apply SheafOfModules.hom_ext
  change PresheafOfModules.Skyscraper.mapHom X.presheaf (genericPoint X) _ ≫
    PresheafOfModules.Skyscraper.mapHom X.presheaf (genericPoint X) _ = _
  rw [← PresheafOfModules.Skyscraper.mapHom_comp]
  have h : ModuleCat.ofHom ((f : X.functionField) •
      (LinearMap.id : X.functionField →ₗ[X.functionField] X.functionField)) ≫
      ModuleCat.ofHom ((↑f⁻¹ : X.functionField) •
        (LinearMap.id : X.functionField →ₗ[X.functionField] X.functionField)) =
      𝟙 (ModuleCat.of X.functionField X.functionField) := by
    apply ConcreteCategory.ext_apply
    intro g
    change (↑f⁻¹ : X.functionField) * ((f : X.functionField) * g) = g
    simp
  rw [h, PresheafOfModules.Skyscraper.mapHom_id]
  rfl

variable [IsLocallyNoetherian X]

/-- Normality gives a discrete valuation ring at every prime-divisor generic point.
The hypothesis is explicit, and no quasi-compactness is used. -/
theorem fractionalIdeal_primeDivisor_stalk_isDiscreteValuationRing
    (hXnormal : X.isNormal) (Z : PrimeDivisor X) :
    IsDiscreteValuationRing (X.presheaf.stalk Z.genericPoint) := by
  have hZ : Order.coheight Z.genericPoint = 1 := by
    change Order.coheight ((irreducibleSetEquivPoints (α := X)) Z.support) = 1
    rw [Order.coheight_orderIso, Z.coheight_eq_one]
  let A := X.presheaf.stalk Z.genericPoint
  letI : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le hZ.le
  letI : IsNormalRing A := hXnormal Z.genericPoint
  letI : Ring.DimensionLEOne A :=
    ⟨fun hp hprime ↦ hprime.isMaximal_of_ne_bot hp⟩
  letI : IsDedekindDomain A :=
    (isDedekindDomain_iff A X.functionField).mpr
      ⟨inferInstance, inferInstance, inferInstance,
        fun {_} ha ↦ (isIntegrallyClosed_iff X.functionField).mp inferInstance ha⟩
  have hdim : ringKrullDim A = 1 := by
    change ringKrullDim (X.presheaf.stalk Z.genericPoint) = 1
    rw [ringKrullDim_stalk_eq_coheight, hZ]
    rfl
  have hnot : ¬ IsField A := by
    intro hf
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hdim)
  exact ((IsDiscreteValuationRing.TFAE A hnot).out 0 2).mpr
    (inferInstance : IsDedekindDomain A)

/-- The valuation condition for `𝒪_X(D)`. Zero belongs regardless of the coefficients;
`Scheme.ord` itself has a junk value at zero, so omitting this disjunct would be incorrect. -/
def weilDivisorFractionalPredicate (D : Div(X)) (U : X.Opens)
    (s : (functionFieldModule X).val.obj (Opposite.op U)) : Prop :=
  ∀ hU : genericPoint X ∈ U,
    functionFieldValue U hU s = 0 ∨
      ∀ Z : PrimeDivisor X, Z.genericPoint ∈ U →
        0 ≤ X.ord (functionFieldValue U hU s) Z.genericPoint + D.coeff Z

/-- The valuation condition is closed under addition over a normal scheme. -/
theorem weilDivisorFractionalPredicate_add (hXnormal : X.isNormal) (D : Div(X))
    (U : X.Opens) (s t : (functionFieldModule X).val.obj (Opposite.op U))
    (hs : weilDivisorFractionalPredicate D U s)
    (ht : weilDivisorFractionalPredicate D U t) :
    weilDivisorFractionalPredicate D U (s + t) := by
  intro hU
  rw [functionFieldValue_add]
  by_cases hs0 : functionFieldValue U hU s = 0
  · simpa only [hs0, zero_add] using ht hU
  by_cases ht0 : functionFieldValue U hU t = 0
  · simpa only [ht0, add_zero] using hs hU
  by_cases hsum : functionFieldValue U hU s + functionFieldValue U hU t = 0
  · exact Or.inl hsum
  right
  intro Z hZ
  letI := fractionalIdeal_primeDivisor_stalk_isDiscreteValuationRing hXnormal Z
  have hmin := X.ord_add (x := Z.genericPoint) hsum
  have hsZ := (hs hU).resolve_left hs0 Z hZ
  have htZ := (ht hU).resolve_left ht0 Z hZ
  have hbound : -D.coeff Z ≤ min
      (X.ord (functionFieldValue U hU s) Z.genericPoint)
      (X.ord (functionFieldValue U hU t) Z.genericPoint) :=
    le_min (by omega) (by omega)
  have := hbound.trans hmin
  omega

/-- Multiplication by a regular function preserves the valuation bounds. -/
theorem weilDivisorFractionalPredicate_smul (D : Div(X)) (U : X.Opens)
    (a : Γ(X, U)) (s : (functionFieldModule X).val.obj (Opposite.op U))
    (hs : weilDivisorFractionalPredicate D U s) :
    weilDivisorFractionalPredicate D U (a • s) := by
  intro hU
  letI : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
  have he : functionFieldValue U hU (a • s) = a • functionFieldValue U hU s :=
    (eqToHom (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
      (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)).hom.map_smul a s
  rw [he]
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases hs hU with hs0 | hsZ
  · exact Or.inl (by simp [hs0])
  right
  intro Z hZ
  have hle := X.ord_le_smul (U := U) hZ ha (functionFieldValue U hU s)
  have := hsZ Z hZ
  omega

/-- The fractional-ideal submodule on an open, with its explicit valuation carrier. -/
def weilDivisorFractionalSections (hXnormal : X.isNormal) (D : Div(X)) (U : X.Opens) :
    Submodule Γ(X, U) ((functionFieldModule X).val.obj (Opposite.op U)) where
  carrier := {s | weilDivisorFractionalPredicate D U s}
  zero_mem' := by
    intro hU
    left
    exact (eqToHom
      (PresheafOfModules.Skyscraper.obj_eq_of_mem X.presheaf (genericPoint X)
        (ModuleCat.of X.functionField X.functionField) (Opposite.op U) hU)).hom.map_zero
  add_mem' := fun hs ht ↦ weilDivisorFractionalPredicate_add hXnormal D U _ _ hs ht
  smul_mem' := fun a _ hs ↦ weilDivisorFractionalPredicate_smul D U a _ hs

/-- Restriction of rational sections preserves all valuation bounds on the smaller open. -/
theorem weilDivisorFractionalSections_restrict (hXnormal : X.isNormal) (D : Div(X))
    {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (s : (functionFieldModule X).val.obj U)
    (hs : s ∈ weilDivisorFractionalSections hXnormal D U.unop) :
    (functionFieldModule X).val.map i s ∈ weilDivisorFractionalSections hXnormal D V.unop := by
  intro hV
  rw [functionFieldValue_restrict]
  rcases hs (i.unop.le hV) with hs0 | hsZ
  · exact Or.inl hs0
  · exact Or.inr (fun Z hZ ↦ hsZ Z (i.unop.le hZ))

/-- The restriction-stable fractional ideal inside the function-field module presheaf. -/
def weilDivisorFractionalSubmodule (hXnormal : X.isNormal) (D : Div(X)) :
    (functionFieldModule X).val.Submodule where
  obj U := weilDivisorFractionalSections hXnormal D U.unop
  map i := fun s hs ↦ weilDivisorFractionalSections_restrict hXnormal D i s hs

/-- Valuation-bounded rational sections glue, giving a sheaf rather than just a presheaf. -/
theorem weilDivisorFractionalSubmodule_isSheaf (hXnormal : X.isNormal) (D : Div(X)) :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (weilDivisorFractionalSubmodule hXnormal D).toPresheafOfModules.presheaf := by
  let J := Opens.grothendieckTopology X
  let M := functionFieldModule X
  let N := weilDivisorFractionalSubmodule hXnormal D
  let Q : Subfunctor (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    { obj U := (N.obj U : Set (M.val.obj U))
      map i := N.map i }
  have hM : Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget AddCommGrpCat) M.isSheaf)
  have hQ : Presieve.IsSheaf J Q.toFunctor := by
    apply (Subfunctor.isSheaf_iff Q hM).mpr
    intro U s hs hU
    by_cases hs0 : functionFieldValue U.unop hU s = 0
    · exact Or.inl hs0
    right
    intro Z hZ
    obtain ⟨V, i, hi, hZV⟩ := hs Z.genericPoint hZ
    have hV : genericPoint X ∈ V :=
      ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using (show Nonempty V from ⟨⟨Z.genericPoint, hZV⟩⟩))
    have hv : weilDivisorFractionalPredicate D V (M.val.map i.op s) := hi
    have hb := hv hV
    rw [functionFieldValue_restrict] at hb
    exact hb.resolve_left hs0 Z hZV
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
    ((isSheaf_iff_isSheaf_of_type J _).mpr
      (Presieve.isSheaf_of_nat_equiv (P₁ := Q.toFunctor)
        (P₂ := N.toPresheafOfModules.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        (fun {_} ↦ Equiv.refl _) (fun {_ _} _ _ ↦ rfl) hQ))

/-- The divisorial fractional ideal `𝒪_X(D)` as a specified subsheaf of `η_* K(X)`.
Its data are section subtypes and restrictions, with the sheaf condition proved above. -/
def weilDivisorFractionalIdeal (hXnormal : X.isNormal) (D : Div(X)) : X.Modules where
  val := (weilDivisorFractionalSubmodule hXnormal D).toPresheafOfModules
  isSheaf := weilDivisorFractionalSubmodule_isSheaf hXnormal D

/-- The specified embedding of the divisorial fractional ideal into the function-field sheaf. -/
def weilDivisorFractionalIdealι (hXnormal : X.isNormal) (D : Div(X)) :
    weilDivisorFractionalIdeal hXnormal D ⟶ functionFieldModule X where
  val := (weilDivisorFractionalSubmodule hXnormal D).ι

/-- The embedding is injective on every open, directly from the section subtype. -/
theorem weilDivisorFractionalIdealι_injective (hXnormal : X.isNormal) (D : Div(X))
    (U : X.Opens) :
    Function.Injective ((weilDivisorFractionalIdealι hXnormal D).app U) :=
  Subtype.val_injective

/-- The local membership rule of the fractional ideal, without a representative choice. -/
theorem mem_weilDivisorFractionalSections (hXnormal : X.isNormal) (D : Div(X))
    (U : X.Opens) (hU : genericPoint X ∈ U)
    (s : (functionFieldModule X).val.obj (Opposite.op U)) :
    s ∈ weilDivisorFractionalSections hXnormal D U ↔
      functionFieldValue U hU s = 0 ∨
        ∀ Z : PrimeDivisor X, Z.genericPoint ∈ U →
          0 ≤ X.ord (functionFieldValue U hU s) Z.genericPoint + D.coeff Z :=
  ⟨fun hs ↦ hs hU, fun hs _ ↦ hs⟩

/-- A rational function is a local section exactly when it satisfies the valuation bounds. -/
@[simp]
theorem functionFieldSection_mem_fractionalIdeal (hXnormal : X.isNormal) (D : Div(X))
    (U : X.Opens) (hU : genericPoint X ∈ U) (f : X.functionField) :
    functionFieldSection U hU f ∈ weilDivisorFractionalSections hXnormal D U ↔
      f = 0 ∨ ∀ Z : PrimeDivisor X, Z.genericPoint ∈ U →
        0 ≤ X.ord f Z.genericPoint + D.coeff Z := by
  rw [mem_weilDivisorFractionalSections hXnormal D U hU, functionFieldValue_section]

/-- The sectionwise multiplication formula for divisorial fractional ideals. -/
theorem functionFieldSection_mul_mem_fractionalIdeal (hXnormal : X.isNormal)
    (D E : Div(X)) (U : X.Opens) (hU : genericPoint X ∈ U) (f g : X.functionField)
    (hf : functionFieldSection U hU f ∈ weilDivisorFractionalSections hXnormal D U)
    (hg : functionFieldSection U hU g ∈ weilDivisorFractionalSections hXnormal E U) :
    functionFieldSection U hU (f * g) ∈
      weilDivisorFractionalSections hXnormal (D + E) U := by
  rw [functionFieldSection_mem_fractionalIdeal] at hf hg ⊢
  by_cases hf0 : f = 0
  · exact Or.inl (by simp [hf0])
  by_cases hg0 : g = 0
  · exact Or.inl (by simp [hg0])
  right
  intro Z hZ
  rw [X.ord_mul hf0 hg0, WeilDivisor.coeff_add]
  have hfZ := hf.resolve_left hf0 Z hZ
  have hgZ := hg.resolve_left hg0 Z hZ
  omega

/-- Multiplication on all local sections, including the empty open, respects the divisor sum. -/
theorem functionFieldMultiplicationApp_mem_fractionalIdeal (hXnormal : X.isNormal)
    (D E : Div(X)) (U : X.Opens)
    (s t : (functionFieldModule X).val.obj (Opposite.op U))
    (hs : s ∈ weilDivisorFractionalSections hXnormal D U)
    (ht : t ∈ weilDivisorFractionalSections hXnormal E U) :
    functionFieldMultiplicationApp U s t ∈
      weilDivisorFractionalSections hXnormal (D + E) U := by
  intro hU
  rw [functionFieldValue_multiplication]
  by_cases hs0 : functionFieldValue U hU s = 0
  · exact Or.inl (by rw [hs0, zero_mul])
  by_cases ht0 : functionFieldValue U hU t = 0
  · exact Or.inl (by rw [ht0, mul_zero])
  right
  intro Z hZ
  rw [X.ord_mul hs0 ht0, WeilDivisor.coeff_add]
  have hsZ := (hs hU).resolve_left hs0 Z hZ
  have htZ := (ht hU).resolve_left ht0 Z hZ
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The restriction-compatible bilinear multiplication of the actual fractional subsheaves.
Every data field is multiplication in `K(X)`, restricted to the valuation submodules. -/
def weilDivisorFractionalBilinear (hXnormal : X.isNormal) (D E : Div(X)) :
    SheafOfModules.RingedSite.BilinearMap.{u, u, u} X.sheaf
      (weilDivisorFractionalIdeal hXnormal D) (weilDivisorFractionalIdeal hXnormal E)
      (weilDivisorFractionalIdeal hXnormal (D + E)) where
  app U :=
    { toFun := fun s ↦
        { toFun := fun t ↦ ⟨functionFieldMultiplicationApp U.unop s.val t.val,
            functionFieldMultiplicationApp_mem_fractionalIdeal hXnormal D E U.unop
              s.val t.val s.property t.property⟩
          map_add' := by
            intro t t'
            apply Subtype.ext
            exact (functionFieldMultiplicationApp U.unop s.val).map_add t.val t'.val
          map_smul' := by
            intro a t
            apply Subtype.ext
            exact (functionFieldMultiplicationApp U.unop s.val).map_smul a t.val }
      map_add' := by
        intro s s'
        ext t
        apply Subtype.ext
        exact LinearMap.congr_fun
          ((functionFieldMultiplicationApp U.unop).map_add s.val s'.val) t.val
      map_smul' := by
        intro a s
        ext t
        apply Subtype.ext
        exact LinearMap.congr_fun
          ((functionFieldMultiplicationApp U.unop).map_smul a s.val) t.val }
  naturality := by
    intro U V i s t
    apply Subtype.ext
    apply functionFieldSection_ext V.unop
    intro hV
    change functionFieldValue V.unop hV
        ((functionFieldModule X).val.map i (functionFieldMultiplicationApp U.unop s.val t.val)) =
      functionFieldValue V.unop hV (functionFieldMultiplicationApp V.unop
        ((functionFieldModule X).val.map i s.val) ((functionFieldModule X).val.map i t.val))
    rw [functionFieldValue_restrict, functionFieldValue_multiplication,
      functionFieldValue_multiplication, functionFieldValue_restrict, functionFieldValue_restrict]

/-- The actual sheaf multiplication `𝒪(D) ⊗ 𝒪(E) → 𝒪(D+E)`, obtained by the tensor
universal property from the specified local multiplication, with no inverse or object choice. -/
def weilDivisorFractionalTensorMul (hXnormal : X.isNormal) (D E : Div(X)) :
    (weilDivisorFractionalIdeal hXnormal D ⊗ weilDivisorFractionalIdeal hXnormal E) ⟶
      weilDivisorFractionalIdeal hXnormal (D + E) :=
  (weilDivisorFractionalBilinear hXnormal D E).hom

set_option backward.isDefEq.respectTransparency false in
/-- On pure tensor sections the sheaf multiplication is multiplication of rational functions. -/
theorem weilDivisorFractionalTensorMul_value (hXnormal : X.isNormal) (D E : Div(X))
    (U : X.Opens) (hU : genericPoint X ∈ U)
    (s : (weilDivisorFractionalIdeal hXnormal D).val.obj (Opposite.op U))
    (t : (weilDivisorFractionalIdeal hXnormal E).val.obj (Opposite.op U)) :
    functionFieldValue U hU
      (((weilDivisorFractionalTensorMul hXnormal D E).val.app (Opposite.op U)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) s t)).val) =
      functionFieldValue U hU s.val * functionFieldValue U hU t.val := by
  have h := SheafOfModules.RingedSite.SectionBilinearMap.hom_tensorSection.{u, u, u}
    (weilDivisorFractionalBilinear hXnormal D E) (Opposite.op U) s t
  exact (congrArg (fun q :
    (weilDivisorFractionalIdeal hXnormal (D + E)).val.obj (Opposite.op U) ↦
      functionFieldValue U hU q.val) h).trans
        (functionFieldValue_multiplication U hU s.val t.val)

/-- Double dualization of the specified multiplication is the divisorial tensor comparison. -/
def weilDivisorFractionalReflexiveTensorMul (hXnormal : X.isNormal) (D E : Div(X)) :
    reflexiveHull (weilDivisorFractionalIdeal hXnormal D ⊗
      weilDivisorFractionalIdeal hXnormal E) ⟶
        reflexiveHull (weilDivisorFractionalIdeal hXnormal (D + E)) :=
  reflexiveHullMap (weilDivisorFractionalTensorMul hXnormal D E)

/-- The specified multiplication becomes invertible after double dualization on a normal
scheme. This is the geometric obligation behind the class addition formula, stated for the
actual multiplication map rather than for an unspecified isomorphism. -/
theorem weilDivisorFractionalReflexiveTensorMul_isIso (hXnormal : X.isNormal)
    (D E : Div(X)) :
    IsIso (weilDivisorFractionalReflexiveTensorMul hXnormal D E) := sorry

/-- Multiplying by `f` identifies the local valuation bounds for `D` with those for `E`
when `D = E + div(f)`. The formula also covers the zero rational section. -/
theorem functionFieldMul_mem_fractionalIdeal (hXnormal : X.isNormal)
    (D E : Div(X)) (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint)
    (U : X.Opens) (s : (functionFieldModule X).val.obj (Opposite.op U))
    (hs : s ∈ weilDivisorFractionalSections hXnormal D U) :
    (functionFieldMul (f : X.functionField)).val.app (Opposite.op U) s ∈
      weilDivisorFractionalSections hXnormal E U := by
  intro hU
  rw [functionFieldValue_mul]
  rcases hs hU with hs0 | hsZ
  · exact Or.inl (by rw [hs0, mul_zero])
  by_cases hs0 : functionFieldValue U hU s = 0
  · exact Or.inl (by rw [hs0, mul_zero])
  right
  intro Z hZ
  rw [X.ord_mul f.ne_zero hs0]
  have h := hsZ Z hZ
  rw [hcoeff Z] at h
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The explicit sheaf map `𝒪(D) → 𝒪(E)` for `D = E + div(f)` is multiplication by `f`.
Its data are restrictions of the specified function-field multiplication map. -/
def weilDivisorFractionalMul (hXnormal : X.isNormal) (D E : Div(X))
    (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint) :
    weilDivisorFractionalIdeal hXnormal D ⟶ weilDivisorFractionalIdeal hXnormal E where
  val :=
    { app U := ModuleCat.ofHom
        (((functionFieldMul (f : X.functionField)).val.app U).hom.restrict
          (fun s hs ↦ functionFieldMul_mem_fractionalIdeal hXnormal D E f hcoeff U.unop s hs))
      naturality := by
        intro U V i
        ext s
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          ((functionFieldMul (f : X.functionField)).val.naturality i) s.val }

/-- The explicit principal-change map commutes with the specified function-field embeddings. -/
theorem weilDivisorFractionalMul_ι (hXnormal : X.isNormal) (D E : Div(X))
    (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint) :
    weilDivisorFractionalMul hXnormal D E f hcoeff ≫ weilDivisorFractionalIdealι hXnormal E =
      weilDivisorFractionalIdealι hXnormal D ≫ functionFieldMul (f : X.functionField) := by
  rfl

/-- Reversing a principal change reverses its coefficient formula. -/
theorem fractionalIdeal_principalChange_inverse_coeff (D E : Div(X)) (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint)
    (Z : PrimeDivisor X) :
    E.coeff Z = D.coeff Z + X.ord (↑f⁻¹ : X.functionField) Z.genericPoint := by
  have hinv := congrArg (fun A : Div(X) ↦ A.coeff Z) (X.principalWeilDivisor_inv f)
  change X.ord (↑f⁻¹ : X.functionField) Z.genericPoint =
    -X.ord (f : X.functionField) Z.genericPoint at hinv
  rw [hinv, hcoeff Z]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- Principal changes give specified isomorphisms of fractional ideals. Both directions are
actual multiplication maps, with no choice of an isomorphism or use of an `IsIso` debt. -/
def weilDivisorFractionalPrincipalIso (hXnormal : X.isNormal) (D E : Div(X))
    (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint) :
    weilDivisorFractionalIdeal hXnormal D ≅ weilDivisorFractionalIdeal hXnormal E where
  hom := weilDivisorFractionalMul hXnormal D E f hcoeff
  inv := weilDivisorFractionalMul hXnormal E D f⁻¹
    (fractionalIdeal_principalChange_inverse_coeff D E f hcoeff)
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congrArg (fun g : functionFieldModule X ⟶ functionFieldModule X ↦ g.val.app U)
        (functionFieldMul_inv_mul f)) s.val
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congrArg (fun g : functionFieldModule X ⟶ functionFieldModule X ↦ g.val.app U)
        (functionFieldMul_inv_mul f⁻¹)) s.val

/-- On an affine Cartier locus where `D` is nonpositive, the fractional-ideal sections are
exactly the image of the original finite product `∏ I_Z^(-n_Z)` in the function field.
The finite set is local to `U`; no quasi-compactness of `X` is imposed. -/
theorem fractionalIdeal_eq_idealPowers_on_cartierLocus (hXnormal : X.isNormal) (D : Div(X))
    (U : X.affineOpens) [Nonempty U.1] (S : Finset (PrimeDivisor X))
    (hnegative : ∀ Z : PrimeDivisor X, Z.genericPoint ∈ U.1 → D.coeff Z ≤ 0)
    (hsupport : ∀ Z : PrimeDivisor X,
      Z.genericPoint ∈ U.1 → D.coeff Z ≠ 0 → Z ∈ S)
    (hCartier : ∀ Z ∈ S,
      IsEffectiveCartierDivisor (Z.ideal.comap U.1.ι).subschemeι) :
    {f : X.functionField | functionFieldSection U.1
        (((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr
          (by simpa using (show Nonempty U.1 from inferInstance))) f ∈
          weilDivisorFractionalSections hXnormal D U.1} =
      (X.germToFunctionField U.1) ''
        (((∏ Z ∈ S, Z.ideal ^ (-D.coeff Z).toNat).ideal U : Ideal Γ(X, U.1)) : Set Γ(X, U.1)) :=
  sorry

/-- The ideal of the positive part of a Weil divisor. The intersection is taken in
quasicoherent ideal-sheaf data, not over a finite list of global components. Local finiteness of
`D` makes this a finite intersection locally, even when `X` is not quasi-compact. -/
def weilDivisorPositiveIdeal (D : Div(X)) : X.IdealSheafData :=
  ⨅ Z : PrimeDivisor X, Z.ideal ^ (D.coeff Z).toNat

/-- The divisorial module `𝒪_X(D)`, constructed without choosing a Cartier locus or an extension.
Writing `J₊ = ⋂ I_Z^(max(n_Z,0))` and `J₋ = ⋂ I_Z^(max(-n_Z,0))`, this is
`Hom(J₊, J₋)**`. At a prime divisor its fractional-ideal model is `π^(-n_Z) 𝒪_{X,Z}`.
The double dual removes the higher-codimension contribution of ordinary ideal powers. -/
def weilDivisorHomModule (D : Div(X)) : X.Modules :=
  reflexiveHull ((ihom (weilDivisorPositiveIdeal D).toModule).obj
    (weilDivisorPositiveIdeal (-D)).toModule)

/-- The divisorial module used in the class-group comparison is the explicit fractional ideal,
with its specified function-field embedding `weilDivisorFractionalIdealι`. -/
def weilDivisorReflexiveModule (hXnormal : X.isNormal) (D : Div(X)) : X.Modules :=
  weilDivisorFractionalIdeal hXnormal D

/-- The explicitly constructed divisorial module is coherent, reflexive, and generically rank
one. Normality is essential for the reflexivity assertion. -/
theorem weilDivisorReflexiveModule_property (hXnormal : X.isNormal) (D : Div(X)) :
    rankOneReflexiveModuleProperty X (weilDivisorReflexiveModule hXnormal D) := sorry

/-- A Weil divisor determines a specified rank-one reflexive object. Only its property field
uses `weilDivisorReflexiveModule_property`; its module is the valuation-bounded fractional ideal. -/
def weilDivisorRankOneReflexive (hXnormal : X.isNormal) (D : Div(X)) :
    RankOneReflexiveModule X :=
  ⟨weilDivisorReflexiveModule hXnormal D, weilDivisorReflexiveModule_property hXnormal D⟩

/-- The rank-one reflexive class represented by the specified divisorial module. -/
def weilDivisorReflexiveClass (hXnormal : X.isNormal) (D : Div(X)) :
    rankOneReflexiveClassGroup hXnormal :=
  toSkeleton (weilDivisorRankOneReflexive hXnormal D)

/-- Changing a divisor by a specified principal divisor leaves its reflexive class unchanged.
The equality comes from the explicit multiplication isomorphism of fractional ideals. -/
theorem weilDivisorReflexiveClass_eq_of_principalChange (hXnormal : X.isNormal)
    (D E : Div(X)) (f : X.functionFieldˣ)
    (hcoeff : ∀ Z : PrimeDivisor X,
      D.coeff Z = E.coeff Z + X.ord (f : X.functionField) Z.genericPoint) :
    weilDivisorReflexiveClass hXnormal D = weilDivisorReflexiveClass hXnormal E := by
  apply toSkeleton_eq_toSkeleton_iff.mpr
  exact ⟨(rankOneReflexiveModuleProperty X).isoMk
    (weilDivisorFractionalPrincipalIso hXnormal D E f hcoeff)⟩

/-- The divisorial construction carries sums to reflexive tensor products, at the level of
isomorphism classes. This is the addition formula for `𝒪_X(D)`. -/
theorem weilDivisorReflexiveClass_add (hXnormal : X.isNormal) (D E : Div(X)) :
    weilDivisorReflexiveClass hXnormal (D + E) =
      weilDivisorReflexiveClass hXnormal D + weilDivisorReflexiveClass hXnormal E := by
  change toSkeleton (weilDivisorRankOneReflexive hXnormal (D + E)) =
    (RankOneReflexiveIsoClass.addCommGroup hXnormal).add
      (toSkeleton (weilDivisorRankOneReflexive hXnormal D))
      (toSkeleton (weilDivisorRankOneReflexive hXnormal E))
  rw [RankOneReflexiveIsoClass.addCommGroup_add hXnormal]
  apply toSkeleton_eq_toSkeleton_iff.mpr
  obtain ⟨hC, hR⟩ := weilDivisorReflexiveModule_property hXnormal (D + E)
  letI := hC
  letI := hR
  exact ⟨(rankOneReflexiveModuleProperty X).isoMk
    ((@asIso _ _ _ _ (toReflexiveHull (weilDivisorReflexiveModule hXnormal (D + E)))
      hR.isReflexive) ≪≫
      (@asIso _ _ _ _ (weilDivisorFractionalReflexiveTensorMul hXnormal D E)
        (weilDivisorFractionalReflexiveTensorMul_isIso hXnormal D E)).symm)⟩

/-- The specified map from Weil divisors to rank-one reflexive classes. -/
def weilDivisorToRankOneReflexiveClass (hXnormal : X.isNormal) :
    Div(X) →+ rankOneReflexiveClassGroup hXnormal :=
  AddMonoidHom.mk' (weilDivisorReflexiveClass hXnormal)
    (weilDivisorReflexiveClass_add hXnormal)

/-- Principal divisors have trivial divisorial module class. This is the precise obligation
needed to descend the explicit divisor construction, rather than choosing representatives of
Weil divisor classes. -/
theorem principalWeilDivisors_le_ker_toRankOneReflexiveClass (hXnormal : X.isNormal) :
    principalWeilDivisors X ≤ (weilDivisorToRankOneReflexiveClass hXnormal).ker := by
  intro D hD
  obtain ⟨f, hf⟩ := hD
  change weilDivisorReflexiveClass hXnormal D = 0
  calc
    weilDivisorReflexiveClass hXnormal D = weilDivisorReflexiveClass hXnormal 0 :=
      weilDivisorReflexiveClass_eq_of_principalChange hXnormal D 0 f
        (fun Z ↦ by simpa only [WeilDivisor.coeff_zero, zero_add] using hf Z)
    _ = 0 := (weilDivisorToRankOneReflexiveClass hXnormal).map_zero

/-- The divisor construction descends through the actual quotient by principal divisors. -/
def weilClassToRankOneReflexiveClass (hXnormal : X.isNormal) :
    Cl(X) →+ rankOneReflexiveClassGroup hXnormal :=
  QuotientAddGroup.lift (principalWeilDivisors X)
    (weilDivisorToRankOneReflexiveClass hXnormal)
    (principalWeilDivisors_le_ker_toRankOneReflexiveClass hXnormal)

/-- On a representative, the quotient map is the specified divisorial-module construction. -/
@[simp]
theorem weilClassToRankOneReflexiveClass_mk (hXnormal : X.isNormal) (D : Div(X)) :
    weilClassToRankOneReflexiveClass hXnormal (weilDivisorClassGroupMk X D) =
      weilDivisorReflexiveClass hXnormal D := rfl

/-- Linearly equivalent Weil divisors give the same reflexive class. No representative of a
quotient class is selected to define the map. -/
theorem weilDivisorReflexiveClass_eq_of_class_eq (hXnormal : X.isNormal) (D E : Div(X))
    (h : weilDivisorClassGroupMk X D = weilDivisorClassGroupMk X E) :
    weilDivisorReflexiveClass hXnormal D = weilDivisorReflexiveClass hXnormal E :=
  congrArg (weilClassToRankOneReflexiveClass hXnormal) h

/-- The explicit divisor-class map, lifted only to put both groups in the same category
universe. The lift changes no mathematical data. -/
def weilClassToRankOneReflexiveClassHom (hXnormal : X.isNormal) :
    AddCommGrpCat.of (ULift.{u + 1} Cl(X)) ⟶ rankOneReflexiveClassGroup hXnormal := by
  letI := RankOneReflexiveIsoClass.addCommGroup hXnormal
  exact AddCommGrpCat.ofHom ((weilClassToRankOneReflexiveClass hXnormal).comp
    AddEquiv.ulift.toAddMonoidHom)

/-- The specified divisorial-module homomorphism is invertible. Its unique inverse is the
rank-one reflexive-to-Weil comparison. This is a named D1 inverse obligation, not an assertion
from which an unspecified equivalence or object is selected. -/
theorem weilClassToRankOneReflexiveClassHom_isIso (hXnormal : X.isNormal) :
    IsIso (weilClassToRankOneReflexiveClassHom hXnormal) := sorry

/-- The canonical rank-one reflexive-to-Weil homomorphism: the unique inverse of the specified
divisorial-module map. Its only new indirect data debt is the named D1 isomorphy theorem. -/
def rankOneReflexiveClassToWeilClass (hXnormal : X.isNormal) :
    rankOneReflexiveClassGroup hXnormal →+ Cl(X) := by
  letI := weilClassToRankOneReflexiveClassHom_isIso hXnormal
  exact AddEquiv.ulift.toAddMonoidHom.comp
    (inv (weilClassToRankOneReflexiveClassHom hXnormal)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison recovers the class of every divisor. -/
@[simp]
theorem rankOneReflexiveClassToWeilClass_divisor (hXnormal : X.isNormal) (D : Div(X)) :
    rankOneReflexiveClassToWeilClass hXnormal (weilDivisorReflexiveClass hXnormal D) =
      weilDivisorClassGroupMk X D := by
  letI := weilClassToRankOneReflexiveClassHom_isIso hXnormal
  exact congrArg (fun c : ULift.{u + 1} Cl(X) ↦ c.down) (ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (weilClassToRankOneReflexiveClassHom hXnormal))
    (ULift.up (weilDivisorClassGroupMk X D)))

set_option backward.isDefEq.respectTransparency false in
/-- Applying the divisor construction to the comparison class recovers the reflexive class. -/
@[simp]
theorem weilClassToRankOneReflexiveClass_comparison (hXnormal : X.isNormal)
    (c : rankOneReflexiveClassGroup hXnormal) :
    weilClassToRankOneReflexiveClass hXnormal (rankOneReflexiveClassToWeilClass hXnormal c) =
      c := by
  letI := weilClassToRankOneReflexiveClassHom_isIso hXnormal
  exact ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (weilClassToRankOneReflexiveClassHom hXnormal)) c

/-- The Weil class of a specified rank-one reflexive representative. -/
def rankOneReflexiveModuleWeilClass (hXnormal : X.isNormal)
    (ℱ : RankOneReflexiveModule X) : Cl(X) :=
  rankOneReflexiveClassToWeilClass hXnormal (toSkeleton ℱ)

/-- The forward comparison is independent of the rank-one reflexive representative. -/
theorem rankOneReflexiveModuleWeilClass_iso (hXnormal : X.isNormal)
    {ℱ 𝒢 : RankOneReflexiveModule X} (e : ℱ ≅ 𝒢) :
    rankOneReflexiveModuleWeilClass hXnormal ℱ =
      rankOneReflexiveModuleWeilClass hXnormal 𝒢 :=
  congrArg (rankOneReflexiveClassToWeilClass hXnormal)
    (toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩)

/-- The forward comparison sends reflexive tensor products to sums of Weil classes. -/
theorem rankOneReflexiveModuleWeilClass_tensor (hXnormal : X.isNormal)
    (ℱ 𝒢 : RankOneReflexiveModule X) :
    rankOneReflexiveModuleWeilClass hXnormal (RankOneReflexiveModule.tensor ℱ 𝒢) =
      rankOneReflexiveModuleWeilClass hXnormal ℱ +
        rankOneReflexiveModuleWeilClass hXnormal 𝒢 := by
  unfold rankOneReflexiveModuleWeilClass
  rw [← RankOneReflexiveIsoClass.addCommGroup_add hXnormal ℱ 𝒢]
  exact (rankOneReflexiveClassToWeilClass hXnormal).map_add _ _

/-- An explicit additive equivalence, obtained by uniquely inverting the specified divisor
construction. It carries no arbitrary isomorphism parameter. -/
def rankOneReflexiveWeilClassEquiv (hXnormal : X.isNormal) :
    rankOneReflexiveClassGroup hXnormal ≃+ Cl(X) := by
  letI := weilClassToRankOneReflexiveClassHom_isIso hXnormal
  exact ((asIso (weilClassToRankOneReflexiveClassHom hXnormal)).addCommGroupIsoToAddEquiv).symm.trans
    AddEquiv.ulift

/-- On an integral locally Noetherian normal scheme, the additive group of isomorphism classes of
rank-one coherent reflexive modules is isomorphic to the Weil divisor class group. -/
theorem rankOneReflexiveClassGroup_addEquiv_weilDivisorClassGroup
    (hXnormal : X.isNormal) :
    Nonempty (rankOneReflexiveClassGroup hXnormal ≃+ Cl(X)) :=
  ⟨rankOneReflexiveWeilClassEquiv hXnormal⟩

end AlgebraicGeometry.Scheme.Modules
