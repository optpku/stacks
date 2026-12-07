module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.MeromorphicSection.GenericStalk

/-!
# Quotients of meromorphic sections

The quotient of two nonzero meromorphic sections of the same invertible module is a function-field
unit. Its principal divisor measures the difference of the associated Weil divisors.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

/-- A function-field unit is the quotient of two meromorphic sections when the generic germ of
the numerator is obtained by scaling the generic germ of the denominator by that unit. -/
def IsMeromorphicSectionQuotient
    (L : X.Modules) [Modules.Invertible L]
    (s t : X.toLocallyRingedSpace.meromorphicSections L)
    (f : X.functionFieldˣ) : Prop :=
  SheafOfModules.sectionGermOfCommRing s (genericPoint X) =
    algebraMap X.functionField
      ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.stalk (genericPoint X))
      (f : X.functionField) •
        SheafOfModules.sectionGermOfCommRing t (genericPoint X)

omit [IsLocallyNoetherian X] in
/-- A nonzero meromorphic section has a nonzero generic germ. -/
theorem meromorphicSectionGenericGerm_ne_zero
    (L : X.Modules) [Modules.Invertible L]
    (s : X.toLocallyRingedSpace.meromorphicSections L) (hs : s ≠ 0) :
    X.meromorphicSectionGenericGerm L s ≠ 0 := by
  intro h
  apply hs
  apply (X.meromorphicSectionGenericGerm_bijective L).injective
  have hzero : X.meromorphicSectionGenericGerm L 0 = 0 := by
    change (TopCat.Presheaf.Γgerm
      (X.toLocallyRingedSpace.meromorphicSectionSheaf L).val.presheaf
      (genericPoint X)) ((0 : X.toLocallyRingedSpace.meromorphicSections L).val
        (Opposite.op ⊤)) = 0
    rw [PresheafOfModules.sections.zero_eval]
    exact (TopCat.Presheaf.Γgerm
      (X.toLocallyRingedSpace.meromorphicSectionSheaf L).val.presheaf
      (genericPoint X)).hom.map_zero
  exact h.trans hzero.symm

/-- The nonzero vectors of the meromorphic generic stalk. -/
abbrev nonzeroMeromorphicGenericStalk (L : X.Modules) :=
  {v : (SheafOfModules.stalkFunctorOfCommRing
      X.toLocallyRingedSpace.meromorphicFunctionSheaf (genericPoint X)).obj
        (X.toLocallyRingedSpace.meromorphicSectionSheaf L) // v ≠ 0}

/-- The generic germ regarded as a nonzero vector. -/
def nonzeroMeromorphicGenericGerm
    (L : X.Modules) [Modules.Invertible L]
    (s : X.toLocallyRingedSpace.meromorphicSections L) (hs : s ≠ 0) :
    X.nonzeroMeromorphicGenericStalk L :=
  ⟨X.meromorphicSectionGenericGerm L s,
    X.meromorphicSectionGenericGerm_ne_zero L s hs⟩

/-- Scale the denominator's generic germ by a function-field unit. This is a fixed map;
no basis or trivialization is selected. -/
def scaleGenericGerm
    (L : X.Modules) [Modules.Invertible L]
    (t : X.toLocallyRingedSpace.meromorphicSections L) (ht : t ≠ 0) :
    X.functionFieldˣ ⟶ X.nonzeroMeromorphicGenericStalk L :=
  TypeCat.ofHom fun u ↦
    ⟨algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))
        (u : X.functionField) • X.meromorphicSectionGenericGerm L t, by
      intro h
      apply X.meromorphicSectionGenericGerm_ne_zero L t ht
      exact ((u.isUnit.map (algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk
          (genericPoint X)))).smul_eq_zero).mp h⟩

omit [IsLocallyNoetherian X] in
/-- Nonzero vectors in the generic stalk of an invertible module form a torsor for
function-field units, so the fixed scaling map is invertible. -/
theorem scaleGenericGerm_isIso
    (L : X.Modules) [Modules.Invertible L]
    (t : X.toLocallyRingedSpace.meromorphicSections L) (ht : t ≠ 0) :
    IsIso (X.scaleGenericGerm L t ht) := sorry

/-- The function-field unit obtained by dividing one nonzero meromorphic section of an invertible
module by another, using the inverse of the fixed generic-germ scaling map. -/
noncomputable def meromorphicSectionQuotient
    (L : X.Modules) [Modules.Invertible L]
    (s t : X.toLocallyRingedSpace.meromorphicSections L)
    (hs : s ≠ 0) (ht : t ≠ 0) : X.functionFieldˣ := by
  letI := X.scaleGenericGerm_isIso L t ht
  exact inv (X.scaleGenericGerm L t ht) (X.nonzeroMeromorphicGenericGerm L s hs)

/-- The chosen quotient of two nonzero meromorphic sections satisfies the generic-germ quotient
equation. -/
theorem meromorphicSectionQuotient_spec
    (L : X.Modules) [Modules.Invertible L]
    (s t : X.toLocallyRingedSpace.meromorphicSections L)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    IsMeromorphicSectionQuotient X L s t
      (meromorphicSectionQuotient X L s t hs ht) := by
  letI := X.scaleGenericGerm_isIso L t ht
  have h := ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (X.scaleGenericGerm L t ht))
    (X.nonzeroMeromorphicGenericGerm L s hs)
  exact (congrArg Subtype.val h).symm

/-- A function-field unit is the quotient of two nonzero meromorphic sections exactly when it is
the chosen quotient. -/
theorem isMeromorphicSectionQuotient_iff_eq
    (L : X.Modules) [Modules.Invertible L]
    (s t : X.toLocallyRingedSpace.meromorphicSections L)
    (hs : s ≠ 0) (ht : t ≠ 0) (f : X.functionFieldˣ) :
    IsMeromorphicSectionQuotient X L s t f ↔
      f = meromorphicSectionQuotient X L s t hs ht := by
  constructor
  · intro hf
    letI := X.scaleGenericGerm_isIso L t ht
    have he : X.scaleGenericGerm L t ht f = X.nonzeroMeromorphicGenericGerm L s hs :=
      Subtype.ext hf.symm
    have h := congrArg (fun v ↦ inv (X.scaleGenericGerm L t ht) v) he
    exact (ConcreteCategory.congr_hom
      (IsIso.hom_inv_id (X.scaleGenericGerm L t ht)) f).symm.trans h
  · rintro rfl
    exact meromorphicSectionQuotient_spec X L s t hs ht

/-- The Weil divisor of a nonzero meromorphic section equals the Weil divisor of another nonzero
section of the same invertible module plus the principal divisor of their quotient. -/
theorem nonzeroMeromorphicSectionWeilDivisor_eq_add_principal
    (L : X.Modules) [Modules.Invertible L]
    (s t : X.toLocallyRingedSpace.meromorphicSections L)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    nonzeroMeromorphicSectionWeilDivisor X L s hs =
      nonzeroMeromorphicSectionWeilDivisor X L t ht +
        principalWeilDivisor X (meromorphicSectionQuotient X L s t hs ht) := sorry

end AlgebraicGeometry.Scheme
