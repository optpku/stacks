module

public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Integer
public import ReasLib.RingTheory.EssentialFiniteness.Basic

/-!
# Presentation Descent Along Localizations

This module records the coefficient-clearing and descended-presentation API
used to compose essentially finitely presented algebras.
-/

@[expose] public section

universe u v w

open scoped TensorProduct

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- A finite subset of a localization is contained in the range of one principal away map. -/
theorem exists_awayMap_range_finset {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] (M : Submonoid Q) [IsLocalization M S]
    (u : Finset S) :
    ∃ m : M, ∀ x ∈ u,
      x ∈ Set.range
        (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)) := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset M u
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := hm x hx
  let A0 := Localization.Away (m : Q)
  let d : Submonoid.powers (m : Q) := ⟨m, 1, pow_one _⟩
  let f := Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)
  have hf (q : Q) : f (algebraMap Q A0 q) = algebraMap Q S q :=
    IsLocalization.lift_eq _ _
  refine ⟨IsLocalization.mk' A0 a d, ?_⟩
  apply (IsLocalization.map_units S m).mul_right_inj.mp
  calc
    algebraMap Q S m * f (IsLocalization.mk' A0 a d) =
        f (algebraMap Q A0 m * IsLocalization.mk' A0 a d) := by rw [map_mul, hf]
    _ = algebraMap Q S a := by rw [IsLocalization.mk'_spec' A0 a d, hf]
    _ = algebraMap Q S m * x := by simpa only [Algebra.smul_def] using ha

/-- The away lift from a principal localization to `S` extends the original map from `Q`. -/
theorem isScalarTower_awayLift {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    let A0 := Localization.Away (m : Q)
    letI : Algebra A0 S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    IsScalarTower Q A0 S := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  change IsScalarTower Q A0 S
  have hcomp : (algebraMap A0 S).comp (algebraMap Q A0) = algebraMap Q S := by
    ext x
    change Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 x) = algebraMap Q S x
    exact IsLocalization.lift_eq _ _
  exact IsScalarTower.of_algebraMap_eq' hcomp.symm

omit [Algebra R S] in
/-- On the principal-localization surface, the away-lift algebra map composes to the original
map `Q → S`. -/
theorem awayLift_owner_surface_eq {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    let A0 := Localization.Away (m : Q)
    letI : CommRing A0 := inferInstance
    letI : Algebra Q A0 := inferInstance
    letI : Algebra A0 S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    (algebraMap A0 S).comp (algebraMap Q A0) = algebraMap Q S := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra Q A0 := inferInstance
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  change (algebraMap A0 S).comp (algebraMap Q A0) = algebraMap Q S
  ext x
  change Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 x) = algebraMap Q S x
  exact IsLocalization.lift_eq _ _

/-- On the principal-localization surface, the away lift preserves the structural map `R → S`. -/
theorem awayLift_base_surface_eq {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    let A0 := Localization.Away (m : Q)
    letI : CommRing A0 := inferInstance
    letI : Algebra Q A0 := inferInstance
    letI : Algebra A0 S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    letI : Algebra R A0 := ((algebraMap Q A0).comp (algebraMap R Q)).toAlgebra
    (algebraMap A0 S).comp (algebraMap R A0) = algebraMap R S := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra Q A0 := inferInstance
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : Algebra R A0 := ((algebraMap Q A0).comp (algebraMap R Q)).toAlgebra
  change (algebraMap A0 S).comp (algebraMap R A0) = algebraMap R S
  ext x
  change Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 (algebraMap R Q x)) = algebraMap R S x
  have hq : Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 (algebraMap R Q x)) = algebraMap Q S (algebraMap R Q x) :=
    IsLocalization.lift_eq _ _
  rw [hq]
  exact congrArg (fun f : R →+* S => f x)
    (IsScalarTower.algebraMap_eq (R := R) (S := Q) (A := S)).symm

/-- Composing an away lift with `S → P` preserves the base map `R → P`. -/
theorem awayLift_comp_surface_eq {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {P : Type*} [CommRing P] [Algebra R P] [Algebra S P]
    [IsScalarTower R S P] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    let A0 := Localization.Away (m : Q)
    letI : CommRing A0 := inferInstance
    letI : Algebra Q A0 := inferInstance
    letI : Algebra A0 S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    letI : Algebra R A0 := ((algebraMap Q A0).comp (algebraMap R Q)).toAlgebra
    letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
    (algebraMap A0 P).comp (algebraMap R A0) = algebraMap R P := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra Q A0 := inferInstance
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : Algebra R A0 := ((algebraMap Q A0).comp (algebraMap R Q)).toAlgebra
  letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
  change (algebraMap A0 P).comp (algebraMap R A0) = algebraMap R P
  ext x
  change algebraMap S P
      (Localization.awayLift (algebraMap Q S) (m : Q) hunit
        (algebraMap Q A0 (algebraMap R Q x))) = algebraMap R P x
  have hq : Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 (algebraMap R Q x)) = algebraMap Q S (algebraMap R Q x) :=
    IsLocalization.lift_eq _ _
  rw [hq]
  calc
    algebraMap S P (algebraMap Q S (algebraMap R Q x)) =
        algebraMap S P (algebraMap R S x) := by
          rw [show algebraMap Q S (algebraMap R Q x) = algebraMap R S x by
            exact congrArg (fun f : R →+* S => f x)
              (IsScalarTower.algebraMap_eq (R := R) (S := Q) (A := S)).symm]
    _ = algebraMap R P x := by
      exact congrArg (fun f : R →+* P => f x)
        (IsScalarTower.algebraMap_eq (R := R) (S := S) (A := P)).symm

/-- A finite presentation over a localization has all of its coefficients over one principal
localization of the source. -/
theorem Presentation.exists_away_hasCoeffs {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {P : Type*} [CommRing P] [Algebra S P]
    (Ppres : Algebra.Presentation S P ι σ) [Finite ι] [Finite σ] (M : Submonoid Q)
    [IsLocalization M S] :
    ∃ m : M,
      let A0 := Localization.Away (m : Q)
      letI : CommRing A0 := inferInstance
      letI : Algebra Q A0 := inferInstance
      letI : Algebra A0 S :=
        (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
      letI : IsScalarTower Q A0 S := isScalarTower_awayLift (R := R) (Q := Q) (S := S) (m := m)
      letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
      letI : IsScalarTower A0 S P := IsScalarTower.of_algebraMap_eq' rfl
      Ppres.HasCoeffs A0 := by
  classical
  let u : Finset S := Ppres.finite_coeffs.toFinset
  obtain ⟨m, hm⟩ := exists_awayMap_range_finset (R := R) (Q := Q) (S := S) M u
  refine ⟨m, ?_⟩
  dsimp
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra Q A0 := inferInstance
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : IsScalarTower Q A0 S := isScalarTower_awayLift (R := R) (Q := Q) (S := S) (m := m)
  letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
  letI : IsScalarTower A0 S P := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨fun c hc => hm c (by
    simpa [u] using hc)⟩

/-- After localizing `Q` away from a member of `M`, `S` is still a localization at the image of
`M`. -/
theorem isLocalization_away_target_of_mem {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] (M : Submonoid Q) [IsLocalization M S] (m : M) :
    let A0 := Localization.Away (m : Q)
    letI : CommRing A0 := inferInstance
    letI : Algebra Q A0 := inferInstance
    letI : Algebra A0 S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    letI : IsScalarTower Q A0 S := isScalarTower_awayLift (R := R) (Q := Q) (S := S) (m := m)
    IsLocalization (Algebra.algebraMapSubmonoid A0 M) S := by
  let A0 := Localization.Away (m : Q)
  letI : Algebra Q A0 := inferInstance
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : IsScalarTower Q A0 S := isScalarTower_awayLift (R := R) (Q := Q) (S := S) (m := m)
  letI : IsLocalization (Algebra.algebraMapSubmonoid S (.powers (m : Q))) S := by
    rw [Algebra.algebraMapSubmonoid_powers]
    apply IsLocalization.of_le_isUnit
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
    exact (IsLocalization.map_units S m).pow n
  exact IsLocalization.commutes A0 S S (.powers (m : Q)) M

/-- The descended model of a presentation with coefficients in `A0` localizes to the target. -/
theorem Presentation.isLocalization_modelOfHasCoeffs {P : Type*} [CommRing P] [Algebra S P]
    (Ppres : Algebra.Presentation S P ι σ) {A0 : Type*} [CommRing A0] [Algebra A0 S] [Algebra A0 P]
    [IsScalarTower A0 S P] [Ppres.HasCoeffs A0] (M0 : Submonoid A0) [IsLocalization M0 S] :
    let P0 := Ppres.ModelOfHasCoeffs A0
    letI : CommRing P0 := inferInstance
    letI : Algebra A0 P0 := inferInstance
    letI : Algebra P0 P :=
      (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid P0 M0) P := by
  let P0 := Ppres.ModelOfHasCoeffs A0
  letI : Algebra P0 (S ⊗[A0] P0) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P0 P :=
    (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
  let e : S ⊗[A0] P0 ≃ₐ[P0] P :=
    { (Ppres.tensorModelOfHasCoeffsEquiv A0).toRingEquiv with commutes' := fun _ => rfl }
  letI : IsLocalization (Algebra.algebraMapSubmonoid P0 M0) (S ⊗[A0] P0) :=
    IsLocalization.tensorRight (S := P0) (A := S) M0
  exact IsLocalization.isLocalization_of_algEquiv _ e

/-- The descended model map factors the original coefficient algebra map through the model. -/
theorem Presentation.descended_model_algebraMap_eq {P : Type*} [CommRing P] [Algebra S P]
    (Ppres : Algebra.Presentation S P ι σ) {A0 : Type*} [CommRing A0] [Algebra A0 S] [Algebra A0 P]
    [IsScalarTower A0 S P] [Ppres.HasCoeffs A0] :
    let P0 := Ppres.ModelOfHasCoeffs A0
    letI : CommRing P0 := inferInstance
    letI : Algebra A0 P0 := inferInstance
    letI : Algebra P0 P :=
      (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
    (algebraMap P0 P).comp (algebraMap A0 P0) = algebraMap A0 P := by
  dsimp
  ext x
  change (Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom
      (Algebra.TensorProduct.includeRight (R := A0) (A := S)
        (algebraMap A0 (Ppres.ModelOfHasCoeffs A0) x)) = algebraMap A0 P x
  rw [Algebra.TensorProduct.includeRight.commutes]
  rw [IsScalarTower.algebraMap_apply A0 S
    (S ⊗[A0] Ppres.ModelOfHasCoeffs A0)]
  change (Ppres.tensorModelOfHasCoeffsEquiv A0)
      (algebraMap S (S ⊗[A0] Ppres.ModelOfHasCoeffs A0)
        (algebraMap A0 S x)) = algebraMap A0 P x
  rw [(Ppres.tensorModelOfHasCoeffsEquiv A0).commutes]
  exact congrArg (fun f : A0 →+* P => f x)
    (IsScalarTower.algebraMap_eq (R := A0) (S := S) (A := P)).symm

omit [Algebra R S] in
/-- The descended model of a presentation inherits the expected scalar tower over `R`. -/
theorem Presentation.isScalarTower_modelOfHasCoeffs {P : Type*} [CommRing P] [Algebra R P]
    [Algebra S P] (Ppres : Algebra.Presentation S P ι σ) {A0 : Type*} [CommRing A0]
    [Algebra R A0] [Algebra A0 S] [Algebra A0 P] [IsScalarTower A0 S P]
    [IsScalarTower R A0 P] [Ppres.HasCoeffs A0] :
    let P0 := Ppres.ModelOfHasCoeffs A0
    letI : CommRing P0 := inferInstance
    letI : Algebra A0 P0 := inferInstance
    letI : Algebra R P0 := inferInstance
    letI : Algebra P0 P :=
      (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
    IsScalarTower R P0 P := by
  let P0 := Ppres.ModelOfHasCoeffs A0
  letI : CommRing P0 := inferInstance
  letI : Algebra A0 P0 := inferInstance
  letI : Algebra R P0 := inferInstance
  letI : Algebra P0 P :=
    (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
  change IsScalarTower R P0 P
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  have hdesc := Ppres.descended_model_algebraMap_eq (A0 := A0)
  have hbase := IsScalarTower.algebraMap_eq (R := R) (S := A0) (A := P)
  have hP0 := IsScalarTower.algebraMap_eq (R := R) (S := A0) (A := P0)
  calc
    algebraMap R P x = algebraMap A0 P (algebraMap R A0 x) :=
      congrArg (fun f : R →+* P => f x) hbase
    _ = algebraMap P0 P (algebraMap A0 P0 (algebraMap R A0 x)) := by
      exact congrArg (fun f : A0 →+* P => f (algebraMap R A0 x)) hdesc.symm
    _ = algebraMap P0 P (algebraMap R P0 x) := by
      exact congrArg (fun f : R →+* P0 => algebraMap P0 P (f x)) hP0.symm

/-- The localization of a descended model followed by a localization of its target is a single
localization of the descended model. -/
theorem Presentation.isLocalization_modelOfHasCoeffs_comp {P : Type*} [CommRing P] [Algebra S P]
    (Ppres : Algebra.Presentation S P ι σ) {A0 : Type*} [CommRing A0] [Algebra A0 S] [Algebra A0 P]
    [IsScalarTower A0 S P] [Ppres.HasCoeffs A0] (M0 : Submonoid A0) [IsLocalization M0 S]
    {T : Type*} [CommRing T] [Algebra P T] (N : Submonoid P) [IsLocalization N T] :
    let P0 := Ppres.ModelOfHasCoeffs A0
    letI : CommRing P0 := inferInstance
    letI : Algebra A0 P0 := inferInstance
    letI : Algebra P0 P :=
      (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
    letI : Algebra P0 T := ((algebraMap P T).comp (algebraMap P0 P)).toAlgebra
    IsLocalization
      (IsLocalization.localizationLocalizationSubmodule
        (Algebra.algebraMapSubmonoid P0 M0) N) T := by
  let P0 := Ppres.ModelOfHasCoeffs A0
  letI : Algebra P0 P :=
    (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
  letI : Algebra P0 T := ((algebraMap P T).comp (algebraMap P0 P)).toAlgebra
  letI : IsScalarTower P0 P T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocalization (Algebra.algebraMapSubmonoid P0 M0) P :=
    Ppres.isLocalization_modelOfHasCoeffs (S := S) M0
  exact IsLocalization.localization_localization_isLocalization
    (Algebra.algebraMapSubmonoid P0 M0) N T

/-- A descended finite presentation remains finitely presented over its original base ring. -/
theorem Presentation.finitePresentation_modelOfHasCoeffs_base {P : Type*} [CommRing P]
    [Algebra S P] (Ppres : Algebra.Presentation S P ι σ) {A0 : Type*} [CommRing A0]
    [Algebra R A0] [Algebra A0 S] [Algebra A0 P] [IsScalarTower R A0 S] [IsScalarTower A0 S P]
    [Ppres.HasCoeffs A0] [Finite ι] [Finite σ] [Algebra.FinitePresentation R A0] :
    Algebra.FinitePresentation R (Ppres.ModelOfHasCoeffs A0) := by
  letI : Algebra R (Ppres.ModelOfHasCoeffs A0) := inferInstance
  letI : Algebra.FinitePresentation A0 (Ppres.ModelOfHasCoeffs A0) := inferInstance
  exact Algebra.FinitePresentation.trans R A0 (Ppres.ModelOfHasCoeffs A0)

/-- The canonical principal-localization surface makes `R → Localization.Away m → S` a scalar
tower. -/
theorem canonical_away_scalarTower_base {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    letI : Algebra (Localization.Away (m : Q)) S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    letI : Algebra R (Localization.Away (m : Q)) := inferInstance
    IsScalarTower R (Localization.Away (m : Q)) S := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : Algebra R A0 := inferInstance
  change IsScalarTower R A0 S
  apply IsScalarTower.of_algebraMap_eq'
  have hq : (algebraMap A0 S).comp (algebraMap Q A0) = algebraMap Q S := by
    ext x
    change Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 x) = algebraMap Q S x
    exact IsLocalization.lift_eq _ _
  ext x
  change algebraMap R S x = algebraMap A0 S (algebraMap Q A0 (algebraMap R Q x))
  calc
    algebraMap R S x = algebraMap Q S (algebraMap R Q x) := by
      exact congrArg (fun f : R →+* S => f x)
        (IsScalarTower.algebraMap_eq (R := R) (S := Q) (A := S))
    _ = algebraMap A0 S (algebraMap Q A0 (algebraMap R Q x)) := by
      exact (congrArg (fun f : Q →+* S => f (algebraMap R Q x)) hq).symm

/-- Composing the canonical principal-localization surface with `S → P` preserves its scalar
tower over `R`. -/
theorem canonical_away_scalarTower_comp {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra Q S] [IsScalarTower R Q S] {P : Type*} [CommRing P] [Algebra R P] [Algebra S P]
    [IsScalarTower R S P] {M : Submonoid Q} [IsLocalization M S] (m : M) :
    letI : Algebra (Localization.Away (m : Q)) S :=
      (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
    letI : Algebra R (Localization.Away (m : Q)) := inferInstance
    letI : Algebra (Localization.Away (m : Q)) P :=
      ((algebraMap S P).comp (algebraMap (Localization.Away (m : Q)) S)).toAlgebra
    IsScalarTower R (Localization.Away (m : Q)) P := by
  let A0 := Localization.Away (m : Q)
  let hunit : IsUnit ((algebraMap Q S) (m : Q)) := IsLocalization.map_units S m
  letI : Algebra A0 S := (Localization.awayLift (algebraMap Q S) (m : Q) hunit).toAlgebra
  letI : Algebra R A0 := inferInstance
  letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
  change IsScalarTower R A0 P
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  change algebraMap R P x = algebraMap S P
      (Localization.awayLift (algebraMap Q S) (m : Q) hunit
        (algebraMap Q A0 (algebraMap R Q x)))
  have hq : Localization.awayLift (algebraMap Q S) (m : Q) hunit
      (algebraMap Q A0 (algebraMap R Q x)) = algebraMap Q S (algebraMap R Q x) :=
    IsLocalization.lift_eq _ _
  calc
    algebraMap R P x = algebraMap S P (algebraMap R S x) := by
      exact congrArg (fun f : R →+* P => f x)
        (IsScalarTower.algebraMap_eq (R := R) (S := S) (A := P))
    _ = algebraMap S P (algebraMap Q S (algebraMap R Q x)) := by
      rw [show algebraMap Q S (algebraMap R Q x) = algebraMap R S x by
        exact congrArg (fun f : R →+* S => f x)
          (IsScalarTower.algebraMap_eq (R := R) (S := Q) (A := S)).symm]
    _ = algebraMap S P
        (Localization.awayLift (algebraMap Q S) (m : Q) hunit
          (algebraMap Q A0 (algebraMap R Q x))) := by rw [hq]

/-- A principal localization of a finitely presented algebra is finitely presented over the same
base. -/
theorem canonical_away_finitePresentation_base {Q : Type*} [CommRing Q] [Algebra R Q]
    [Algebra.FinitePresentation R Q] {M : Submonoid Q} (m : M) :
    Algebra.FinitePresentation R (Localization.Away (m : Q)) := by
  letI : Algebra Q (Localization.Away (m : Q)) := inferInstance
  letI : Algebra.FinitePresentation Q (Localization.Away (m : Q)) :=
    IsLocalization.Away.finitePresentation (m : Q)
  exact Algebra.FinitePresentation.trans R Q (Localization.Away (m : Q))

/-- Compose two essential finite-presentation witnesses by descending the second presentation to
a principal localization of the first model. -/
theorem exists_away_descended_model_witness {T : Type w} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (hRS : EssFinitePresentation R S) (hST : EssFinitePresentation S T) :
    ∃ (P0 : Type u) (_ : CommRing P0) (_ : Algebra R P0) (_ : Algebra P0 T)
      (_ : IsScalarTower R P0 T) (_ : Algebra.FinitePresentation R P0) (N0 : Submonoid P0),
      IsLocalization N0 T := by
  obtain ⟨n, I, hI, hQS, hRQS, M, hMS⟩ := hRS.cond
  let Q := MvPolynomial (Fin n) R ⧸ I
  letI : Algebra Q S := hQS
  letI : IsScalarTower R Q S := hRQS
  letI : IsLocalization M S := hMS
  letI : Algebra.FinitePresentation R Q := Algebra.FinitePresentation.quotient hI
  obtain ⟨n', J, hJ, hPT, hSPT, N, hNT⟩ := hST.cond
  let P := MvPolynomial (Fin n') S ⧸ J
  letI : Algebra P T := hPT
  letI : IsScalarTower S P T := hSPT
  letI : IsLocalization N T := hNT
  letI : Algebra.FinitePresentation S P := Algebra.FinitePresentation.quotient hJ
  letI : IsScalarTower R P T := IsScalarTower.to₁₃₄ R S P T
  obtain ⟨np, mp, ⟨Ppres⟩⟩ := Algebra.Presentation.exists_presentation_fin S P
  obtain ⟨m, hm⟩ := Ppres.exists_away_hasCoeffs (R := R) (S := S) M
  let A0 := Localization.Away (m : Q)
  letI : Algebra A0 S :=
    (Localization.awayLift (algebraMap Q S) (m : Q) (IsLocalization.map_units S m)).toAlgebra
  letI : IsScalarTower Q A0 S := isScalarTower_awayLift (R := R) (S := S) m
  letI : IsScalarTower R A0 S := canonical_away_scalarTower_base (R := R) (S := S) m
  letI : Algebra A0 P := ((algebraMap S P).comp (algebraMap A0 S)).toAlgebra
  letI : SMul A0 P := (inferInstance : Algebra A0 P).toSMul
  letI : IsScalarTower A0 S P := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R A0 P := canonical_away_scalarTower_comp (R := R) (S := S) m
  letI : Ppres.HasCoeffs A0 := hm
  letI : IsLocalization (Algebra.algebraMapSubmonoid A0 M) S :=
    isLocalization_away_target_of_mem (R := R) (S := S) M m
  letI : Algebra.FinitePresentation R A0 := canonical_away_finitePresentation_base (R := R) m
  let P0 := Ppres.ModelOfHasCoeffs A0
  letI : Algebra P0 P :=
    (((Ppres.tensorModelOfHasCoeffsEquiv A0).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom)).toAlgebra
  letI : IsScalarTower R P0 P := Ppres.isScalarTower_modelOfHasCoeffs (R := R) (S := S)
  letI : Algebra P0 T := ((algebraMap P T).comp (algebraMap P0 P)).toAlgebra
  letI : IsScalarTower P0 P T := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R P0 T := IsScalarTower.to₁₂₄ R P0 P T
  letI : Algebra.FinitePresentation R P0 :=
    Ppres.finitePresentation_modelOfHasCoeffs_base (R := R) (S := S)
  refine ⟨P0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsLocalization.localizationLocalizationSubmodule (Algebra.algebraMapSubmonoid P0
      (Algebra.algebraMapSubmonoid A0 M)) N, ?_⟩
  exact Ppres.isLocalization_modelOfHasCoeffs_comp (S := S)
    (Algebra.algebraMapSubmonoid A0 M) N

/-- Composition preserves essential finite presentation. -/
theorem EssFinitePresentation.trans {T : Type w} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (hRS : EssFinitePresentation R S) (hST : EssFinitePresentation S T) :
    EssFinitePresentation R T := by
  obtain ⟨P0, hP0, hRP0, hP0T, hRP0T, hfp, N0, hN0⟩ :=
    exists_away_descended_model_witness R S hRS hST
  letI : CommRing P0 := hP0
  letI : Algebra R P0 := hRP0
  letI : Algebra P0 T := hP0T
  letI : IsScalarTower R P0 T := hRP0T
  letI : Algebra.FinitePresentation R P0 := hfp
  letI : IsLocalization N0 T := hN0
  obtain ⟨n, I, e, hI⟩ := (Algebra.FinitePresentation.iff (R := R) (A := P0)).mp hfp
  letI : Algebra (MvPolynomial (Fin n) R ⧸ I) T :=
    ((algebraMap P0 T).comp e.toRingHom).toAlgebra
  letI : IsScalarTower R (MvPolynomial (Fin n) R ⧸ I) T := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap R T r = algebraMap P0 T (e (algebraMap R _ r))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨n, I, hI, inferInstance, inferInstance, N0.map e.symm.toRingEquiv, ?_⟩⟩
  exact IsLocalization.isLocalization_of_base_ringEquiv N0 T e.symm.toRingEquiv

end Algebra
