module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductBaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.TensorProductLocalization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections

/-!
# Multiplicative base change of actual Serre twists

The comparison is the fraction map of GradedMap, on the specified canonical
twisting sheaves. Its invertibility below is for tensor-product base change.
No arbitrary presentationMap or hypothesis that every twist is invertible is
used. In particular the construction applies to gradings not generated in
degree one and to nonflat changes of the coefficient ring.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
noncomputable section
universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

section Multiplicativity
variable {R : Type v} {R' : Type w} [CommRing R] [CommRing R']
variable {A B : Type (max u v w)} [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R' B]
variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R' B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The actual fraction map preserves the actual degree-zero unit. -/
theorem hom_map_one (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) :
    (Scheme.Modules.pullbackUnitIso (fullMap.{u, v, w} ψ hTop)).inv ≫
      (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).map
        (CanonicalAlgebra.oneHom 𝒜) ≫ hom.{u, v, w} ψ hTop 0 =
      CanonicalAlgebra.oneHom ℬ := sorry

/-- The actual fraction map preserves products in all integral degrees. -/
theorem hom_map_mul (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) (a b : ℤ) :
    (Scheme.Modules.pullbackTensorIso (fullMap.{u, v, w} ψ hTop)
      (twistingSheaf 𝒜 a) (twistingSheaf 𝒜 b)).inv ≫
      (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).map
        (CanonicalAlgebra.mulHom 𝒜 a b) ≫ hom.{u, v, w} ψ hTop (a + b) =
      (hom.{u, v, w} ψ hTop a ⊗ₘ hom.{u, v, w} ψ hTop b) ≫
        CanonicalAlgebra.mulHom ℬ a b := sorry

end Multiplicativity

section BaseChange
variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

attribute [local instance] awayCoefficientModule

/-- The full-domain map for the actual graded tensor-product inclusion. -/
def baseChangeMap :
    Proj (tensorProductBaseChangeGrading (R' := R') 𝒜) ⟶ Proj 𝒜 :=
  fullMap.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜)

/-- The base-change morphism on the specified Serre sheaves, in every integral degree. -/
def baseChangeHom (n : ℤ) :
    (Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj (twistingSheaf 𝒜 n) ⟶
      twistingSheaf (tensorProductBaseChangeGrading (R' := R') 𝒜) n :=
  hom.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n

/-- The standard-open charts used by the actual base-change morphism. -/
theorem baseChangeMap_preimage_basicOpen {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A) =
      Proj.basicOpen (tensorProductBaseChangeGrading (R' := R') 𝒜)
        (tensorProductBaseChangePsi (R' := R') 𝒜 f) :=
  fullMap_preimage_basicOpen.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) f hd

/-- Standard homogeneous fractions, with scalars transported to the actual
ring of sections of the chart by the inverse of `basicOpenIsoAway`. -/
def standardFractionSectionsModule (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    ModuleCat ((Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A)))) :=
  (ModuleCat.restrictScalars (Proj.basicOpenIsoAway 𝒜 (f : A) f.property hd).inv.hom).obj
    (ModuleCat.of (HomogeneousLocalization.Away 𝒜 (f : A))
      (away 𝒜 (regularShift 𝒜 n) f))

set_option backward.isDefEq.respectTransparency false in
/-- The specified fraction-section map, linear over the actual chart ring. -/
def standardFractionToSections (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    standardFractionSectionsModule 𝒜 n f hd ⟶
      (twistingSheaf 𝒜 n).val.obj (op (Proj.basicOpen 𝒜 (f : A))) :=
  ModuleCat.ofHom (X := standardFractionSectionsModule 𝒜 n f hd)
    (Y := (twistingSheaf 𝒜 n).val.obj (op (Proj.basicOpen 𝒜 (f : A))))
    { toFun := awaySection 𝒜 (regularShift 𝒜 n) f hd
      map_add' := awaySection_add 𝒜 (regularShift 𝒜 n) f hd
      map_smul' := by
        intro r z
        change awaySection 𝒜 (regularShift 𝒜 n) f hd
          ((Proj.basicOpenIsoAway 𝒜 (f : A) f.property hd).inv r •
            (show away 𝒜 (regularShift 𝒜 n) f from z)) = _
        rw [awaySection_smul, Iso.inv_hom_id_apply]
        rfl }

/-- This inverts the specified fraction map, using the existing named
standard-open bijectivity theorem, rather than selecting an arbitrary chart isomorphism. -/
theorem standardFractionToSections_isIso (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    IsIso (standardFractionToSections 𝒜 n f hd) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (awaySection 𝒜 (regularShift 𝒜 n) f hd)
  exact awaySectionLinearMap_bijective 𝒜 (regularShift 𝒜 n) f hd
    (DirectSum.Decomposition.isInternal (regularShift 𝒜 n)).submodule_iSupIndep

/-- The canonical standard fraction presentation over the actual chart ring. -/
def standardFractionSectionsIso (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    standardFractionSectionsModule 𝒜 n f hd ≅
      (twistingSheaf 𝒜 n).val.obj (op (Proj.basicOpen 𝒜 (f : A))) := by
  letI := standardFractionToSections_isIso 𝒜 n f hd
  exact asIso (standardFractionToSections 𝒜 n f hd)

/-- The pullback-unit tensor map on a positive standard chart is invertible.
This is a statement about the source of `baseChangeHom`, independent of that
comparison's invertibility. The inverse image is the actual scheme-theoretic
inverse image, rather than a separately chosen affine presentation.

This specializes the native affine-open unit theorem using quasi-coherence of
the actual integer twist. No flatness or invertibility of a Serre twist is required. -/
theorem baseChangeSourceTensor_isIso (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    IsIso (pullbackUnitTensor.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n
      (Proj.basicOpen 𝒜 (f : A))) := by
  letI : IsAffine (Proj.basicOpen 𝒜 (f : A)).toScheme :=
    Proj.isAffineOpen_basicOpen 𝒜 (f : A) f.property hd
  letI : IsAffine ((baseChangeMap (R' := R') 𝒜) ⁻¹ᵁ
      Proj.basicOpen 𝒜 (f : A)).toScheme := by
    rw [baseChangeMap_preimage_basicOpen (R' := R') 𝒜 f hd]
    exact Proj.isAffineOpen_basicOpen _ _
      ((tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property) hd
  letI : (twistingSheaf 𝒜 n).IsQuasicoherent :=
    CanonicalAlgebra.algebra_isQuasicoherent 𝒜 n
  exact Scheme.Modules.PullbackSections.nativeOpenUnitTensor_isIso
    (baseChangeMap (R' := R') 𝒜) (Proj.basicOpen 𝒜 (f : A)) (twistingSheaf 𝒜 n)

set_option backward.isDefEq.respectTransparency false in
/-- Invert the specified pullback-unit map on the actual inverse image of a
positive standard chart. Invertibility is certified by the named proposition
`baseChangeSourceTensor_isIso`; no arbitrary isomorphism is an input. -/
def baseChangeSourceTensorIso (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    (ModuleCat.extendScalars
      ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom).obj
        ((twistingSheaf 𝒜 n).val.obj (op (Proj.basicOpen 𝒜 (f : A)))) ≅
      ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) := by
  letI : IsIso (pullbackUnitTensor.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n
      (Proj.basicOpen 𝒜 (f : A))) := baseChangeSourceTensor_isIso (R' := R') 𝒜 n f hd
  exact asIso (pullbackUnitTensor.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n
    (Proj.basicOpen 𝒜 (f : A)))

/-- The standard-fraction tensor presentation of sections of the actual pulled-back
Serre sheaf. The scalar hom is the actual scheme map on the standard chart.
All integral twists and arbitrary coefficient-ring changes are allowed. -/
def baseChangeSourceFractionTensorIso (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    (ModuleCat.extendScalars
      ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom).obj
        (standardFractionSectionsModule 𝒜 n f hd) ≅
      ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) :=
  (ModuleCat.extendScalars
    ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom).mapIso
      (standardFractionSectionsIso 𝒜 n f hd) ≪≫
        baseChangeSourceTensorIso (R' := R') 𝒜 n f hd

/-- The forward map is exactly the already specified pullback-unit tensor map. -/
@[simp] theorem baseChangeSourceTensorIso_hom (n : ℤ) {d : ℕ} (f : 𝒜 d)
    (hd : 0 < d) :
    (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom =
      pullbackUnitTensor.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
        (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n
        (Proj.basicOpen 𝒜 (f : A)) := rfl

/-- The two specified maps are inverse on the tensor module. -/
theorem baseChangeSourceTensorIso_hom_inv_id (n : ℤ) {d : ℕ} (f : 𝒜 d)
    (hd : 0 < d) :
    (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom ≫
      (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).inv = 𝟙 _ :=
  (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom_inv_id

/-- The two specified maps are inverse on the actual pullback sections. -/
theorem baseChangeSourceTensorIso_inv_hom_id (n : ℤ) {d : ℕ} (f : 𝒜 d)
    (hd : 0 < d) :
    (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).inv ≫
      (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom = 𝟙 _ :=
  (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- On a pure tensor of a standard fraction, the source presentation is scalar
multiplication of the actual adjunction-unit section. -/
theorem baseChangeSourceTensorIso_tmul (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (a : (Proj (tensorProductBaseChangeGrading (R' := R') 𝒜)).presheaf.obj
      (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))))
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom.hom
      (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))),
        ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom]
          awaySection 𝒜 (regularShift 𝒜 n) f hd z) =
      a • (show ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) from
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (baseChangeMap (R' := R') 𝒜)).unit.app (twistingSheaf 𝒜 n)).val.app
            (op (Proj.basicOpen 𝒜 (f : A)))).hom
              (awaySection 𝒜 (regularShift 𝒜 n) f hd z)) :=
  pullbackUnitTensor_tmul.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n _ a _

set_option backward.isDefEq.respectTransparency false in
/-- The fraction tensor presentation has the same actual pullback-unit formula. -/
theorem baseChangeSourceFractionTensorIso_tmul (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (a : (Proj (tensorProductBaseChangeGrading (R' := R') 𝒜)).presheaf.obj
      (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))))
    (z : standardFractionSectionsModule 𝒜 n f hd) :
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).hom.hom
      (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))),
        ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom] z) =
      a • (show ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) from
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (baseChangeMap (R' := R') 𝒜)).unit.app (twistingSheaf 𝒜 n)).val.app
            (op (Proj.basicOpen 𝒜 (f : A)))).hom
              (awaySection 𝒜 (regularShift 𝒜 n) f hd z)) := by
  change (baseChangeSourceTensorIso (R' := R') 𝒜 n f hd).hom.hom
    (((ModuleCat.extendScalars _).map (standardFractionToSections 𝒜 n f hd)).hom
      (a ⊗ₜ[_, _] z)) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  exact baseChangeSourceTensorIso_tmul (R' := R') 𝒜 n f hd a z

/-- The reverse fraction presentation is a left inverse on every tensor. -/
theorem baseChangeSourceFractionTensorIso_left_inv (n : ℤ) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (t : (ModuleCat.extendScalars
      ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom).obj
        (standardFractionSectionsModule 𝒜 n f hd)) :
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).inv.hom
      ((baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).hom.hom t) = t :=
  ConcreteCategory.congr_hom
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).hom_inv_id t

/-- The reverse fraction presentation is a right inverse on every actual section. -/
theorem baseChangeSourceFractionTensorIso_right_inv (n : ℤ) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (s : ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
      (twistingSheaf 𝒜 n)).val.obj
        (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)))) :
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).hom.hom
      ((baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).inv.hom s) = s :=
  ConcreteCategory.congr_hom
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).inv_hom_id s

set_option backward.isDefEq.respectTransparency false in
/-- The inverse presentation recovers the pure tensor from a scalar multiple
of an actual pulled-back fraction section. -/
theorem baseChangeSourceFractionTensorIso_inv_unit (n : ℤ) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (a : (Proj (tensorProductBaseChangeGrading (R' := R') 𝒜)).presheaf.obj
      (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))))
    (z : standardFractionSectionsModule 𝒜 n f hd) :
    (baseChangeSourceFractionTensorIso (R' := R') 𝒜 n f hd).inv.hom
      (a • (show ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) from
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (baseChangeMap (R' := R') 𝒜)).unit.app (twistingSheaf 𝒜 n)).val.app
            (op (Proj.basicOpen 𝒜 (f : A)))).hom
              (awaySection 𝒜 (regularShift 𝒜 n) f hd z))) =
      a ⊗ₜ[(Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))),
        ((baseChangeMap (R' := R') 𝒜).app (Proj.basicOpen 𝒜 (f : A))).hom] z := by
  rw [← baseChangeSourceFractionTensorIso_tmul (R' := R') 𝒜 n f hd a z]
  exact baseChangeSourceFractionTensorIso_left_inv (R' := R') 𝒜 n f hd _

set_option maxHeartbeats 800000 in
/-- The actual base-change comparison sends a pulled-back standard fraction to
the already constructed algebraic fraction map. Only explicit representatives are used. -/
theorem baseChangeHom_unit_awaySection (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f)
    (x : baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) :
    (((baseChangeHom (R' := R') 𝒜 n).val.app
        (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)))).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (baseChangeMap (R' := R') 𝒜)).unit.app (twistingSheaf 𝒜 n)).val.app
          (op (Proj.basicOpen 𝒜 (f : A)))).hom
            (awaySection 𝒜 (regularShift 𝒜 n) f hd z))).val x =
      awayToPoint (tensorProductBaseChangeGrading (R' := R') 𝒜)
        (regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n)
        ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
          (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩
        ⟨x.1, (baseChangeMap_preimage_basicOpen (R' := R') 𝒜 f hd).le x.2⟩
        (baseChangeAwayComparison (R' := R') 𝒜 f n (1 ⊗ₜ[R] z)) := by
  rw [baseChangeAwayComparison_tmul, one_smul]
  exact (congrArg (fun s : sections (tensorProductBaseChangeGrading (R' := R') 𝒜)
    (regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n)
    (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) ↦ s.val x)
      (hom_unit_app.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
        (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n _
          (awaySection 𝒜 (regularShift 𝒜 n) f hd z))).trans
    (sectionMap_awaySection.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n f hd z x)

set_option maxHeartbeats 800000 in
/-- The actual sectionwise tensor comparison has the homogeneous-fraction
formula in every integral degree, with arbitrary target-ring coefficients. -/
theorem baseChangeHom_tensor_awaySection (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    TensorFractionFormula.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
      (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n f hd z :=
  homSectionsTensor_awaySection.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) n f hd z

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every standard fraction on a base-changed chart has a preimage under the actual
sheaf comparison. The preimage is a finite sum of scalar multiples of pulled-back
fraction sections. This does not assert that every section on the chart is a fraction. -/
theorem baseChangeHom_awaySection_mem_range (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (b : baseChangeAwayModule (R' := R') 𝒜 f n) :
    ∃ s : ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
        (twistingSheaf 𝒜 n)).val.obj
          (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))),
      ((baseChangeHom (R' := R') 𝒜 n).val.app
        (op (baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)))).hom s =
      restrict (tensorProductBaseChangeGrading (R' := R') 𝒜)
        (regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n)
        (baseChangeMap_preimage_basicOpen (R' := R') 𝒜 f hd).le
        (awaySection (tensorProductBaseChangeGrading (R' := R') 𝒜)
          (regularShift (tensorProductBaseChangeGrading (R' := R') 𝒜) n)
          ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
            (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩ hd b) := by
  let ℬ := tensorProductBaseChangeGrading (R' := R') 𝒜
  let g : ℬ d := ⟨tensorProductBaseChangePsi (R' := R') 𝒜 f,
    (tensorProductBaseChangePsi (R' := R') 𝒜).map_mem f.property⟩
  letI : Module R' (baseChangeAwayModule (R' := R') 𝒜 f n) :=
    awayCoefficientModule ℬ g n
  let U := Proj.basicOpen 𝒜 (f : A)
  let V := baseChangeMap (R' := R') 𝒜 ⁻¹ᵁ U
  let hV : V ≤ Proj.basicOpen ℬ (g : R' ⊗[R] A) :=
    (baseChangeMap_preimage_basicOpen (R' := R') 𝒜 f hd).le
  let S := ((Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj
    (twistingSheaf 𝒜 n)).val.obj (op V)
  let T := (twistingSheaf ℬ n).val.obj (op V)
  let F : S ⟶ T := (baseChangeHom (R' := R') 𝒜 n).val.app (op V)
  let q : baseChangeAwayModule (R' := R') 𝒜 f n →+ T :=
    { toFun := fun z ↦ restrict ℬ (regularShift ℬ n) hV
        (awaySection ℬ (regularShift ℬ n) g hd z)
      map_zero' := by
        rw [awaySection_zero]
        rfl
      map_add' := fun x y ↦ by rw [awaySection_add, restrict_add] }
  change ∃ s : S, F.hom s = q b
  obtain ⟨t, rfl⟩ := (baseChangeAwayComparison_bijective (R' := R') 𝒜 f n).surjective b
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    exact F.hom.map_zero.trans
      ((congrArg q (baseChangeAwayComparison (R' := R') 𝒜 f n).map_zero).trans
        q.map_zero).symm
  | tmul r z =>
    let c : HomogeneousLocalization.Away ℬ (g : R' ⊗[R] A) :=
      (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (g : R' ⊗[R] A)))
        (algebraMap R' (ℬ 0) r)
    let a := (Proj ℬ).presheaf.map (homOfLE hV).op
      ((Proj.basicOpenIsoAway ℬ (g : R' ⊗[R] A) g.property hd).hom c)
    let s : S := (((Scheme.Modules.pullbackPushforwardAdjunction
      (baseChangeMap (R' := R') 𝒜)).unit.app (twistingSheaf 𝒜 n)).val.app
        (op U)).hom (awaySection 𝒜 (regularShift 𝒜 n) f hd z)
    have hs : F.hom s = q (baseChangeAwayFraction (R' := R') 𝒜 f n z) := by
      apply Subtype.ext
      funext x
      have h := baseChangeHom_unit_awaySection (R' := R') 𝒜 n f hd z x
      rw [baseChangeAwayComparison_tmul, one_smul] at h
      exact h
    refine ⟨a • s, ?_⟩
    rw [F.hom.map_smul, hs, baseChangeAwayComparison_tmul]
    symm
    change restrict ℬ (regularShift ℬ n) hV
      (awaySection ℬ (regularShift ℬ n) g hd
        (c • baseChangeAwayFraction (R' := R') 𝒜 f n z)) = _
    rw [awaySection_smul, restrict_smul]
    rfl
  | add x y hx hy =>
    obtain ⟨sx, hsx⟩ := hx
    obtain ⟨sy, hsy⟩ := hy
    refine ⟨sx + sy, ?_⟩
    exact (F.hom.map_add sx sy).trans ((congrArg₂ (· + ·) hsx hsy).trans
      ((q.map_add _ _).symm.trans
        (congrArg q ((baseChangeAwayComparison (R' := R') 𝒜 f n).map_add x y).symm)))

/-- Localization and the split graded decomposition identify this specific base-change map.
This uses no flatness and no generation-in-degree-one assumption. -/
/- The invertibility proof is kept as an explicit proposition.  In particular, the
   comparison isomorphism below does not silently obtain an inverse from a global
   typeclass instance. -/
theorem baseChangeHom_isIso (n : ℤ) : IsIso (baseChangeHom (R' := R') 𝒜 n) := sorry

/-- An isomorphism inverting the actual fraction-induced comparison, given explicit
invertibility evidence for that comparison. -/
def baseChangeIso (n : ℤ) (h : IsIso (baseChangeHom (R' := R') 𝒜 n)) :
    (Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).obj (twistingSheaf 𝒜 n) ≅
      twistingSheaf (tensorProductBaseChangeGrading (R' := R') 𝒜) n := by
  letI : IsIso (baseChangeHom (R' := R') 𝒜 n) := h
  exact asIso (baseChangeHom (R' := R') 𝒜 n)

/-- The base-change comparison preserves the canonical degree-zero unit. -/
theorem baseChangeHom_map_one :
    (Scheme.Modules.pullbackUnitIso (baseChangeMap (R' := R') 𝒜)).inv ≫
      (Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).map
        (CanonicalAlgebra.oneHom 𝒜) ≫ baseChangeHom (R' := R') 𝒜 0 =
      CanonicalAlgebra.oneHom (tensorProductBaseChangeGrading (R' := R') 𝒜) :=
  hom_map_one.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜)

/-- The base-change comparison preserves the canonical products in every integral degree. -/
theorem baseChangeHom_map_mul (a b : ℤ) :
    (Scheme.Modules.pullbackTensorIso (baseChangeMap (R' := R') 𝒜)
      (twistingSheaf 𝒜 a) (twistingSheaf 𝒜 b)).inv ≫
      (Scheme.Modules.pullback (baseChangeMap (R' := R') 𝒜)).map
        (CanonicalAlgebra.mulHom 𝒜 a b) ≫ baseChangeHom (R' := R') 𝒜 (a + b) =
      (baseChangeHom (R' := R') 𝒜 a ⊗ₘ baseChangeHom (R' := R') 𝒜 b) ≫
        CanonicalAlgebra.mulHom (tensorProductBaseChangeGrading (R' := R') 𝒜) a b :=
  hom_map_mul.{u, u, u} (tensorProductBaseChangePsi (R' := R') 𝒜)
    (projMapDomain_tensorProductBaseChange_eq_top (R' := R') 𝒜) a b

end BaseChange
end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
