module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.PointMap

/-!
# Relative spectra of pushed-forward structure sheaves

This file constructs the canonical map from a scheme to an explicit relative-spectrum model
of the pushforward of its structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The specified comparison from any relative-spectrum model to the affine-glued model.
Its map is constructed from the model's displayed universal point. -/
def RelativeSpectrumOver.toCanonical {A : S.QcAlgebraUnder} (P : RelativeSpectrumOver A) :
    P.scheme ⟶ (relativeSpectrumOver A).scheme :=
  relativeSpectrumPointMap A P.point

/-- Pulling back the canonical universal point along the comparison recovers the
model's displayed universal point. -/
theorem RelativeSpectrumOver.toCanonical_point {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) :
    relativeSpectrumPairPullbackMap A P.toCanonical (relativeSpectrumOver A).point =
      P.point :=
  (relativeSpectrumHomEquiv A P.scheme).apply_symm_apply P.point

/-- The comparison is invertible because both displayed points represent the same functor.
This proves invertibility of a fixed morphism; no representing object is selected. -/
theorem RelativeSpectrumOver.toCanonical_isIso {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] : IsIso P.toCanonical := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := relativeSpectrumHomEquiv A T
  have h : (fun t : T ⟶ P.scheme ↦ e (t ≫ P.toCanonical)) =
      (fun t : T ⟶ P.scheme ↦ (relativeSpectrumFunctor A).map t.op P.point) := by
    funext t
    change (relativeSpectrumFunctor A).map (t ≫ P.toCanonical).op
        (relativeSpectrumOver A).point = _
    rw [op_comp, Functor.map_comp]
    change (relativeSpectrumFunctor A).map t.op
        (relativeSpectrumPairPullbackMap A P.toCanonical (relativeSpectrumOver A).point) = _
    rw [P.toCanonical_point]
  have hb : Function.Bijective (fun t : T ⟶ P.scheme ↦ e (t ≫ P.toCanonical)) := by
    rw [h]
    exact (relativeSpecPoint_isRepresentedBy P).map_bijective
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp hb

/-- The inverse is taken only of the specified comparison to the canonical model. -/
def RelativeSpectrumOver.fromCanonical {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    (relativeSpectrumOver A).scheme ⟶ P.scheme :=
  letI := P.toCanonical_isIso
  inv P.toCanonical

@[simp]
theorem RelativeSpectrumOver.toCanonical_fromCanonical {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    P.toCanonical ≫ P.fromCanonical = 𝟙 P.scheme := by
  letI := P.toCanonical_isIso
  exact IsIso.hom_inv_id P.toCanonical

@[simp]
theorem RelativeSpectrumOver.fromCanonical_toCanonical {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    P.fromCanonical ≫ P.toCanonical = 𝟙 (relativeSpectrumOver A).scheme := by
  letI := P.toCanonical_isIso
  exact IsIso.inv_hom_id P.toCanonical

/-- The inverse comparison also preserves the displayed universal point. -/
theorem RelativeSpectrumOver.fromCanonical_point {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    relativeSpectrumPairPullbackMap A P.fromCanonical P.point =
      (relativeSpectrumOver A).point := by
  rw [← P.toCanonical_point]
  change (((relativeSpectrumFunctor A).map P.toCanonical.op ≫
    (relativeSpectrumFunctor A).map P.fromCanonical.op) (relativeSpectrumOver A).point) = _
  rw [← Functor.map_comp, ← op_comp, P.fromCanonical_toCanonical]
  simp

/-- The inverse comparison preserves the structural morphism. -/
theorem RelativeSpectrumOver.fromCanonical_over {A : S.QcAlgebraUnder}
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    P.fromCanonical ≫ P.π = (relativeSpectrumOver A).π := by
  letI := P.toCanonical_isIso
  change inv P.toCanonical ≫ P.π = _
  rw [IsIso.inv_comp_eq]
  exact (relativeSpectrumPointMap_toBase A P.point).symm

/-- The canonical morphism from `X` to an explicit relative-spectrum model of `f_* 𝒪_X`. -/
noncomputable def pushforwardStructureSheafRelativeSpectrumHom
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P] :
    X ⟶ relativeSpec P :=
  relativeSpectrumPointMap (pushforwardStructureSheafQcAlgebra f)
    (⟨f, 𝟙 (Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom))⟩ :
      relativeSpectrumPair (pushforwardStructureSheafQcAlgebra f) X) ≫ P.fromCanonical

/-- In the affine-glued model, the canonical morphism is the point map of the
identity on the pushforward algebra. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_toCanonical
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P] :
    pushforwardStructureSheafRelativeSpectrumHom f P ≫ P.toCanonical =
      relativeSpectrumPointMap (pushforwardStructureSheafQcAlgebra f)
        ⟨f, 𝟙 (Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom))⟩ := by
  simp [pushforwardStructureSheafRelativeSpectrumHom, Category.assoc]

/-- The constructed canonical morphism pulls the universal point back to the
specified identity map on the pushforward algebra. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_point
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P] :
    relativeSpectrumPairPullbackMap (pushforwardStructureSheafQcAlgebra f)
      (pushforwardStructureSheafRelativeSpectrumHom f P) P.point =
      ⟨f, 𝟙 (Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom))⟩ := by
  let A := pushforwardStructureSheafQcAlgebra f
  let p : relativeSpectrumPair A X :=
    ⟨f, 𝟙 (Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom))⟩
  change (relativeSpectrumFunctor A).map (relativeSpectrumPointMap A p ≫ P.fromCanonical).op
    P.point = p
  rw [op_comp, Functor.map_comp]
  change (relativeSpectrumFunctor A).map (relativeSpectrumPointMap A p).op
    (relativeSpectrumPairPullbackMap A P.fromCanonical P.point) = p
  rw [P.fromCanonical_point]
  exact (relativeSpectrumHomEquiv A X).apply_symm_apply p

/-- The canonical morphism to the relative spectrum of `f_* 𝒪_X` lies over `S`. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_over
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P] :
    pushforwardStructureSheafRelativeSpectrumHom f P ≫ relativeSpecπ P = f := by
  rw [pushforwardStructureSheafRelativeSpectrumHom, Category.assoc, P.fromCanonical_over]
  exact relativeSpectrumPointMap_toBase _ _

/-- The preimage of an open under `f` maps into its preimage under the structural morphism of
the relative-spectrum model. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_restrict_le
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P] (U : S.Opens) :
    f ⁻¹ᵁ U ≤
      pushforwardStructureSheafRelativeSpectrumHom f P ⁻¹ᵁ (relativeSpecπ P ⁻¹ᵁ U) := by
  change f ⁻¹ᵁ U ≤
    (pushforwardStructureSheafRelativeSpectrumHom f P ≫ relativeSpecπ P) ⁻¹ᵁ U
  rw [pushforwardStructureSheafRelativeSpectrumHom_over]

/-- On every affine open of the base, the restricted canonical morphism agrees with the
canonical morphism to the spectrum of sections under any compatible affine realization of the
chosen relative-spectrum model that preserves its displayed universal algebra map.
The compatibility on sections is the canonical affine identification of Stacks, Tag 01LT. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_restrict_eq_toSpec
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P]
    (U : S.Opens) (hU : IsAffineOpen U)
    (iSpec : ∀ (V : S.Opens) (hV : IsAffineOpen V),
      ((relativeSpecπ P ⁻¹ᵁ V).toScheme ≅
        Spec (qcAlgebraSectionRing (pushforwardStructureSheafQcAlgebra f) V)))
    (hiSpec :
      (∀ (V : S.Opens) (hV : IsAffineOpen V),
        (iSpec V hV).hom ≫
            Spec.map (qcAlgebraStructureMap (pushforwardStructureSheafQcAlgebra f) V) ≫
            hV.isoSpec.inv =
          relativeSpecπ P ∣_ V) ∧
      ∀ {V V' : S.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V ≤ V'),
        (iSpec V hV).inv ≫
            (relativeSpec P).homOfLE ((relativeSpecπ P).preimage_mono h) ≫
            (iSpec V' hV').hom =
          Spec.map (qcAlgebraSectionRestrict (pushforwardStructureSheafQcAlgebra f) h))
    (hUniversal :
      (ΓSpecIso (qcAlgebraSectionRing (pushforwardStructureSheafQcAlgebra f) U)).inv ≫
          (iSpec U hU).hom.appTop ≫ (relativeSpecπ P ⁻¹ᵁ U).topIso.hom =
        P.universalMap.right.hom.app (op U)) :
    (pushforwardStructureSheafRelativeSpectrumHom f P).resLE
        (relativeSpecπ P ⁻¹ᵁ U) (f ⁻¹ᵁ U)
        (pushforwardStructureSheafRelativeSpectrumHom_restrict_le f P U) ≫
      (iSpec U hU).hom =
        (f ⁻¹ᵁ U).toSpecΓ := sorry

/-- On every affine open of the base, the chosen relative-spectrum model is isomorphic over
that open to the spectrum of the corresponding section ring, and under this isomorphism the
restricted canonical morphism is the canonical morphism to the spectrum of global sections. -/
theorem pushforwardStructureSheafRelativeSpectrumHom_restrict_exists_iso_toSpec
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (P : RelativeSpectrumOver (pushforwardStructureSheafQcAlgebra f))
    [IsRelativeSpectrumOver P]
    (U : S.Opens) (hU : IsAffineOpen U) :
    ∃ iSpec : ((relativeSpecπ P ⁻¹ᵁ U).toScheme ≅
        Spec (qcAlgebraSectionRing (pushforwardStructureSheafQcAlgebra f) U)),
      (iSpec.hom ≫
            Spec.map (qcAlgebraStructureMap (pushforwardStructureSheafQcAlgebra f) U) ≫
            hU.isoSpec.inv =
          relativeSpecπ P ∣_ U) ∧
        (pushforwardStructureSheafRelativeSpectrumHom f P).resLE
              (relativeSpecπ P ⁻¹ᵁ U) (f ⁻¹ᵁ U)
              (pushforwardStructureSheafRelativeSpectrumHom_restrict_le f P U) ≫
            iSpec.hom =
          (f ⁻¹ᵁ U).toSpecΓ := sorry

end AlgebraicGeometry.Scheme
