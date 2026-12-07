module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Unit
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.KProjective
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Source
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular Object under Derived Tensor

The underived tensor-unit isomorphism and the derived-tensor comparison identify the image of
the regular object with the object represented by the fixed differential graded bimodule.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

/-- Localization is bijective on maps out of the unshifted regular homotopy object. -/
theorem regular_q_map_bijective
    (M : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, w} A)) :
    Function.Bijective
      ((DifferentialGradedModule.Derived.Q A).map :
        ((DifferentialGradedModule.toK A).obj A.regularModule ⟶ M) →
          ((DifferentialGradedModule.Derived.Q A).obj
              ((DifferentialGradedModule.toK A).obj A.regularModule) ⟶
            (DifferentialGradedModule.Derived.Q A).obj M)) := by
  exact (DifferentialGradedModule.Homotopy.kProjective_iff_q_map_bijective A _).mp
    (DifferentialGradedModule.HasPropertyP.kProjective
      (DifferentialGradedModule.HasPropertyP.regular A)) M

/-- The certified localization equivalence for maps out of the regular object. -/
noncomputable def regular_q_equiv
    (M : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, w} A)) :
    (((DifferentialGradedModule.toK A).obj A.regularModule ⟶ M) ≃
      ((DifferentialGradedModule.Derived.Q A).obj
          ((DifferentialGradedModule.toK A).obj A.regularModule) ⟶
        (DifferentialGradedModule.Derived.Q A).obj M)) :=
  Equiv.ofBijective (DifferentialGradedModule.Derived.Q A).map
    (regular_q_map_bijective (A := A) M)

/-- The fully-faithful-from structure obtained from the certified regular localization maps. -/
noncomputable def regular_fullyFaithfulFrom :
    (DifferentialGradedModule.Derived.Q A).FullyFaithfulFrom
      ((DifferentialGradedModule.toK A).obj A.regularModule) :=
  { preimage := fun {Y} f ↦ (regular_q_equiv (A := A) Y).symm f
    map_preimage := fun {Y} f ↦
      (regular_q_equiv (A := A) Y).apply_symm_apply f
    preimage_map := fun {Y} f ↦
      (regular_q_equiv (A := A) Y).symm_apply_apply f }

/-- The identity structured arrow at the regular object is initial. -/
noncomputable def regular_mkIdInitial :
    CategoryTheory.Limits.IsInitial
      (StructuredArrow.mk
        (𝟙 ((DifferentialGradedModule.Derived.Q A).obj
          ((DifferentialGradedModule.toK A).obj A.regularModule)))) := by
  let h := regular_fullyFaithfulFrom (A := A)
  exact CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun j ↦ StructuredArrow.homMk (h.preimage j.hom) (by
      change 𝟙 _ ≫ (DifferentialGradedModule.Derived.Q A).map
        (h.preimage j.hom) = j.hom
      rw [Category.id_comp, h.map_preimage]))
    (fun j f ↦ by
      apply StructuredArrow.hom_ext
      apply (regular_q_map_bijective (A := A) j.right).1
      change (DifferentialGradedModule.Derived.Q A).map f.right =
        (DifferentialGradedModule.Derived.Q A).map (h.preimage j.hom)
      rw [h.map_preimage]
      have hf := StructuredArrow.w f
      change 𝟙 _ ≫ (DifferentialGradedModule.Derived.Q A).map f.right = j.hom at hf
      exact (Category.id_comp _).symm.trans hf)

/-- Outgoing Hom bijectivity makes the identity denominator initial, so the specified
left-derived counit computes at this object. Both certification proofs are explicit inputs. -/
theorem derivedCounit_isIso_of_map_bijective
    (N : DifferentialGradedBimodule.{u, w, w, x} A B)
    (X : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, w} A))
    (hQ : ∀ Y, Function.Bijective
      ((DifferentialGradedModule.Derived.Q A).map : (X ⟶ Y) →
        ((DifferentialGradedModule.Derived.Q A).obj X ⟶
          (DifferentialGradedModule.Derived.Q A).obj Y)))
    (hder : (derivedFunctor.{u, w, w, w, x} N).IsLeftDerivedFunctor
      (derivedCounit.{u, w, w, w, x} N) (DifferentialGradedModule.quasiIso A)) :
    IsIso ((derivedCounit.{u, w, w, w, x} N).app X) := by
  letI := hder
  let Q := DifferentialGradedModule.Derived.Q A
  let h : Q.FullyFaithfulFrom X :=
    { preimage := fun {Y} f ↦ (Equiv.ofBijective Q.map (hQ Y)).symm f
      map_preimage := fun {Y} f ↦ (Equiv.ofBijective Q.map (hQ Y)).apply_symm_apply f
      preimage_map := fun {Y} f ↦ (Equiv.ofBijective Q.map (hQ Y)).symm_apply_apply f }
  let hi : CategoryTheory.Limits.IsInitial (StructuredArrow.mk (𝟙 (Q.obj X))) :=
    CategoryTheory.Limits.IsInitial.ofUniqueHom
      (fun j ↦ StructuredArrow.homMk (h.preimage j.hom) (by
        change 𝟙 _ ≫ Q.map (h.preimage j.hom) = j.hom
        rw [Category.id_comp, h.map_preimage]))
      (fun j f ↦ by
        apply StructuredArrow.hom_ext
        apply (hQ j.right).1
        change Q.map f.right = Q.map (h.preimage j.hom)
        rw [h.map_preimage]
        have hf := StructuredArrow.w f
        change 𝟙 _ ≫ Q.map f.right = j.hom at hf
        exact (Category.id_comp _).symm.trans hf)
  have hp := Functor.isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
    (derivedFunctor.{u, w, w, w, x} N)
    (derivedCounit.{u, w, w, w, x} N) (DifferentialGradedModule.quasiIso A) (Q.obj X)
  have hh := hp.isIso_π_app_of_isInitial (StructuredArrow.mk (𝟙 (Q.obj X))) hi
  change IsIso ((derivedFunctor.{u, w, w, w, x} N).map (𝟙 (Q.obj X)) ≫
    (derivedCounit.{u, w, w, w, x} N).app X) at hh
  dsimp only [Q] at hh
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact hh

/-- The certified left-derived provider makes the regular counit component invertible. -/
theorem derivedCounit_regular_isIso_of_isLeftDerived
    (N : DifferentialGradedBimodule.{u, w, w, x} A B)
    (hder : (derivedFunctor.{u, w, w, w, x} N).IsLeftDerivedFunctor
      (derivedCounit.{u, w, w, w, x} N) (DifferentialGradedModule.quasiIso A)) :
    IsIso ((derivedCounit.{u, w, w, w, x} N).app
      ((DifferentialGradedModule.toK A).obj A.regularModule)) := by
  letI := hder
  have hp := Functor.isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
    (derivedFunctor.{u, w, w, w, x} N)
    (derivedCounit.{u, w, w, w, x} N) (DifferentialGradedModule.quasiIso A)
    ((DifferentialGradedModule.Derived.Q A).obj
      ((DifferentialGradedModule.toK A).obj A.regularModule))
  have hh := hp.isIso_π_app_of_isInitial
    (StructuredArrow.mk
      (𝟙 ((DifferentialGradedModule.Derived.Q A).obj
        ((DifferentialGradedModule.toK A).obj A.regularModule))))
    (regular_mkIdInitial (A := A))
  change IsIso ((derivedFunctor.{u, w, w, w, x} N).map
      (𝟙 ((DifferentialGradedModule.Derived.Q A).obj
        ((DifferentialGradedModule.toK A).obj A.regularModule))) ≫
    (derivedCounit.{u, w, w, w, x} N).app
      ((DifferentialGradedModule.toK A).obj A.regularModule)) at hh
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact hh

/-- The derived-tensor counit is invertible on the unshifted regular module. -/
@[stacks 09R9 "the regular module computes derived tensor"]
instance derivedCounit_regular_isIso (N : DifferentialGradedBimodule.{u, w, w, x} A B) :
    IsIso ((derivedCounit.{u, w, w, w, x} N).app
      ((DifferentialGradedModule.toK A).obj A.regularModule)) := by
  exact derivedCounit_regular_isIso_of_isLeftDerived N (by infer_instance)

/-- Derived tensoring sends the regular object of `D(A)` to the object of `D(B)` represented by
the underlying right module of `N`. -/
@[stacks 09R9 "derived tensor image of the regular object"]
noncomputable def regularObjectIso
    (N : DifferentialGradedBimodule.{u, w, w, x} A B)
    (h : IsIso ((derivedCounit.{u, w, w, w, x} N).app
      ((DifferentialGradedModule.toK A).obj A.regularModule)) :=
      derivedCounit_regular_isIso N) :
    (derivedFunctor.{u, w, w, w, x} N).obj
        (DifferentialGradedModule.Derived.regularObject A) ≅
      N.rightDerivedObject :=
  ((derivedFunctor.{u, w, w, w, x} N).mapIso
      ((DifferentialGradedModule.Derived.Q A).mapIso
        (DifferentialGradedModule.Derived.regularZeroIso A))).trans
    ((@asIso _ _ _ _ ((derivedCounit.{u, w, w, w, x} N).app
        ((DifferentialGradedModule.toK A).obj A.regularModule)) h).trans
      ((DifferentialGradedModule.Derived.Q B).mapIso
        ((DifferentialGradedModule.toK B).mapIso
          (regularTensorIso (R := R) (A := A) (B := B) N))))

end DifferentialGradedBimodule.Tensor
