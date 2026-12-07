module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Moore

/-!
# Comparison of normalized cochain models

This leaf compares the quotient-defined normalized complex with the transported normalized Moore
complex and exposes the quotient section independently of the resulting equivalence.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace normalizedMooreCochainComplex

set_option backward.isDefEq.respectTransparency false in
/-- The transported normalized projection annihilates the source-facing degenerate inclusion. -/
@[reassoc, stacks 019I "transported normalized projection annihilates source degeneracies"]
theorem degenerate_ι_comp_π (U : CosimplicialObject A) :
    degenerateCochainComplex.ι U ≫ π U = 0 := by
  have h : inclusionOfMooreComplexMap U.op ≫ degenerateComplex.π U.op = 0 := by
    apply (cancel_mono (degenerateComplex.ι U.op)).1
    rw [Category.assoc, degenerateComplex.π_comp_ι, QInfty, Preadditive.comp_sub]
    erw [Category.comp_id]
    rw [inclusionOfMooreComplexMap_comp_PInfty, sub_self, zero_comp]
  simp only [degenerateCochainComplex.ι, π, Category.assoc, Iso.inv_hom_id_assoc]
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  change F.map (degenerateComplex.π U.op).op ≫
      F.map (inclusionOfMooreComplexMap U.op).op = 0
  simpa only [op_comp, F.map_comp, op_zero, F.map_zero] using
    congrArg (fun k => F.map k.op) h

set_option backward.isDefEq.respectTransparency false in
/-- The transported Moore projector is the complement of the degenerate projector. -/
@[reassoc, stacks 019I "transported Moore projector is the normalized complement"]
theorem π_comp_ι (U : CosimplicialObject A) :
    π U ≫ ι U = normalizedCochainComplex.complement U := by
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  have hp : F.map (inclusionOfMooreComplexMap U.op).op ≫
      F.map (PInftyToNormalizedMooreComplex U.op).op =
        F.map (PInfty : (alternatingFaceMapComplex Aᵒᵖ).obj U.op ⟶ _).op := by
    simpa only [op_comp, F.map_comp] using congrArg (fun k => F.map k.op)
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap U.op)
  have hq : F.map (PInfty : (alternatingFaceMapComplex Aᵒᵖ).obj U.op ⟶ _).op =
      𝟙 _ - F.map (degenerateComplex.ι U.op).op ≫
        F.map (degenerateComplex.π U.op).op := by
    rw [← F.map_comp, ← op_comp, degenerateComplex.π_comp_ι]
    simp only [QInfty, op_sub, op_id, F.map_sub, F.map_id, sub_sub_cancel]
  calc
    π U ≫ ι U = (DoldKan.alternatingCoface.opposite.appIso U).hom ≫
        F.map (PInfty : (alternatingFaceMapComplex Aᵒᵖ).obj U.op ⟶ _).op ≫
          (DoldKan.alternatingCoface.opposite.appIso U).inv := by
      simp only [π, ι, opposite.π, opposite.ι, ← hp, Category.assoc]
      rfl
    _ = normalizedCochainComplex.complement U := by
      rw [hq]
      simp only [normalizedCochainComplex.complement, degenerateCochainComplex.ρ,
        degenerateCochainComplex.ι, degenerateCochainComplex.opposite.ρ,
        degenerateCochainComplex.opposite.ι, Preadditive.comp_sub, Preadditive.sub_comp,
        Category.assoc]
      erw [Category.id_comp, Iso.hom_inv_id]

end normalizedMooreCochainComplex

namespace normalizedCochainComplex

/-- The comparison from the transported normalized Moore model to the quotient-defined
normalized cochain complex. -/
@[stacks 019I "normalized cochain comparison map to quotient"]
def comparison.toQuotient (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ⟶ normalizedCochainComplex U :=
  normalizedMooreCochainComplex.ι U ≫ π U

/-- The map from quotient-defined normalized cochains to the transported normalized Moore model,
obtained by the cokernel universal property. -/
@[stacks 019I "normalized cochain comparison map to transported Moore complex"]
def comparison.toMoore (U : CosimplicialObject A) :
    normalizedCochainComplex U ⟶ normalizedMooreCochainComplex U :=
  desc U (normalizedMooreCochainComplex.π U)
    (normalizedMooreCochainComplex.degenerate_ι_comp_π U)

/-- The cokernel-descended map recovers the transported normalized projection after the quotient
map. -/
@[reassoc, stacks 019I "normalized cochain comparison projection formula"]
theorem comparison.π_comp_toMoore (U : CosimplicialObject A) :
    π U ≫ comparison.toMoore U = normalizedMooreCochainComplex.π U := by
  exact π_desc U _ _

/-- The comparison followed by its explicit cokernel-descended inverse is the identity. -/
@[stacks 019I "normalized cochain comparison inverse law"]
theorem comparison.hom_comp_inv (U : CosimplicialObject A) :
    comparison.toQuotient U ≫ comparison.toMoore U = 𝟙 _ := by
  simp only [comparison.toQuotient, Category.assoc,
    comparison.π_comp_toMoore, normalizedMooreCochainComplex.ι_comp_π]

/-- The explicit cokernel-descended inverse followed by the comparison is the identity. -/
@[stacks 019I "normalized cochain comparison inverse law"]
theorem comparison.inv_comp_hom (U : CosimplicialObject A) :
    comparison.toMoore U ≫ comparison.toQuotient U = 𝟙 _ := by
  apply hom_ext U
  rw [← Category.assoc, comparison.π_comp_toMoore, comparison.toQuotient,
    ← Category.assoc, normalizedMooreCochainComplex.π_comp_ι,
    complement_comp_π, Category.comp_id]

/-- The objectwise comparison between the transported normalized Moore model and the
quotient-defined normalized cochain complex. -/
@[stacks 019I "normalized cochain comparison"]
def comparison.iso (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ≅ normalizedCochainComplex U where
  hom := comparison.toQuotient U
  inv := comparison.toMoore U
  hom_inv_id := comparison.hom_comp_inv U
  inv_hom_id := comparison.inv_comp_hom U

/-- The forward map of the comparison is the explicit map from the transported Moore model to the
quotient. -/
@[simp, stacks 019I "normalized cochain comparison forward map"]
theorem comparison.hom_eq (U : CosimplicialObject A) :
    (comparison.iso U).hom = comparison.toQuotient U := rfl

/-- The inverse map of the comparison is the explicit cokernel descent to the transported Moore
model. -/
@[simp, stacks 019I "normalized cochain comparison inverse map"]
theorem comparison.inv_eq (U : CosimplicialObject A) :
    (comparison.iso U).inv = comparison.toMoore U := rfl

/-- The forward comparison to the quotient-defined model is natural in the cosimplicial object. -/
@[reassoc, stacks 019I "normalized cochain forward comparison naturality"]
theorem comparison.toQuotient.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedMooreCochainComplex.functor.map f ≫ comparison.toQuotient V =
      comparison.toQuotient U ≫ normalizedCochainComplex.functor.map f := by
  simp only [comparison.toQuotient, Category.assoc]
  rw [normalizedMooreCochainComplex.ι.naturality_assoc,
    normalizedCochainComplex.π.naturality]

/-- The inverse comparison to the transported Moore model is natural in the cosimplicial object. -/
@[reassoc, stacks 019I "normalized cochain inverse comparison naturality"]
theorem comparison.toMoore.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedCochainComplex.functor.map f ≫ comparison.toMoore V =
      comparison.toMoore U ≫ normalizedMooreCochainComplex.functor.map f := by
  apply hom_ext U
  calc
    π U ≫ (normalizedCochainComplex.functor.map f ≫ comparison.toMoore V) =
        (π U ≫ normalizedCochainComplex.functor.map f) ≫ comparison.toMoore V :=
      (Category.assoc _ _ _).symm
    _ = ((alternatingCofaceMapComplex A).map f ≫ π V) ≫ comparison.toMoore V := by
      rw [normalizedCochainComplex.π.naturality]
    _ = (alternatingCofaceMapComplex A).map f ≫
        (π V ≫ comparison.toMoore V) := Category.assoc _ _ _
    _ = (alternatingCofaceMapComplex A).map f ≫
        normalizedMooreCochainComplex.π V := by
      rw [comparison.π_comp_toMoore]
    _ = normalizedMooreCochainComplex.π U ≫
        normalizedMooreCochainComplex.functor.map f :=
      normalizedMooreCochainComplex.π.naturality f
    _ = (π U ≫ comparison.toMoore U) ≫
        normalizedMooreCochainComplex.functor.map f := by
      rw [comparison.π_comp_toMoore]
    _ = π U ≫ (comparison.toMoore U ≫
        normalizedMooreCochainComplex.functor.map f) := Category.assoc _ _ _

/-- Naturality of the comparison with the quotient-defined normalized cochain complex. -/
@[reassoc, stacks 019I "normalized cochain comparison naturality"]
theorem comparison.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedMooreCochainComplex.functor.map f ≫ (comparison.iso V).hom =
      (comparison.iso U).hom ≫ normalizedCochainComplex.functor.map f := by
  exact comparison.toQuotient.naturality f

/-- The transported normalized Moore functor is naturally isomorphic to the quotient-defined
normalized cochain complex functor. -/
@[stacks 019I "normalized cochain comparison natural isomorphism"]
def comparison.natIso :
    normalizedMooreCochainComplex.functor (A := A) ≅
      normalizedCochainComplex.functor (A := A) :=
  NatIso.ofComponents (fun U ↦ comparison.iso (A := A) U)
    (fun f ↦ comparison.naturality (A := A) f)

/-- The component of the normalized-cochain comparison is the objectwise comparison isomorphism. -/
@[simp, stacks 019I "normalized cochain comparison natural isomorphism component"]
theorem comparison.natIso.app (U : CosimplicialObject A) :
    (comparison.natIso (A := A)).app U = comparison.iso U := rfl

end normalizedCochainComplex

end CategoryTheory.CosimplicialObject
