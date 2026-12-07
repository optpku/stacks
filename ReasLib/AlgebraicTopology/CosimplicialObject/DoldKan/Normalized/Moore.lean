module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Transported normalized Moore cochains

This leaf transports the simplicial normalized Moore equivalence and its canonical retract across
opposites. It does not depend on the quotient presentation of normalized cochains.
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

/-- The transported Dold--Kan equivalence before comparison with the quotient-defined normalized
cochain complex. -/
@[stacks 019I "transported cosimplicial Dold-Kan equivalence"]
noncomputable def equivalence : CosimplicialObject A ≌ CochainComplex A ℕ :=
  (((cosimplicialSimplicialEquiv A).trans
      (Abelian.DoldKan.equivalence : SimplicialObject Aᵒᵖ ≌ ChainComplex Aᵒᵖ ℕ)).rightOp).trans
    (HomologicalComplex.unopEquivalence A (ComplexShape.down ℕ))

/-- The functor of the transported Dold--Kan equivalence. -/
@[stacks 019I "transported normalized cochain functor"]
abbrev functor : CosimplicialObject A ⥤ CochainComplex A ℕ := equivalence.functor

end normalizedMooreCochainComplex

/-- The transported normalized Moore cochain complex of a cosimplicial object. -/
@[stacks 019I "transported normalized Moore cochain complex"]
abbrev normalizedMooreCochainComplex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  normalizedMooreCochainComplex.functor.obj U

namespace normalizedMooreCochainComplex

namespace opposite

/-- The transported normalized Moore inclusion into the opposite model of the alternating
coface complex. -/
@[stacks 019I "transported normalized inclusion in the opposite model"]
def ι (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ⟶ DoldKan.alternatingCoface.opposite.complex.obj U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((PInftyToNormalizedMooreComplex U.op).op)

/-- The projection from the opposite-simplicial alternating complex onto the transported
normalized Moore model. -/
@[stacks 019I "transported normalized projection in the opposite model"]
def π (U : CosimplicialObject A) :
    DoldKan.alternatingCoface.opposite.complex.obj U ⟶ normalizedMooreCochainComplex U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((inclusionOfMooreComplexMap U.op).op)

end opposite

/-- The transported normalized Moore inclusion into the alternating coface complex. -/
@[stacks 019I "transported normalized cochain inclusion"]
def ι (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ⟶ (alternatingCofaceMapComplex A).obj U :=
  opposite.ι U ≫ (DoldKan.alternatingCoface.opposite.appIso U).inv

/-- The projection from the alternating coface complex onto the transported normalized Moore
model. -/
@[stacks 019I "transported normalized cochain projection"]
def π (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ normalizedMooreCochainComplex U :=
  (DoldKan.alternatingCoface.opposite.appIso U).hom ≫ opposite.π U

/-- The degree-`n` component of the transported normalized inclusion is the unopposite simplicial
normalized projection. -/
@[simp, stacks 019I "transported normalized cochain inclusion component"]
theorem ι.f (U : CosimplicialObject A) (n : ℕ) :
    (ι U).f n = ((PInftyToNormalizedMooreComplex U.op).f n).unop := by
  change ((PInftyToNormalizedMooreComplex U.op).f n).unop ≫ 𝟙 _ = _
  simp only [Category.comp_id]

/-- Naturality of the transported normalized inclusion. -/
@[reassoc, stacks 019I "transported normalized cochain inclusion naturality"]
theorem ι.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ ι V =
      ι U ≫ (alternatingCofaceMapComplex A).map f := by
  have h : functor.map f ≫ opposite.ι V =
      opposite.ι U ≫ DoldKan.alternatingCoface.opposite.complex.map f := by
    let g := (cosimplicialSimplicialEquiv A).functor.map f.op
    have hp := DoldKan.PInftyToNormalizedMooreComplex_naturality g
    change AlternatingFaceMapComplex.map g ≫
          PInftyToNormalizedMooreComplex
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U)) =
        PInftyToNormalizedMooreComplex
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V)) ≫
          NormalizedMooreComplex.map g at hp
    have hp' := congrArg Quiver.Hom.op hp.symm
    let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
    change
      F.map (NormalizedMooreComplex.map g).op ≫
          F.map (PInftyToNormalizedMooreComplex
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V))).op =
        F.map (PInftyToNormalizedMooreComplex
          ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U))).op ≫
          F.map (AlternatingFaceMapComplex.map g).op
    have hp'' := hp'
    simp only [op_comp] at hp''
    simpa only [F.map_comp] using congrArg (fun k => F.map k) hp''
  have h_inv : DoldKan.alternatingCoface.opposite.complex.map f ≫
      (DoldKan.alternatingCoface.opposite.appIso V).inv =
      (DoldKan.alternatingCoface.opposite.appIso U).inv ≫
        (alternatingCofaceMapComplex A).map f := by
    apply (cancel_mono (DoldKan.alternatingCoface.opposite.appIso V).hom).1
    simp only [Category.assoc]
    rw [DoldKan.alternatingCoface.opposite.appIso.naturality]
    simp
  simp only [ι]
  rw [← Category.assoc, h, Category.assoc, h_inv]
  simp only [Category.assoc]

/-- The transported normalized inclusions form a natural transformation to alternating
cochains. -/
@[stacks 019I "transported normalized cochain inclusion natural transformation"]
def ι.natTrans : functor ⟶ alternatingCofaceMapComplex A where
  app U := ι U
  naturality _ _ f := ι.naturality f

/-- The transported normalized inclusion natural transformation has component `ι U`. -/
@[simp, stacks 019I "transported normalized inclusion natural transformation component"]
theorem ι.natTrans.app (U : CosimplicialObject A) :
    (ι.natTrans (A := A)).app U = ι U := rfl

/-- The degree-`n` component of the transported normalized projection is the unopposite simplicial
normalized inclusion. -/
@[simp, stacks 019I "transported normalized cochain projection component"]
theorem π.f (U : CosimplicialObject A) (n : ℕ) :
    (π U).f n = ((inclusionOfMooreComplexMap U.op).f n).unop := by
  change 𝟙 _ ≫ ((inclusionOfMooreComplexMap U.op).f n).unop = _
  simp only [Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The transported projection kills the positive cofaces (the last coface is included).
This is the dual of the higher-face kernel definition of normalized Moore chains. -/
@[reassoc] theorem δ_succ_comp_π (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    U.δ i.succ ≫ (π U).f (n + 1) = 0 := by
  have h : (NormalizedMooreComplex.objX U.op (n + 1)).arrow ≫
      SimplicialObject.δ U.op i.succ = 0 := by
    simp only [NormalizedMooreComplex.objX_add_one]
    rw [← Subobject.factorThru_arrow _ _
        (Subobject.finset_inf_arrow_factors Finset.univ _ i (by simp)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  rw [π.f, inclusionOfMooreComplexMap_f]
  have hh := congrArg Quiver.Hom.unop h
  simp only [unop_comp, unop_zero] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- After reversal, it is precisely the first cofaces of the original object that vanish. -/
@[reassoc] theorem first_coface_comp_reversed_π (U : CosimplicialObject A)
    (n : ℕ) (i : Fin (n + 1)) :
    U.δ i.castSucc ≫ (π (DoldKan.reversal.obj U)).f (n + 1) = 0 := by
  simpa only [DoldKan.reversal.δ, Fin.rev_succ, Fin.rev_rev] using
    δ_succ_comp_π (DoldKan.reversal.obj U) n i.rev

/-- Naturality of the transported normalized projection. -/
@[reassoc, stacks 019I "transported normalized cochain projection naturality"]
theorem π.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ π V =
      π U ≫ functor.map f := by
  have h : DoldKan.alternatingCoface.opposite.complex.map f ≫ opposite.π V =
      opposite.π U ≫ functor.map f := by
    let g := (cosimplicialSimplicialEquiv A).functor.map f.op
    have hi := (AlgebraicTopology.inclusionOfMooreComplex Aᵒᵖ).naturality g
    have hi' := congrArg Quiver.Hom.op hi.symm
    let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
    change
      F.map ((alternatingFaceMapComplex Aᵒᵖ).map g).op ≫
          F.map ((AlgebraicTopology.inclusionOfMooreComplex Aᵒᵖ).app
            ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op V))).op =
        F.map ((AlgebraicTopology.inclusionOfMooreComplex Aᵒᵖ).app
          ((cosimplicialSimplicialEquiv A).functor.obj (Opposite.op U))).op ≫
          F.map ((AlgebraicTopology.normalizedMooreComplex Aᵒᵖ).map g).op
    simpa only [op_comp, F.map_comp] using congrArg (fun k => F.map k) hi'
  simp only [π]
  rw [← Category.assoc,
    DoldKan.alternatingCoface.opposite.appIso.naturality, Category.assoc, h]
  simp only [Category.assoc]

/-- The transported normalized projections form a natural transformation from alternating
cochains. -/
@[stacks 019I "transported normalized cochain projection natural transformation"]
def π.natTrans : alternatingCofaceMapComplex A ⟶ functor where
  app U := π U
  naturality _ _ f := π.naturality f

/-- The transported normalized projection natural transformation has component `π U`. -/
@[simp, stacks 019I "transported normalized projection natural transformation component"]
theorem π.natTrans.app (U : CosimplicialObject A) :
    (π.natTrans (A := A)).app U = π U := rfl

/-- The transported normalized inclusion is a section of the transported normalized
projection. -/
@[reassoc, stacks 019I "transported normalized cochain retract law"]
theorem ι_comp_π (U : CosimplicialObject A) :
    ι U ≫ π U = 𝟙 (normalizedMooreCochainComplex U) := by
  simp only [ι, π, Category.assoc, Iso.inv_hom_id_assoc]
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  change F.map (PInftyToNormalizedMooreComplex U.op).op ≫
      F.map (inclusionOfMooreComplexMap U.op).op = 𝟙 _
  have hcomp :
      (PInftyToNormalizedMooreComplex U.op).op ≫
          (inclusionOfMooreComplexMap U.op).op =
        (inclusionOfMooreComplexMap U.op ≫
          PInftyToNormalizedMooreComplex U.op).op := by
    simp only [op_comp]
    rfl
  rw [← F.map_comp, hcomp]
  have hs := (DoldKan.splitMonoInclusionOfMooreComplexMap (U.op)).id
  change inclusionOfMooreComplexMap U.op ≫
      PInftyToNormalizedMooreComplex U.op = 𝟙 _ at hs
  rw [congrArg Quiver.Hom.op hs]
  change F.map (𝟙 _) = 𝟙 _
  rw [F.map_id]

/-- A transported normalized Moore inclusion component, equipped with its retraction. -/
@[stacks 019I "transported normalized cochain component split monomorphism"]
def ι.appSplitMono (U : CosimplicialObject A) : SplitMono (ι U) where
  retraction := π U
  id := ι_comp_π U

/-- Every transported normalized Moore inclusion component is canonically split. -/
@[instance, stacks 019I "transported normalized cochain component split monomorphism instance"]
theorem ι.appIsSplitMono (U : CosimplicialObject A) : IsSplitMono (ι U) :=
  ⟨⟨ι.appSplitMono U⟩⟩

/-- A transported normalized Moore projection component, equipped with its section. -/
@[stacks 019I "transported normalized cochain component split epimorphism"]
def π.appSplitEpi (U : CosimplicialObject A) : SplitEpi (π U) where
  section_ := ι U
  id := ι_comp_π U

/-- Every transported normalized Moore projection component is canonically split. -/
@[instance, stacks 019I "transported normalized cochain component split epimorphism instance"]
theorem π.appIsSplitEpi (U : CosimplicialObject A) : IsSplitEpi (π U) :=
  ⟨⟨π.appSplitEpi U⟩⟩

/-- The transported normalized inclusion and projection form a natural retract. -/
@[reassoc, stacks 019I "transported normalized cochain natural retract law"]
theorem ι.natTrans_comp_π :
    ι.natTrans (A := A) ≫ π.natTrans (A := A) = 𝟙 (functor (A := A)) := by
  apply NatTrans.ext
  funext U
  exact ι_comp_π U

namespace ι

/-- The natural transported normalized Moore inclusion, equipped with its retraction. -/
@[stacks 019I "transported normalized cochain natural split monomorphism"]
def splitMono : SplitMono (natTrans (A := A)) where
  retraction := π.natTrans (A := A)
  id := normalizedMooreCochainComplex.ι.natTrans_comp_π (A := A)

/-- The natural transported normalized Moore inclusion is canonically split. -/
@[instance, stacks 019I "transported normalized cochain natural split monomorphism instance"]
theorem isSplitMono : IsSplitMono (natTrans (A := A)) :=
  ⟨⟨splitMono⟩⟩

end ι

namespace π

/-- The natural transported normalized Moore projection, equipped with its section. -/
@[stacks 019I "transported normalized cochain natural split epimorphism"]
def splitEpi : SplitEpi (natTrans (A := A)) where
  section_ := ι.natTrans (A := A)
  id := normalizedMooreCochainComplex.ι.natTrans_comp_π (A := A)

/-- The natural transported normalized Moore projection is canonically split. -/
@[instance, stacks 019I "transported normalized cochain natural split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (natTrans (A := A)) :=
  ⟨⟨splitEpi⟩⟩

end π

end normalizedMooreCochainComplex

end CategoryTheory.CosimplicialObject
