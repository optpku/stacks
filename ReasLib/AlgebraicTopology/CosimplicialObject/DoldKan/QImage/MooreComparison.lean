module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Moore
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical normalized quotient versus transported Moore cochains

The historical `QInfty` quotient comparison remains under `transported.moore`. The default
comparison uses the actual first-coface quotient and Moore cochains after signed reversal.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported.moore

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false in
/-- The transported Moore projection annihilates the canonical degenerate image. -/
@[reassoc, stacks 019I "canonical degenerate image vanishes in transported Moore cochains"]
theorem degenerate_ι_comp_π (U : CosimplicialObject A) :
    DoldKan.degenerate.ι U ≫ normalizedMooreCochainComplex.π U = 0 := by
  let X : SimplicialObject Aᵒᵖ := U.op
  have h : inclusionOfMooreComplexMap X ≫ QInfty.toImage X = 0 := by
    apply (cancel_mono (QInfty.fromImage X)).1
    simp only [Category.assoc, zero_comp]
    rw [QInfty.toImage_comp_fromImage X]
    change inclusionOfMooreComplexMap X ≫ (𝟙 _ - PInfty) = 0
    dsimp only [alternatingFaceMapComplex]
    rw [Preadditive.comp_sub, Category.comp_id,
      inclusionOfMooreComplexMap_comp_PInfty, sub_self]
  simp only [DoldKan.degenerate.ι, normalizedMooreCochainComplex.π,
    Category.assoc, Iso.inv_hom_id_assoc]
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  change F.map (QInfty.toImage X).op ≫
    F.map (inclusionOfMooreComplexMap X).op = 0
  have hop := congrArg Quiver.Hom.op h
  have hm := congrArg (fun k => F.map k) hop
  simpa only [op_comp, F.map_comp, op_zero, F.map_zero] using hm

/-- The comparison from transported Moore cochains to the canonical normalized quotient. -/
@[stacks 019I "transported Moore to canonical normalized quotient comparison"]
noncomputable def hom (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ⟶ DoldKan.degenerate.normalized.transported.obj U :=
  normalizedMooreCochainComplex.ι U ≫ DoldKan.degenerate.normalized.transported.π U

/-- The comparison from the canonical normalized quotient to transported Moore cochains. -/
@[stacks 019I "canonical normalized quotient to transported Moore comparison"]
noncomputable def inv (U : CosimplicialObject A) :
    DoldKan.degenerate.normalized.transported.obj U ⟶ normalizedMooreCochainComplex U :=
  DoldKan.degenerate.normalized.transported.desc U (normalizedMooreCochainComplex.π U)
    (degenerate_ι_comp_π U)

/-- Precomposing the inverse comparison recovers the transported Moore projection. -/
@[reassoc, stacks 019I "canonical normalized quotient to Moore projection formula"]
theorem π_comp_inv (U : CosimplicialObject A) :
    DoldKan.degenerate.normalized.transported.π U ≫ inv U =
      normalizedMooreCochainComplex.π U := by
  exact cokernel.π_desc _ _ _

/-- The Moore-to-quotient and quotient-to-Moore comparisons compose to the identity. -/
@[reassoc, stacks 019I "canonical Moore quotient comparison forward inverse law"]
theorem hom_comp_inv (U : CosimplicialObject A) : hom U ≫ inv U = 𝟙 _ := by
  rw [hom, Category.assoc, π_comp_inv, normalizedMooreCochainComplex.ι_comp_π]

set_option backward.isDefEq.respectTransparency false in
/-- The quotient-to-Moore and Moore-to-quotient comparisons compose to the identity. -/
@[reassoc, stacks 019I "canonical Moore quotient comparison inverse forward law"]
theorem inv_comp_hom (U : CosimplicialObject A) : inv U ≫ hom U = 𝟙 _ := by
  let X : SimplicialObject Aᵒᵖ := U.op
  have h : normalizedMooreCochainComplex.π U ≫ normalizedMooreCochainComplex.ι U +
      DoldKan.degenerate.ρ U ≫ DoldKan.degenerate.ι U = 𝟙 _ := by
    have hs := PInfty_add_QInfty (X := X)
    rw [← PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X,
      ← QInfty.toImage_comp_fromImage X] at hs
    apply HomologicalComplex.Hom.ext
    funext n
    have hn := congrArg Quiver.Hom.unop (HomologicalComplex.congr_hom hs n)
    dsimp only [normalizedMooreCochainComplex.π, normalizedMooreCochainComplex.ι,
      normalizedMooreCochainComplex.opposite.π, normalizedMooreCochainComplex.opposite.ι,
      DoldKan.degenerate.ρ, DoldKan.degenerate.ι, DoldKan.degenerate.opposite.ρ,
      DoldKan.degenerate.opposite.ι, HomologicalComplex.unopFunctor,
      DoldKan.alternatingCoface.opposite.appIso, HomologicalComplex.Hom.isoOfComponents,
      Iso.refl]
    dsimp only [alternatingFaceMapComplex, alternatingCofaceMapComplex,
      AlternatingFaceMapComplex.obj, AlternatingCofaceMapComplex.obj, X] at hn ⊢
    simp only [Quiver.Hom.unop_op, HomologicalComplex.add_f_apply,
      HomologicalComplex.comp_f, HomologicalComplex.id_f, unop_add, unop_comp,
      unop_id, Category.id_comp, Category.comp_id] at hn ⊢
    convert hn using 1
    · rfl
    · have hp := congrArg Quiver.Hom.unop
          (HomologicalComplex.congr_hom
            (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap U.op) n)
      simp only [HomologicalComplex.comp_f, unop_comp] at hp
      have hq := congrArg Quiver.Hom.unop
          (HomologicalComplex.congr_hom
            (QInfty.toImage_comp_fromImage (C := Aᵒᵖ) U.op) n)
      simp only [HomologicalComplex.comp_f, unop_comp] at hq
      have hid :
          (𝟙 (U.obj { len := n })) =
            𝟙 (Opposite.unop ((Functor.op U).obj (Opposite.op { len := n }))) := by
        rfl
      rw [hid]
      have hpid :
          ((PInfty (X := U.op)).f n).unop ≫
              𝟙 (Opposite.unop ((Functor.op U).obj (Opposite.op { len := n }))) =
            ((PInfty (X := U.op)).f n).unop := by
        simpa [Functor.op_obj] using
          (Category.comp_id (((PInfty (X := U.op)).f n).unop))
      have hqid :
          ((QInfty (X := U.op)).f n).unop ≫
              𝟙 (Opposite.unop ((Functor.op U).obj (Opposite.op { len := n }))) =
            ((QInfty (X := U.op)).f n).unop := by
        simpa [Functor.op_obj] using
          (Category.comp_id (((QInfty (X := U.op)).f n).unop))
      rw [← Category.assoc, hp, hpid]
      rw [← Category.assoc, hq, hqid]
    · rfl


  apply DoldKan.degenerate.normalized.transported.hom_ext U
  simp only [Category.comp_id, ← Category.assoc, π_comp_inv, hom]
  have hq := congrArg (fun k => k ≫ DoldKan.degenerate.normalized.transported.π U) h
  simpa only [Preadditive.add_comp, Category.assoc,
    DoldKan.degenerate.normalized.transported.degenerate_ι_comp_π U, comp_zero, add_zero,
    Category.id_comp] using hq

/-- The canonical normalized quotient is objectwise isomorphic to transported Moore cochains. -/
@[stacks 019I "canonical normalized quotient transported Moore comparison"]
noncomputable def iso (U : CosimplicialObject A) :
    normalizedMooreCochainComplex U ≅ DoldKan.degenerate.normalized.transported.obj U where
  hom := hom U
  inv := inv U
  hom_inv_id := hom_comp_inv U
  inv_hom_id := inv_comp_hom U

/-- The forward map of the canonical Moore comparison. -/
@[simp, stacks 019I "canonical Moore comparison forward map"]
theorem iso_hom (U : CosimplicialObject A) : (iso U).hom = hom U := rfl

/-- The inverse map of the canonical Moore comparison. -/
@[simp, stacks 019I "canonical Moore comparison inverse map"]
theorem iso_inv (U : CosimplicialObject A) : (iso U).inv = inv U := rfl

/-- The forward canonical Moore comparison is natural. -/
@[reassoc, stacks 019I "canonical Moore comparison forward naturality"]
theorem hom_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (normalizedMooreCochainComplex.functor (A := A)).map f ≫ hom V =
      hom U ≫ (DoldKan.degenerate.normalized.transported.functor (A := A)).map f := by
  simp only [hom, ← Category.assoc, normalizedMooreCochainComplex.ι.naturality]
  rw [Category.assoc, DoldKan.degenerate.normalized.transported.π.naturality (A := A)]
  simp only [Category.assoc]
  rfl

/-- The inverse canonical Moore comparison is natural. -/
@[reassoc, stacks 019I "canonical Moore comparison inverse naturality"]
theorem inv_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (DoldKan.degenerate.normalized.transported.functor (A := A)).map f ≫ inv V =
      inv U ≫ (normalizedMooreCochainComplex.functor (A := A)).map f := by
  let e : normalizedMooreCochainComplex.functor (A := A) ≅
      DoldKan.degenerate.normalized.transported.functor (A := A) :=
    NatIso.ofComponents (fun U ↦ iso U) (fun f ↦ hom_naturality f)
  exact e.inv.naturality f

/-- The canonical Moore comparisons assemble into a natural isomorphism. -/
@[stacks 019I "canonical normalized quotient Moore natural comparison"]
noncomputable def natIso :
    normalizedMooreCochainComplex.functor (A := A) ≅
      DoldKan.degenerate.normalized.transported.functor (A := A) :=
  NatIso.ofComponents (fun U ↦ iso U) (fun f ↦ hom_naturality f)

/-- The object component of the canonical Moore natural comparison. -/
@[simp, stacks 019I "canonical Moore natural comparison component"]
theorem natIso_app (U : CosimplicialObject A) :
    (natIso (A := A)).app U = iso U := rfl

namespace natIso

/-- The forward component of the canonical Moore natural comparison. -/
@[simp, stacks 019I "canonical Moore natural comparison forward component"]
theorem hom_app (U : CosimplicialObject A) :
    (natIso (A := A)).hom.app U = hom U := rfl

/-- The inverse component of the canonical Moore natural comparison. -/
@[simp, stacks 019I "canonical Moore natural comparison inverse component"]
theorem inv_app (U : CosimplicialObject A) :
    (natIso (A := A)).inv.app U = inv U := rfl

end natIso

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported.moore

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.moore

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The default source model compares to Moore cochains after signed simplex reversal. -/
def iso (U : CosimplicialObject A) :
    obj U ≅ normalizedMooreCochainComplex (reversal.obj U) :=
  sourceNormalized.cofaceQuotientIso U ≪≫ sourceNormalizedCochainComplex.reversedMoore.iso U

def natIso : functor (A := A) ≅ reversal.functor ⋙ normalizedMooreCochainComplex.functor :=
  sourceNormalized.cofaceQuotientNatIso ≪≫ sourceNormalizedCochainComplex.reversedMoore.natIso

@[reassoc] theorem π_comp_iso_hom (U : CosimplicialObject A) :
    π U ≫ (iso U).hom = (reversal.iso U).hom ≫
      normalizedMooreCochainComplex.π (reversal.obj U) := by
  change sourceNormalized.projection U ≫
      ((sourceNormalized.cofaceQuotientIso U).hom ≫
        (sourceNormalizedCochainComplex.reversedMoore.iso U).hom) =
    sourceNormalizedCochainComplex.reversedMoore.projection U
  calc
    _ = (sourceNormalized.projection U ≫ (sourceNormalized.cofaceQuotientIso U).hom) ≫
        (sourceNormalizedCochainComplex.reversedMoore.iso U).hom := (Category.assoc _ _ _).symm
    _ = sourceNormalizedCochainComplex.quotientMap U ≫
        (sourceNormalizedCochainComplex.reversedMoore.iso U).hom :=
      congrArg (fun g => g ≫ (sourceNormalizedCochainComplex.reversedMoore.iso U).hom)
        (sourceNormalized.projection_cofaceQuotientIso_hom U)
    _ = sourceNormalizedCochainComplex.quotientMap U ≫
        sourceNormalizedCochainComplex.reversedMoore.toMoore U :=
      congrArg (fun g => sourceNormalizedCochainComplex.quotientMap U ≫ g)
        (sourceNormalizedCochainComplex.reversedMoore.iso_hom U)
    _ = _ := sourceNormalizedCochainComplex.reversedMoore.quotientMap_comp_toMoore U

@[simp] theorem natIso_app (U : CosimplicialObject A) :
    (natIso (A := A)).app U = iso U := rfl

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.moore
