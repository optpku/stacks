module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of normalized quotient models

The historical comparison of the degreewise transported quotient with the `QInfty` quotient
is retained under `transported.comparison`. The default comparison uses the two actual sections
on their common codegeneracy kernel, with both projector coordinates explicit.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hZ : HasZeroObject Aᵒᵖ] [hB : HasBinaryCoproducts Aᵒᵖ]
variable [hA : HasImages Aᵒᵖ] [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]
variable [hC : HasCokernels (CochainComplex A ℕ)]

include hZ hB hA hI hC

namespace DoldKan.degenerate.normalized.transported.comparison

variable (U : CosimplicialObject A)

section StrongImage

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hE

/-- The source-facing degenerate inclusion is annihilated by the canonical normalized quotient. -/
@[reassoc (attr := simp), stacks 019I
  "source degenerate inclusion vanishes in the canonical quotient"]
theorem hom_zero :
    degenerateCochainComplex.ι U ≫ DoldKan.degenerate.normalized.transported.π U = 0 := by
  rw [← DoldKan.degenerate.comparison.hom_comp_ι U, Category.assoc,
    DoldKan.degenerate.normalized.transported.degenerate_ι_comp_π, comp_zero]

/-- The canonical image inclusion is annihilated by the source-facing normalized quotient. -/
@[reassoc (attr := simp), stacks 019I
  "canonical degenerate inclusion vanishes in the source quotient"]
theorem inv_zero :
    DoldKan.degenerate.ι U ≫ normalizedCochainComplex.π U = 0 := by
  rw [← DoldKan.degenerate.comparison.inv_comp_ι U, Category.assoc,
    normalizedCochainComplex.degenerate_ι_comp_π, comp_zero]

/-- The forward normalized-quotient comparison induced by the canonical quotient map. -/
@[stacks 019I "forward normalized cochain quotient comparison"]
noncomputable def hom :
    normalizedCochainComplex U ⟶ DoldKan.degenerate.normalized.transported.obj U :=
  normalizedCochainComplex.desc U
    (DoldKan.degenerate.normalized.transported.π U) (hom_zero U)

/-- The inverse normalized-quotient comparison induced by the source-facing quotient map. -/
@[stacks 019I "inverse normalized cochain quotient comparison"]
noncomputable def inv :
    DoldKan.degenerate.normalized.transported.obj U ⟶ normalizedCochainComplex U :=
  DoldKan.degenerate.normalized.transported.desc U
    (normalizedCochainComplex.π U) (inv_zero U)

/-- Precomposing the forward comparison with the source quotient recovers the canonical quotient
map. -/
@[reassoc, stacks 019I "forward normalized quotient comparison formula"]
theorem π_comp_hom :
    normalizedCochainComplex.π U ≫ hom U =
      DoldKan.degenerate.normalized.transported.π U := by
  exact normalizedCochainComplex.π_desc U _ _

/-- Precomposing the inverse comparison with the canonical quotient recovers the source quotient
map. -/
@[reassoc, stacks 019I "inverse normalized quotient comparison formula"]
theorem π_comp_inv :
    DoldKan.degenerate.normalized.transported.π U ≫ inv U =
      normalizedCochainComplex.π U := by
  exact DoldKan.degenerate.normalized.transported.π_desc U _ _

/-- The forward and inverse normalized-quotient comparisons compose to the identity. -/
@[reassoc (attr := simp), stacks 019I "forward-inverse normalized quotient comparison"]
theorem hom_comp_inv : hom U ≫ inv U = 𝟙 _ := by
  apply normalizedCochainComplex.hom_ext U
  rw [← Category.assoc, π_comp_hom, π_comp_inv, Category.comp_id]

/-- The inverse and forward normalized-quotient comparisons compose to the identity. -/
@[reassoc (attr := simp), stacks 019I "inverse-forward normalized quotient comparison"]
theorem inv_comp_hom : inv U ≫ hom U = 𝟙 _ := by
  apply DoldKan.degenerate.normalized.transported.hom_ext U
  rw [← Category.assoc, π_comp_inv, π_comp_hom, Category.comp_id]

/-- The objectwise comparison is the canonical pair of cokernel descents from their common
alternating-cochain source. -/
@[stacks 019I "normalized cochain comparison with the canonical image quotient"]
noncomputable def iso :
    normalizedCochainComplex U ≅ DoldKan.degenerate.normalized.transported.obj U where
  hom := hom U
  inv := inv U
  hom_inv_id := hom_comp_inv U
  inv_hom_id := inv_comp_hom U

/-- The forward map of the objectwise normalized-quotient isomorphism is the canonical cokernel
descent. -/
@[simp, stacks 019I "forward map of the normalized cochain comparison"]
theorem iso.hom : (iso U).hom = hom U := rfl

/-- The inverse map of the objectwise normalized-quotient isomorphism is the source-facing
cokernel descent. -/
@[simp, stacks 019I "inverse map of the normalized cochain comparison"]
theorem iso.inv : (iso U).inv = inv U := rfl

/-- The comparison identifies the two quotient maps from alternating cochains. -/
@[reassoc (attr := simp), stacks 019I "normalized cochain comparison quotient formula"]
theorem π_comp_iso :
    normalizedCochainComplex.π U ≫ (iso U).hom = DoldKan.degenerate.normalized.transported.π U := by
  rw [iso.hom]
  exact π_comp_hom U

/-- The inverse comparison carries the canonical image quotient map to the source-facing
normalized quotient map. -/
@[reassoc (attr := simp), stacks 019I "canonical image quotient comparison quotient formula"]
theorem π_comp_iso_inv :
    DoldKan.degenerate.normalized.transported.π U ≫ (iso U).inv = normalizedCochainComplex.π U := by
  rw [iso.inv]
  exact π_comp_inv U

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

/-- The forward quotient comparison is natural in the cosimplicial object. -/
@[reassoc, stacks 019I "forward normalized quotient comparison naturality"]
theorem hom.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedCochainComplex.functor.map f ≫ hom V =
      hom U ≫ DoldKan.degenerate.normalized.transported.functor.map f := by
  apply normalizedCochainComplex.hom_ext U
  calc
    normalizedCochainComplex.π U ≫
        (normalizedCochainComplex.functor.map f ≫ hom V) =
      ((alternatingCofaceMapComplex A).map f ≫
        normalizedCochainComplex.π V) ≫ hom V := by
          rw [← Category.assoc, ← normalizedCochainComplex.π.naturality f]
    _ = (alternatingCofaceMapComplex A).map f ≫
        DoldKan.degenerate.normalized.transported.π V := by
          rw [Category.assoc, π_comp_hom]
    _ = DoldKan.degenerate.normalized.transported.π U ≫
        DoldKan.degenerate.normalized.transported.functor.map f :=
          DoldKan.degenerate.normalized.transported.π.naturality f
    _ = (normalizedCochainComplex.π U ≫ hom U) ≫
        DoldKan.degenerate.normalized.transported.functor.map f := by
          rw [π_comp_hom]
    _ = normalizedCochainComplex.π U ≫
        (hom U ≫ DoldKan.degenerate.normalized.transported.functor.map f) := by
          rw [Category.assoc]

/-- The inverse quotient comparison is natural in the cosimplicial object. -/
@[reassoc, stacks 019I "inverse normalized quotient comparison naturality"]
theorem inv.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    DoldKan.degenerate.normalized.transported.functor.map f ≫ inv V =
      inv U ≫ normalizedCochainComplex.functor.map f := by
  apply DoldKan.degenerate.normalized.transported.hom_ext U
  calc
    DoldKan.degenerate.normalized.transported.π U ≫
        (DoldKan.degenerate.normalized.transported.functor.map f ≫ inv V) =
      (DoldKan.degenerate.normalized.transported.π U ≫
        DoldKan.degenerate.normalized.transported.functor.map f) ≫ inv V := by
          rw [Category.assoc]
    _ = ((alternatingCofaceMapComplex A).map f ≫
        DoldKan.degenerate.normalized.transported.π V) ≫ inv V := by
          exact congrArg (fun g => g ≫ inv V)
            (DoldKan.degenerate.normalized.transported.π.naturality f).symm
    _ = (alternatingCofaceMapComplex A).map f ≫
        normalizedCochainComplex.π V := by
          rw [Category.assoc, π_comp_inv]
    _ = normalizedCochainComplex.π U ≫
        normalizedCochainComplex.functor.map f :=
          normalizedCochainComplex.π.naturality f
    _ = (DoldKan.degenerate.normalized.transported.π U ≫ inv U) ≫
        normalizedCochainComplex.functor.map f := by
          rw [π_comp_inv]
    _ = DoldKan.degenerate.normalized.transported.π U ≫
        (inv U ≫ normalizedCochainComplex.functor.map f) := by
          rw [Category.assoc]

/-- The objectwise normalized-quotient comparisons are natural in the cosimplicial object. -/
@[reassoc, stacks 019I "normalized cochain comparison naturality"]
theorem natIso.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedCochainComplex.functor.map f ≫ (iso V).hom =
      (iso U).hom ≫ DoldKan.degenerate.normalized.transported.functor.map f := by
  rw [iso.hom, iso.hom]
  exact hom.naturality f

/-- The objectwise normalized-quotient comparisons assemble into a natural isomorphism. -/
@[stacks 019I "normalized cochain comparison natural isomorphism"]
noncomputable def natIso :
    normalizedCochainComplex.functor (A := A) ≅ DoldKan.degenerate.normalized.transported.functor :=
  NatIso.ofComponents (fun U ↦ iso U) (fun f ↦ natIso.naturality f)

/-- The component of the normalized-quotient natural isomorphism is the objectwise comparison. -/
@[simp, stacks 019I "normalized cochain comparison natural isomorphism component"]
theorem natIso.app (U : CosimplicialObject A) :
    (natIso (A := A)).app U = iso U := rfl

/-- The forward component of the natural normalized-quotient comparison is the objectwise
forward comparison. -/
@[simp, stacks 019I "forward component of the normalized cochain comparison"]
theorem natIso.hom_app (U : CosimplicialObject A) :
    (natIso (A := A)).hom.app U = (iso U).hom := rfl

/-- The inverse component of the natural normalized-quotient comparison is the objectwise
inverse comparison. -/
@[simp, stacks 019I "inverse component of the normalized cochain comparison"]
theorem natIso.inv_app (U : CosimplicialObject A) :
    (natIso (A := A)).inv.app U = (iso U).inv := rfl

end Functorial

end StrongImage

end DoldKan.degenerate.normalized.transported.comparison

end CategoryTheory.CosimplicialObject

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.comparison

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false

/-- The transported projector fixes the image of the source section. -/
@[reassoc] theorem sourceSection_comp_transportedProjector (U : CosimplicialObject A) :
    ι U ≫ transported.complement U = ι U := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (ι U).f n ≫ (transported.complement U).f n = (ι U).f n
  erw [transported.complement_f,
    ← normalizedMooreCochainComplex.projector_f]
  apply normalizedMooreCochainComplex.comp_projector_eq_self
  cases n with
  | zero => trivial
  | succ n => exact ι_comp_σ U n

/-- The source projector fixes the image of the transported section. -/
@[reassoc] theorem transportedSection_comp_sourceProjector (U : CosimplicialObject A) :
    transported.ι U ≫ projector U = transported.ι U := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (transported.ι U).f n ≫ (sourceNormalized.sourceProjector U).f n =
    (transported.ι U).f n
  erw [sourceNormalized.sourceProjector_eq,
    sourceNormalizedCochainComplex.reversedMoore.projector_f]
  apply normalizedMooreCochainComplex.comp_projector_eq_self (reversal.obj U)
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    rw [reversal.σ]
    exact transported.ι_comp_σ U n i.rev

/-- The comparison uses the actual source section before the historical quotient. -/
def hom (U : CosimplicialObject A) : obj U ⟶ transported.obj U :=
  ι U ≫ transported.π U

/-- Its inverse uses the actual historical section before the source quotient. -/
def inv (U : CosimplicialObject A) : transported.obj U ⟶ obj U :=
  transported.ι U ≫ π U

@[reassoc (attr := simp)] theorem hom_comp_inv (U : CosimplicialObject A) :
    hom U ≫ inv U = 𝟙 _ := by
  rw [hom, inv, Category.assoc, ← Category.assoc (transported.π U),
    transported.π_comp_ι, ← Category.assoc, sourceSection_comp_transportedProjector,
    ι_comp_π]

@[reassoc (attr := simp)] theorem inv_comp_hom (U : CosimplicialObject A) :
    inv U ≫ hom U = 𝟙 _ := by
  rw [hom, inv, Category.assoc, ← Category.assoc (π U), π_comp_ι,
    ← Category.assoc, transportedSection_comp_sourceProjector, transported.ι_comp_π]

/-- The two quotient models are isomorphic via their sections on the common kernel. -/
def iso (U : CosimplicialObject A) : obj U ≅ transported.obj U where
  hom := hom U
  inv := inv U
  hom_inv_id := hom_comp_inv U
  inv_hom_id := inv_comp_hom U

/-- The source coordinate contains the source projector; the bare projections differ. -/
@[reassoc] theorem source_π_comp_hom (U : CosimplicialObject A) :
    π U ≫ (iso U).hom = projector U ≫ transported.π U := by
  exact (Category.assoc _ _ _).symm

/-- The inverse coordinate contains the transported projector. -/
@[reassoc] theorem transported_π_comp_inv (U : CosimplicialObject A) :
    transported.π U ≫ (iso U).inv = transported.complement U ≫ π U := by
  change transported.π U ≫ (transported.ι U ≫ π U) = _
  rw [← Category.assoc, transported.π_comp_ι]

@[reassoc] theorem hom_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ hom V = hom U ≫ transported.functor.map f := by
  erw [hom, hom, ← Category.assoc, ι.naturality, Category.assoc, transported.π.naturality]
  simp only [Category.assoc]

def natIso : functor (A := A) ≅ transported.functor :=
  NatIso.ofComponents iso (fun f => hom_naturality f)

@[reassoc] theorem inv_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    transported.functor.map f ≫ inv V = inv U ≫ functor.map f :=
  (natIso (A := A)).inv.naturality f

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.comparison
