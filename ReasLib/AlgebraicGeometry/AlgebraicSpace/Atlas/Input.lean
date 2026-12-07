module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-! # Étale atlases of algebraic spaces

An algebraic space admits a scheme over the base whose morphism to the space is
representable étale and locally surjective for the étale topology. We fix such
an atlas and record these properties.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.AtlasInput

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The supplied atlas when available; otherwise the legacy choice from algebraicity. -/
def presentation : AtlasPresentation X.functorOfPoints :=
  match X.storedAtlas with
  | some atlas => atlas
  | none =>
    { scheme := X.atlas.choose
      map := X.atlas.choose_spec.choose
      representableEtale := X.atlas.choose_spec.choose_spec.1
      locallySurjective := X.atlas.choose_spec.choose_spec.2 }

/-- The scheme over the base underlying the stored (or chosen) étale atlas. -/
def scheme : Over S := (presentation X).scheme

/-- The morphism from the chosen atlas scheme to the algebraic space. -/
def map : ofOver (scheme X) ⟶ X := (presentation X).map

/-- The chosen atlas morphism is representable étale. -/
theorem representableEtale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (map X) :=
  (presentation X).representableEtale

/-- The chosen atlas morphism is locally surjective for the étale topology. -/
theorem locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (map X) :=
  (presentation X).locallySurjective

/-- Reading an explicitly supplied atlas retains the entire presentation. -/
@[simp]
theorem presentation_ofFunctorWithAtlas
    (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (hΔ : yoneda.relativelyRepresentable (CategoryTheory.Limits.diag F))
    (a : AtlasPresentation F) :
    presentation (ofFunctorWithAtlas F hF hΔ a) = a := rfl

end AlgebraicGeometry.AlgebraicSpace.AtlasInput
