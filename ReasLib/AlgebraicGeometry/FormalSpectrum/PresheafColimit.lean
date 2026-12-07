module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Order.Directed
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.FormalSpectrum.WeakIdeal
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram

/-!
# Auxiliary presheaf colimits along weak ideals of definition

This file constructs the colimit of `yoneda.obj (Spec(A ⧸ I))` in presheaves,
as `I` runs over weak ideals of definition. This auxiliary colimit need not be
a sheaf: compatible local sections on a non-quasi-compact scheme need not
factor through a common quotient stage.

The formal spectrum is instead the fppf-sheaf colimit defined in
`ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit`. Its comparison with the
sheafification of this presheaf is `spf_iso_sheafify_presheafColimit`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The maximal ideal, viewed as a weak ideal of definition once that property
is supplied. -/
def WeakIdealOfDefinition.maximal {A : Type u} [CommRing A] [IsLocalRing A]
    [TopologicalSpace A]
    (h : TopologicalRing.Ideal.IsWeakIdealOfDefinition (maximalIdeal A)) :
    WeakIdealOfDefinition A :=
  WeakIdealOfDefinition.of (maximalIdeal A) h

/-- The bundled maximal ideal recovers `maximalIdeal A` and the supplied
weak-ideal property. -/
theorem WeakIdealOfDefinition.maximal_spec {A : Type u} [CommRing A] [IsLocalRing A]
    [TopologicalSpace A]
    (h : TopologicalRing.Ideal.IsWeakIdealOfDefinition (maximalIdeal A)) :
    (WeakIdealOfDefinition.maximal h).ideal = maximalIdeal A ∧
      TopologicalRing.Ideal.IsWeakIdealOfDefinition
        (WeakIdealOfDefinition.maximal h).ideal :=
  ⟨rfl, h⟩

namespace PresheafFormalSpectrum

/-- The auxiliary, unsheafified colimit of the weak-ideal quotient spectra over `S`.
The formal spectrum is its fppf sheafification, not this presheaf itself. -/
def spf (A : Type u) [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsWeaklyAdmissibleRing A] {S : Scheme.{u}}
    (structureHom : Spec (.of A) ⟶ S) : (Over S)ᵒᵖ ⥤ Type u :=
  colimit (thickenings A structureHom ⋙ yoneda)

/-- A directed diagram of affine stages with thickening transitions whose
presheaf Yoneda colimit is `X`. This auxiliary condition does not include the
sheaf property required of an affine formal algebraic space. -/
def IsDirectedAffineYonedaColimit {S : Scheme.{u}} {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) (X : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  IsDirected Λ (· ≤ ·) ∧
    (∀ I, IsAffine (D.obj I).left) ∧
      (∀ {I J : Λ} (f : I ⟶ J), IsThickening (D.map f).left) ∧
        ∃ c : Cocone (D ⋙ yoneda), c.pt = X ∧ Nonempty (IsColimit c)

/-- The residue-field stage maps into the auxiliary presheaf colimit when the
maximal ideal is a weak ideal of definition. Sheafification gives its map into
the formal spectrum. -/
def specResidue (A : Type u) [CommRing A] [IsLocalRing A] [TopologicalSpace A]
    [TopologicalRing.IsWeaklyAdmissibleRing A] {S : Scheme.{u}}
    (structureHom : Spec (.of A) ⟶ S)
    (h : TopologicalRing.Ideal.IsWeakIdealOfDefinition (maximalIdeal A)) :
    yoneda.obj (stage A structureHom (WeakIdealOfDefinition.maximal h)) ⟶
      spf A structureHom :=
  colimit.ι (thickenings A structureHom ⋙ yoneda) (WeakIdealOfDefinition.maximal h)

/-- The stage at the maximal ideal is `Spec` of the residue field. -/
theorem stage_maximal_left (A : Type u) [CommRing A] [IsLocalRing A] [TopologicalSpace A]
    {S : Scheme.{u}} (structureHom : Spec (.of A) ⟶ S)
    (h : TopologicalRing.Ideal.IsWeakIdealOfDefinition (maximalIdeal A)) :
    (stage A structureHom (WeakIdealOfDefinition.maximal h)).left =
      Spec (.of (ResidueField A)) :=
  sorry

end PresheafFormalSpectrum

end AlgebraicGeometry.AffineFormalAlgebraicSpace
