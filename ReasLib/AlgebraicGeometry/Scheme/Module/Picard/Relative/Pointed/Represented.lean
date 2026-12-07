module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Pointed
public import ReasLib.CategoryTheory.RepresentablePresheaf

/-! Representing pointed normalization by Yoneda. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

variable {S : Scheme.{u}} {X : Over S}

/-- The scheme map induced by pointed normalization between two explicit Picard
representations.  It is defined by the representable-presheaf Yoneda equivalence. -/
noncomputable def pointedNormalizationMap
    (P : Pointed X) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {Y Z : Over S}
    (RY : (functor X).obj.RepresentableBy Y)
    (RZ : (functor X).obj.RepresentableBy Z) : Y ⟶ Z :=
  RY.map RZ (Pointed.normalizeNat P)

/-- The Yoneda calculation characterizing the represented pointed normalization map. -/
theorem pointedNormalizationMap_homEquiv
    (P : Pointed X) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {Y Z : Over S}
    (RY : (functor X).obj.RepresentableBy Y)
    (RZ : (functor X).obj.RepresentableBy Z) (f : Y ⟶ Y) :
    RZ.homEquiv (f ≫ pointedNormalizationMap P RY RZ) =
      (Pointed.normalizeNat P).app (op Y) (RY.homEquiv f) := by
  exact RY.homEquiv_map RZ (Pointed.normalizeNat P) f

/-- With the canonical representing object, the explicit map is the unique scheme
map whose Yoneda section is the normalized universal section. -/
noncomputable def representedPointedNormalization
    (P : Pointed X) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [(functor X).obj.IsRepresentable] : (scheme X) ⟶ (scheme X) :=
  pointedNormalizationMap P (schemeRepresentation X) (schemeRepresentation X)

theorem representedPointedNormalization_homEquiv
    (P : Pointed X) [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    [(functor X).obj.IsRepresentable] :
    (schemeRepresentation X).homEquiv (representedPointedNormalization P) =
      (Pointed.normalizeNat P).app (op (scheme X))
        ((schemeRepresentation X).homEquiv (𝟙 (scheme X))) := by
  exact pointedNormalizationMap_homEquiv P (schemeRepresentation X)
    (schemeRepresentation X) (𝟙 (scheme X))

end AlgebraicGeometry.RelativePicard
