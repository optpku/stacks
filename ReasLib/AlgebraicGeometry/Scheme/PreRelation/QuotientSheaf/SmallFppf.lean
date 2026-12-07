module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleQuotient

/-!
# The Type-u fppf quotient owner

For an étale equivalence relation the small étale quotient already has fppf
descent. We retain its actual presheaf and quotient projection, bundling the
fppf sheaf law separately. In particular, no comparison isomorphism or choice
of a representative supplies the underlying data.

The fppf descent and global diagonal laws currently use the named theorems in
`EtaleQuotient`; their outstanding proofs belong to the descent layer.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

variable {S : Scheme.{u}} {U : Over S}

/-- The canonical Type-`u` fppf quotient of a scheme étale equivalence relation.
Its data is the small étale quotient; fppf descent is a proof field. -/
def smallFppfQuotientSheaf (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨P.smallEtaleQuotientSheaf.obj, P.smallEtaleQuotientSheaf_isFppfSheaf⟩

/-- Passing to the fppf owner does not change the underlying presheaf. -/
@[simp]
theorem smallFppfQuotientSheaf_obj (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.smallFppfQuotientSheaf.obj = P.smallEtaleQuotientSheaf.obj := rfl

/-- The canonical owner satisfies fppf descent. -/
theorem smallFppfQuotientSheaf_isSheaf (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) P.smallFppfQuotientSheaf.obj :=
  P.smallFppfQuotientSheaf.property

/-- The unit is the actual small étale sheafification unit. -/
def toSmallFppfQuotientSheaf (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.quotientPresheaf ⟶ P.smallFppfQuotientSheaf.obj :=
  P.toSmallEtaleQuotientSheaf

/-- The canonical quotient projection into the Type-`u` fppf owner. -/
def smallFppfQuotientSheafMk (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    yoneda.obj U ⟶ P.smallFppfQuotientSheaf.obj :=
  P.quotientMk ≫ P.toSmallFppfQuotientSheaf

/-- The quotient projection retains the source-side étale projection definitionally. -/
@[simp]
theorem smallFppfQuotientSheafMk_eq (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.smallFppfQuotientSheafMk = P.smallEtaleQuotientSheafMk := rfl

/-- A represented point gives its quotient class in the local identity section.
This fixes the source-side section without a universe comparison. -/
theorem smallFppfQuotientSheafMk_app (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
    (T : Over S) (a : T ⟶ U) :
    P.smallFppfQuotientSheafMk.app (op T) a =
      EtaleSheafification.unitSection P.quotientPresheaf T (Quot.mk (P.pointRel T) a) :=
  rfl

/-- The quotient projection equalizes the two specified relation projections. -/
@[reassoc]
theorem smallFppfQuotientSheafMk_s_eq_t (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    yoneda.map P.s ≫ P.smallFppfQuotientSheafMk =
      yoneda.map P.t ≫ P.smallFppfQuotientSheafMk := by
  ext T a
  change P.smallFppfQuotientSheafMk.app T (a ≫ P.s) =
    P.smallFppfQuotientSheafMk.app T (a ≫ P.t)
  rw [smallFppfQuotientSheafMk_app, smallFppfQuotientSheafMk_app]
  apply congrArg (EtaleSheafification.unitSection P.quotientPresheaf T.unop)
  exact (Quot.sound (show P.pointRel T.unop (a ≫ P.t) (a ≫ P.s) from
    ⟨a, rfl, rfl⟩)).symm

/-- The owner has the universal property of the fppf quotient sheaf. -/
theorem smallFppfQuotientSheaf_universal (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
    (G : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (η : P.quotientPresheaf ⟶ G.obj) :
    ∃! θ : P.smallFppfQuotientSheaf.obj ⟶ G.obj,
      P.toSmallFppfQuotientSheaf ≫ θ = η :=
  P.smallEtaleQuotientSheaf_universal
    ⟨G.obj, Presheaf.IsSheaf.of_le (EtaleSheafification.etale_le_fppf_over S) G.property⟩ η

/-- The diagonal is representable by the étale-quotient diagonal theorem. -/
theorem smallFppfQuotientSheaf_representableDiagonal (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    yoneda.relativelyRepresentable (diag P.smallFppfQuotientSheaf.obj) :=
  P.smallEtaleQuotientSheaf_representableDiagonal

namespace SmallFppf

/-- The quotient map, as a natural transformation of Type-`u` presheaves. -/
def quotientMap (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    yoneda.obj U ⟶ P.smallFppfQuotientSheaf.obj :=
  P.smallFppfQuotientSheafMk

/-- The canonical atlas is the specified quotient map from the given source scheme. -/
def atlas (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    yoneda.obj U ⟶ P.smallFppfQuotientSheaf.obj :=
  quotientMap P

/-- The atlas map is the given quotient projection. -/
@[simp]
theorem atlas_eq (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    atlas P = P.smallFppfQuotientSheafMk := rfl

/-- The specified atlas is representable and étale. -/
theorem atlas_etale (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    (MorphismProperty.over (@Etale)).presheaf (atlas P) :=
  P.smallEtaleQuotientSheafMk_etale

/-- The specified atlas is étale-locally surjective. -/
theorem atlas_locallySurjective (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlas P) :=
  P.smallEtaleQuotientSheafMk_locallySurjective

end SmallFppf

end AlgebraicGeometry.Scheme.PreRelation
