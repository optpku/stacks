module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.Isomorphism
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.Isomorphism

/-!
# Isomorphism transport for K-flat complexes

The K-flat predicate is owned by `HomologicalComplex.KFlat`; this leaf specializes its standard
isomorphism transport API to cochain complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

namespace IsKFlat

/-- K-flatness transports from the source to the target of an isomorphism of cochain complexes. -/
theorem of_iso {K L : CochainComplex C ℤ} (hK : K.IsKFlat) (e : K ≅ L) :
    L.IsKFlat := by
  intro M _ hM
  let T := ((CategoryTheory.MonoidalCategory.curriedTensor C).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M
  letI : HomologicalComplex.HasTensor M K :=
    HomologicalComplex₂.hasTotal_of_iso (T.mapIso e).symm (ComplexShape.up ℤ)
  exact fun n ↦ (hK hM n).of_iso
    (HomologicalComplex₂.total.mapIso (T.mapIso e) (ComplexShape.up ℤ))

/-- Isomorphic cochain complexes are simultaneously K-flat for the ambient monoidal tensor
product. -/
theorem iff_of_iso {K L : CochainComplex C ℤ} (e : K ≅ L) :
    K.IsKFlat ↔ L.IsKFlat :=
  ⟨fun h ↦ CochainComplex.IsKFlat.of_iso h e,
    fun h ↦ CochainComplex.IsKFlat.of_iso h e.symm⟩

end IsKFlat

end CochainComplex
