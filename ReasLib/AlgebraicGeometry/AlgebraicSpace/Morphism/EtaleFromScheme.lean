module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale

/-!
# Étale morphisms from schemes to algebraic spaces

Étale morphisms from schemes to an algebraic space are stable under composition
with étale scheme maps, can be cancelled in commuting triangles, and descend
along surjective étale scheme maps.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry MorphismProperty

namespace AlgebraicGeometry.AlgebraicSpace

/-- Étaleness of a morphism from a scheme to an algebraic space is preserved by
precomposition with an étale morphism of schemes. -/
theorem etale_comp {S : Scheme.{u}} {X : AlgebraicSpace S} {U U' : Over S}
    (f : U ⟶ U') [AlgebraicGeometry.Etale f.left] (φ' : yoneda.obj U' ⟶ X.functorOfPoints)
    (hφ' : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ') :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (yoneda.map f ≫ φ') := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition :=
    { comp_mem a b ha hb := by
        letI : AlgebraicGeometry.Etale a.left := ha
        letI : AlgebraicGeometry.Etale b.left := hb
        exact inferInstanceAs (AlgebraicGeometry.Etale (a.left ≫ b.left)) }
  exact MorphismProperty.comp_mem _ _ _
    ((representedEtale_ofOverMap_iff f).mpr inferInstance) hφ'

/-- A morphism between schemes mapping étale to an algebraic space is étale when
the two maps to the algebraic space are étale and the triangle commutes. -/
theorem etale_of_comp {S : Scheme.{u}} {X : AlgebraicSpace S} {U U' : Over S}
    (φ : yoneda.obj U ⟶ X.functorOfPoints) (φ' : yoneda.obj U' ⟶ X.functorOfPoints)
    (f : U ⟶ U') (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ)
    (hφ' : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ') (w : φ = yoneda.map f ≫ φ') :
    AlgebraicGeometry.Etale f.left := by
  obtain ⟨V, p, q, sq⟩ := hφ'.rep φ
  obtain ⟨q, rfl⟩ := yoneda.map_surjective q
  let s : U ⟶ V := yoneda.preimage
    (sq.lift (yoneda.map f) (𝟙 _) (by simpa using w.symm))
  have hsq : s ≫ q = f := by
    apply yoneda.map_injective
    simpa only [CategoryTheory.Functor.map_comp, s, CategoryTheory.Functor.map_preimage] using
      sq.lift_fst (yoneda.map f) (𝟙 _) (by simpa using w.symm)
  have hsp : s ≫ p = 𝟙 U := by
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_id]
    simpa only [CategoryTheory.Functor.map_comp, s, CategoryTheory.Functor.map_preimage] using
      sq.lift_snd (yoneda.map f) (𝟙 _) (by simpa using w.symm)
  letI : AlgebraicGeometry.Etale p.left := hφ'.property φ (yoneda.map q) p sq
  letI : AlgebraicGeometry.Etale q.left := hφ.property φ' (yoneda.map p) q sq.flip
  letI : AlgebraicGeometry.Etale (s.left ≫ p.left) := by
    change AlgebraicGeometry.Etale (s ≫ p).left
    rw [hsp]
    exact inferInstanceAs (AlgebraicGeometry.Etale (𝟙 U.left))
  letI : AlgebraicGeometry.Etale s.left := AlgebraicGeometry.Etale.of_comp s.left p.left
  rw [← hsq]
  exact inferInstanceAs (AlgebraicGeometry.Etale (s.left ≫ q.left))

/-- Étaleness of a morphism from a scheme to an algebraic space descends along
a surjective étale morphism of schemes. -/
theorem etale_of_surjective_etale {S : Scheme.{u}} {X : AlgebraicSpace S} {U U' : Over S}
    (f : U ⟶ U') [Surjective f.left] [AlgebraicGeometry.Etale f.left]
    (φ' : yoneda.obj U' ⟶ X.functorOfPoints)
    (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (yoneda.map f ≫ φ')) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ' := by
  exact Etale.presheaf_of_etale_cover f φ'
    (CategoryTheory.Functor.relativelyRepresentable.of_diag X.representableDiagonal φ') hφ

end AlgebraicGeometry.AlgebraicSpace
