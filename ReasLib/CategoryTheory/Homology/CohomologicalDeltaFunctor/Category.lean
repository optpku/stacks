module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor

/-!
# The category of cohomological delta functors

Morphisms are the existing degreewise natural transformations commuting with
connecting maps. Identity and composition are the corresponding existing operations.
The category instance and the `HomIso` compatibility abbreviation are owned by the core module.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

namespace HomIso

/-- Compatibility identity on standard delta-functor isomorphisms. -/
abbrev toIso {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) : F ≅ G := e

/-- Compatibility identity on standard delta-functor isomorphisms. -/
abbrev ofIso {F G : CohomologicalDeltaFunctor A B} (e : F ≅ G) : HomIso F G := e

@[simp] theorem toIso_hom {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) :
    (toIso e).hom = e.hom := rfl

@[simp] theorem toIso_inv {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) :
    (toIso e).inv = e.inv := rfl

theorem ofIso_toIso {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) :
    ofIso (toIso e) = e := rfl

theorem toIso_ofIso {F G : CohomologicalDeltaFunctor A B} (e : F ≅ G) :
    toIso (ofIso e) = e := rfl

@[simp] theorem toIso_refl (F : CohomologicalDeltaFunctor A B) :
    toIso (HomIso.refl F) = CategoryTheory.Iso.refl F := rfl

@[simp] theorem toIso_symm {F G : CohomologicalDeltaFunctor A B} (e : HomIso F G) :
    toIso e.symm = (toIso e).symm := rfl

@[simp] theorem toIso_trans {F G H : CohomologicalDeltaFunctor A B}
    (e : HomIso F G) (e' : HomIso G H) :
    toIso (e.trans e') = toIso e ≪≫ toIso e' := rfl

end HomIso

/-- The compatibility equivalence is the identity on standard isomorphisms. -/
def homIsoEquiv (F G : CohomologicalDeltaFunctor A B) : HomIso F G ≃ (F ≅ G) where
  toFun := HomIso.toIso
  invFun := HomIso.ofIso
  left_inv := HomIso.ofIso_toIso
  right_inv := HomIso.toIso_ofIso

namespace IsUniversal

/-- Categorical isomorphisms out of a universal delta functor are determined in degree zero. -/
theorem categoryIso_ext {F G : CohomologicalDeltaFunctor A B} [IsUniversal F]
    {e e' : F ≅ G} (h : e.hom.app 0 = e'.hom.app 0) : e = e' :=
  CategoryTheory.Iso.ext (hom_ext h)

/-- Standard categorical form of uniqueness for a prescribed common degree-zero functor. -/
@[stacks 010U]
theorem uniqueCategoryIso {F : A ⥤ B} {G H : CohomologicalDeltaFunctor A B}
    [IsUniversal G] [IsUniversal H]
    (eG : (G.F 0).obj ≅ F) (eH : (H.F 0).obj ≅ F) :
    ∃! e : G ≅ H, e.hom.app 0 = eG.hom ≫ eH.inv := by
  obtain ⟨e, he, _⟩ := uniqueIso eG eH
  exact ⟨e, he, fun e' he' => categoryIso_ext (he'.trans he.symm)⟩

/-- Standard categorical form of uniqueness with an ordinary `IsIso` proof argument. -/
theorem uniqueCategoryIso_of_isIso {G H : CohomologicalDeltaFunctor A B}
    [IsUniversal G] [IsUniversal H]
    (t : (G.F 0).obj ⟶ (H.F 0).obj) (ht : IsIso t) :
    ∃! e : G ≅ H, e.hom.app 0 = t := by
  obtain ⟨e, he, _⟩ := uniqueIso_of_isIso t ht
  exact ⟨e, he, fun e' he' => categoryIso_ext (he'.trans he.symm)⟩

end IsUniversal

end CategoryTheory.CohomologicalDeltaFunctor
