module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Cohomology
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.Abutment
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Site

/-!
# Étale cohomology spectral sequences for ph hypercoverings

An augmented simplicial algebraic space that is a ph hypercovering gives a
convergent spectral sequence from the étale cohomology of its stages to that
of its augmentation target. The spectral sequences have simultaneous choices
that are functorial in arbitrary abelian coefficient sheaves.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Functor FilteredComplex.SpectralSequence.Realization
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- For a ph hypercovering of an algebraic space, the étale cohomology spectral
sequences can be chosen simultaneously for all abelian sheaves, with natural
first-page comparisons identifying the differential with the alternating face
pullbacks, and maps preserving identities and composition. -/
theorem spectralSequence_functorial
    (ha : (SimplicialObject.Augmentation.toAugmented a).IsHypercovering (phTopology S)) :
    ∃ (E : ∀ F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1},
        WithAbutment (fun n ↦ plusCohomology X n) F)
      (e : ∀ (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) (p q : ℤ),
        ((E F).sequence.page 1).X (p, q) ≅ (pageOneFunctor a p q).obj F)
      (m : ∀ {F G : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}} (f : F ⟶ G),
        WithAbutment.Map (fun n ↦ plusCohomology X n) f (E F) (E G))
      (t : EtaleCohomologyFaces (U := U)),
      (∀ (p : ℕ) (i : Fin (p + 2)), IsEtaleCohomologyPullback (U.δ i) (t p i)) ∧
      (∀ (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) (p q : ℕ),
        (e F p q).hom ≫ (pageOneNonnegIso a p q).hom.app F ≫
            (pageOneAlternatingFaces a t p q).app F =
          ((E F).sequence.page 1).d (p, q) ((p + 1 : ℕ), q) ≫
            (e F (p + 1 : ℕ) q).hom ≫ (pageOneNonnegIso a (p + 1) q).hom.app F) ∧
      (∀ {F G : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}} (f : F ⟶ G) (p q : ℤ),
        ((m f).sequenceMap.hom 1).f (p, q) ≫ (e G p q).hom =
          (e F p q).hom ≫ (pageOneFunctor a p q).map f) ∧
      (∀ F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1},
        (m (𝟙 F)).sequenceMap = 𝟙 (E F).sequence) ∧
      (∀ {F G H : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}}
          (f : F ⟶ G) (g : G ⟶ H),
        (m (f ≫ g)).sequenceMap = (m f).sequenceMap ≫ (m g).sequenceMap) := sorry

/-- A ph hypercovering of an algebraic space yields a convergent cohomological
spectral sequence for every abelian étale sheaf, with first page given by the
étale cohomology of the stage pullbacks and abutment given by the étale
cohomology of the augmentation target. The selected first-page identifications
intertwine `d₁` with the alternating sum of canonical face pullbacks. The face
pullbacks are characterized in all coefficient sheaves by their degree-zero
map and compatibility with the canonical connecting morphisms. Negative rows
and columns vanish, so the nonnegative comparison determines the entire `d₁`. -/
theorem exists_spectralSequence
    (ha : (SimplicialObject.Augmentation.toAugmented a).IsHypercovering (phTopology S))
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    ∃ E : WithAbutment (fun n ↦ plusCohomology X n) F,
      ∃ (e : ∀ p q : ℤ,
          (E.sequence.page 1).X (p, q) ≅ (pageOneFunctor a p q).obj F)
        (t : EtaleCohomologyFaces (U := U)),
        (∀ (p : ℕ) (i : Fin (p + 2)), IsEtaleCohomologyPullback (U.δ i) (t p i)) ∧
        (∀ p q : ℕ,
          (e p q).hom ≫ (pageOneNonnegIso a p q).hom.app F ≫
              (pageOneAlternatingFaces a t p q).app F =
            (E.sequence.page 1).d (p, q) ((p + 1 : ℕ), q) ≫
              (e (p + 1 : ℕ) q).hom ≫ (pageOneNonnegIso a (p + 1) q).hom.app F) := by
  obtain ⟨E, e, m, t, ht, hd, hn, hi, hc⟩ := spectralSequence_functorial a ha
  exact ⟨E F, e F, t, ht, hd F⟩

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
