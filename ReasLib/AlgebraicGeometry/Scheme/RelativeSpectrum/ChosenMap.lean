module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Representability

/-!
# Morphisms between chosen relative spectra
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A B : X.QcAlgebraUnder}

/-- The canonical comparison from an explicit model to the affine-glued model.
It is constructed by applying the geometric lift to the model's specified point. -/
def relativeSpecToGlued (P : RelativeSpectrumOver A) :
    relativeSpec P ⟶ (relativeSpectrumOver A).scheme :=
  relativeSpectrumPointMap A (relativeSpecPoint P)

/-- For a certified model the specified comparison is invertible. Only its unique inverse
is used below; no morphism is extracted from a representing certificate. -/
theorem relativeSpecToGlued_isIso (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    IsIso (relativeSpecToGlued P) := by
  exact relativeSpectrumPointMap_isIso A (relativeSpecPoint P)
    (IsRelativeSpectrumOver.isRepresentedBy (P := P))

/-- The contravariant morphism of chosen relative spectra induced by an algebra morphism.
First lift the specified algebra point to the glued model, then transport through the unique
inverse of the canonical comparison with the target model. -/
noncomputable def relativeSpecMap (f : A ⟶ B)
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver B) [IsRelativeSpectrumOver Q] :
    relativeSpec Q ⟶ relativeSpec P :=
  letI := relativeSpecToGlued_isIso P
  relativeSpectrumPointMap A
    (⟨relativeSpecπ Q,
      (QcAlgebraUnder.forget X).map f ≫ relativeSpecUniversalFamily Q⟩ :
      relativeSpectrumPair A (relativeSpec Q)) ≫ inv (relativeSpecToGlued P)

/-- Composition with the canonical target comparison recovers the explicit point lift. -/
theorem relativeSpecMap_toGlued (f : A ⟶ B)
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver B) [IsRelativeSpectrumOver Q] :
    relativeSpecMap f P Q ≫ relativeSpecToGlued P =
      relativeSpectrumPointMap A
        (⟨relativeSpecπ Q,
          (QcAlgebraUnder.forget X).map f ≫ relativeSpecUniversalFamily Q⟩ :
          relativeSpectrumPair A (relativeSpec Q)) := by
  letI := relativeSpecToGlued_isIso P
  simp only [relativeSpecMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- On each pulled-back affine base chart the chosen-model map computes by Γ–Spec,
after the canonical comparison with the glued target. -/
theorem relativeSpecMap_affine_toGlued (f : A ⟶ B)
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver B) [IsRelativeSpectrumOver Q] (U : X.affineOpens) :
    CategoryTheory.Limits.pullback.fst (relativeSpecπ Q) (U : X.Opens).ι ≫
        relativeSpecMap f P Q ≫ relativeSpecToGlued P =
      relativeSpectrumPointMapAffine A
        (⟨relativeSpecπ Q,
          (QcAlgebraUnder.forget X).map f ≫ relativeSpecUniversalFamily Q⟩ :
          relativeSpectrumPair A (relativeSpec Q)) U := by
  rw [relativeSpecMap_toGlued]
  exact relativeSpectrumPointMap_affine A _ U

/-- Pulling back the universal point along `relativeSpecMap` gives the point obtained by
precomposing the source universal family with the algebra morphism. -/
theorem relativeSpecMap_spec (f : A ⟶ B)
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver B) [IsRelativeSpectrumOver Q] :
    relativeSpectrumPairPullbackMap A (relativeSpecMap f P Q) (relativeSpecPoint P) =
      (⟨relativeSpecπ Q,
        (QcAlgebraUnder.forget X).map f ≫ relativeSpecUniversalFamily Q⟩ :
        relativeSpectrumPair A (relativeSpec Q)) := by
  letI := relativeSpecToGlued_isIso P
  let F := relativeSpectrumFunctor A
  have hm : F.map (relativeSpecToGlued P).op
      (relativeSpecPoint (relativeSpectrumOver A)) = relativeSpecPoint P :=
    relativeSpectrumPointMap_point A (relativeSpecPoint P)
  have hi : F.map (inv (relativeSpecToGlued P)).op (relativeSpecPoint P) =
      relativeSpecPoint (relativeSpectrumOver A) := by
    have h := congrArg (F.map (inv (relativeSpecToGlued P)).op) hm
    simpa only [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id,
      op_id, Functor.map_id_apply] using h.symm
  change F.map (_ ≫ inv (relativeSpecToGlued P)).op (relativeSpecPoint P) = _
  rw [op_comp, Functor.map_comp_apply, hi]
  exact relativeSpectrumPointMap_point A _

/-- The relative-spectrum morphism induced by an algebra map lies over the base scheme. -/
theorem relativeSpecMap_projection (f : A ⟶ B)
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver B) [IsRelativeSpectrumOver Q] :
    relativeSpecMap f P Q ≫ relativeSpecπ P = relativeSpecπ Q := by
  exact congrArg Sigma.fst (relativeSpecMap_spec f P Q)

end AlgebraicGeometry.Scheme
