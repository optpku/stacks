module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.Existence

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.ClosedImmersion

/-- Two closed immersions, regarded as morphisms over the terminal scheme, form an
admissible span. -/
instance instIsAdmissibleSpan {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    Scheme.Pushout.IsAdmissibleSpan
      (i.asOver (⊤_ Scheme)) (j.asOver (⊤_ Scheme)) where
  toIsClosedImmersion := by
    change IsClosedImmersion i
    infer_instance
  toIsIntegralHom := by
    change IsIntegralHom j
    infer_instance
  exists_affineOpen y := by
    classical
    by_cases h : ∃ z : Z, j z = y
    · obtain ⟨z, hz⟩ := h
      obtain ⟨U, hU, hzU, _⟩ :=
        exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := i z) (by trivial)
      refine ⟨U, hU, ?_⟩
      intro z' hz'
      have heq : z' = z := (Scheme.Hom.isClosedEmbedding j).injective (hz'.trans hz.symm)
      exact heq.symm ▸ hzU
    · exact ⟨⊥, isAffineOpen_bot X, fun z hz ↦ False.elim (h ⟨z, hz⟩)⟩

/-- Two closed immersions of schemes have a canonical pushout. -/
instance instHasPushout {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] : HasPushout i j := by
  exact Scheme.Pushout.IsAdmissibleSpan.instHasPushout
    (i.asOver (⊤_ Scheme)) (j.asOver (⊤_ Scheme))

/-- The canonical pushout square of two closed immersions is a pullback square. -/
theorem isPullback {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    IsPullback i j (pushout.inl i j) (pushout.inr i j) := by
  exact Scheme.Pushout.IsAdmissibleSpan.isPullback
    (i.asOver (⊤_ Scheme)) (j.asOver (⊤_ Scheme))

/-- The first coprojection into the pushout of two closed immersions is a closed
immersion. -/
instance instInlIsClosedImmersion {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    IsClosedImmersion (pushout.inl i j) := by
  letI : IsClosedImmersion (pushout.inr j i) :=
    Scheme.Pushout.IsAdmissibleSpan.instInrIsClosedImmersion
      (j.asOver (⊤_ Scheme)) (i.asOver (⊤_ Scheme))
  rw [← inr_comp_pushoutSymmetry_hom j i]
  infer_instance

/-- The second coprojection into the pushout of two closed immersions is a closed
immersion. -/
instance instInrIsClosedImmersion {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    IsClosedImmersion (pushout.inr i j) := by
  exact Scheme.Pushout.IsAdmissibleSpan.instInrIsClosedImmersion
    (i.asOver (⊤_ Scheme)) (j.asOver (⊤_ Scheme))

/-- The common morphism from the source of two closed immersions to their pushout. -/
noncomputable def common {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] : Z ⟶ pushout i j :=
  i ≫ pushout.inl i j

/-- The common morphism is also the second closed immersion followed by the second
coprojection. -/
theorem common_eq {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    common i j = j ≫ pushout.inr i j := by
  exact pushout.condition

/-- The structure sheaf on the pushout of two closed immersions is the sectionwise
pullback of the three pushed-forward structure sheaves. -/
theorem structureSheaf_isPullback {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] :
    IsStructureSheafPullback (IsPushout.of_hasPushout i j).toCommSq := by
  exact Scheme.Pushout.IsAdmissibleSpan.structureSheaf_isPullback
    (i.asOver (⊤_ Scheme)) (j.asOver (⊤_ Scheme))

end AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
