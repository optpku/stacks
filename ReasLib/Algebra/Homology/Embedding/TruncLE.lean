module

public import Mathlib.Algebra.Homology.Embedding.TruncLE

/-!
# Strict support and lower truncation restriction

This leaf owns the shape-independent comparison between a lower truncation and restriction of a
complex strictly supported on the embedded degrees.  Specialized embeddings such as natural
chain degrees consume the instance without owning it.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE]
  [HasZeroObject C] [CategoryWithHomology C]

omit [HasZeroObject C] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Away from the boundary, the truncation comparison is the degree identification. -/
theorem truncLE'ToRestriction_f_eq {i : ι} (hi : ¬ e.BoundaryLE i) :
    (K.truncLE'ToRestriction e).f i =
      (K.truncLE'XIso e rfl hi).hom ≫ (K.restrictionXIso e rfl).inv := by
  change ((K.op.restrictionToTruncGE' e.op).f i).unop = _
  apply Quiver.Hom.op_inj
  simpa [truncLE'XIso, restrictionXIso, Quiver.Hom.op_unop] using
    K.op.restrictionToTruncGE'_f_eq_iso_hom_iso_inv e.op rfl (by simpa using hi)

omit [HasZeroObject C] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At the boundary, the truncation comparison is the inclusion of cycles. -/
theorem truncLE'ToRestriction_f_eq_cycles {i : ι} (hi : e.BoundaryLE i) :
    (K.truncLE'ToRestriction e).f i =
      (K.truncLE'XIsoCycles e rfl hi).hom ≫ K.iCycles (e.f i) ≫
        (K.restrictionXIso e rfl).inv := by
  change ((K.op.restrictionToTruncGE' e.op).f i).unop = _
  apply Quiver.Hom.op_inj
  simp only [truncLE'XIsoCycles, Iso.trans_hom,
    Iso.symm_hom, Iso.unop_inv, op_comp, Quiver.Hom.op_unop]
  rw [K.op.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e.op rfl
    (by simpa using hi)]
  have h : K.op.pOpcycles (e.f i) ≫ (K.opcyclesOpIso (e.f i)).hom =
      (K.iCycles (e.f i)).op :=
    (K.sc (e.f i)).op_pOpcycles_opcyclesOpIso_hom
  simp [restrictionXIso, ← h, Category.assoc]

omit [e.IsTruncLE] [HasZeroObject C] [CategoryWithHomology C] in
/-- The differential out of a boundary degree vanishes for a strictly supported complex. -/
theorem d_eq_zero_of_boundaryLE [K.IsStrictlySupported e] {i : ι}
    (hi : e.BoundaryLE i) : K.d (e.f i) (c'.next (e.f i)) = 0 := by
  apply IsZero.eq_of_tgt (K.isZero_X_of_isStrictlySupported e _ _)
  intro j hj
  exact hi.2 j (by simpa only [hj] using hi.1)

open scoped Classical in
/-- The explicit degree comparison: at a boundary use the cycles isomorphism for the zero
outgoing differential, and elsewhere use the unchanged degree. -/
noncomputable def truncLE'ToRestrictionXIso [K.IsStrictlySupported e] (i : ι) :
    (K.truncLE' e).X i ≅ (K.restriction e).X i :=
  if hi : e.BoundaryLE i then
    K.truncLE'XIsoCycles e rfl hi ≪≫
      K.iCyclesIso (e.f i) (c'.next (e.f i)) rfl (K.d_eq_zero_of_boundaryLE e hi) ≪≫
      (K.restrictionXIso e rfl).symm
  else
    K.truncLE'XIso e rfl hi ≪≫ (K.restrictionXIso e rfl).symm

omit [HasZeroObject C] in
@[simp]
theorem truncLE'ToRestrictionXIso_hom [K.IsStrictlySupported e] (i : ι) :
    (K.truncLE'ToRestrictionXIso e i).hom = (K.truncLE'ToRestriction e).f i := by
  classical
  by_cases hi : e.BoundaryLE i
  · simp [truncLE'ToRestrictionXIso, hi, K.truncLE'ToRestriction_f_eq_cycles e hi]
  · simp [truncLE'ToRestrictionXIso, hi, K.truncLE'ToRestriction_f_eq e hi]

omit [HasZeroObject C] in
/-- The canonical comparison with restriction, with an inverse assembled degree by degree. -/
noncomputable def truncLE'ToRestrictionIso [K.IsStrictlySupported e] :
    K.truncLE' e ≅ K.restriction e :=
  Hom.isoOfComponents (K.truncLE'ToRestrictionXIso e) (by
    intro i j hij
    simpa using (K.truncLE'ToRestriction e).comm i j)

omit [HasZeroObject C] in
@[simp]
theorem truncLE'ToRestrictionIso_hom [K.IsStrictlySupported e] :
    (K.truncLE'ToRestrictionIso e).hom = K.truncLE'ToRestriction e := by
  ext i
  exact K.truncLE'ToRestrictionXIso_hom e i

/-- For a complex strictly supported in the image of a lower truncation, the canonical map from
the truncation to its restriction is an isomorphism of complexes. -/
noncomputable instance truncLEToRestrictionIsIso
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE]
    [HasZeroObject C] [CategoryWithHomology C] [K.IsStrictlySupported e] :
    IsIso (K.truncLE'ToRestriction e) := by
  rw [← K.truncLE'ToRestrictionIso_hom e]
  exact (K.truncLE'ToRestrictionIso e).isIso_hom

end HomologicalComplex

