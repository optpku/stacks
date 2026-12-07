module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine.Module

/-!
# Quasi-coherent modules on small affine Zariski and étale sites

This module relates objectwise base change, quasi-coherence on a small affine site, descent from
the corresponding full small site, and quasi-coherent models on the underlying scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- Base-change compatibility is equivalent to sheafhood and quasi-coherence on the selected
small affine site. -/
theorem baseChangeCompatible_iff_isQuasicoherent
    (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S)) :
    PresheafOfModules.BaseChange.compatible (commStructurePresheaf τ S) F ↔
      ∃ hF : Presheaf.IsSheaf (topology τ S) F.presheaf,
        (asSheaf τ S F hF).IsQuasicoherent := sorry

/-- An affine module presheaf is a quasi-coherent sheaf exactly when its bundled affine module
descends from the corresponding full small site. -/
theorem isQuasicoherent_iff_smallModel
    (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S)) :
    (∃ hF : Presheaf.IsSheaf (topology τ S) F.presheaf,
        (asSheaf τ S F hF).IsQuasicoherent) ↔
      ∃ (hF : Presheaf.IsSheaf (topology τ S) F.presheaf)
          (hqc : (asSheaf τ S F hF).IsQuasicoherent),
        (qcRestriction τ S).essImage ⟨asSheaf τ S F hF, hqc⟩ := sorry

/-- Descent from the corresponding full small site is equivalent to existence of a unique
compatible quasi-coherent module on the scheme. -/
theorem smallModel_iff_uniqueSchemeModel
    (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S)) :
    (∃ (hF : Presheaf.IsSheaf (topology τ S) F.presheaf)
        (hqc : (asSheaf τ S F hF).IsQuasicoherent),
      (qcRestriction τ S).essImage ⟨asSheaf τ S F hF, hqc⟩) ↔
      ∃ (hF : Presheaf.IsSheaf (topology τ S) F.presheaf)
          (hqc : (asSheaf τ S F hF).IsQuasicoherent),
        HasUniqueSchemeModel τ S ⟨asSheaf τ S F hF, hqc⟩ := sorry

/-- For a module presheaf on a small affine Zariski or étale site, objectwise base-change
compatibility, sheafhood with quasi-coherence, descent from the full small site, and existence of
a unique compatible quasi-coherent scheme model are equivalent. -/
theorem quasicoherent_tfae (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S)) :
    List.TFAE [
      PresheafOfModules.BaseChange.compatible (commStructurePresheaf τ S) F,
      ∃ hF : Presheaf.IsSheaf (topology τ S) F.presheaf,
        (asSheaf τ S F hF).IsQuasicoherent,
      ∃ (hF : Presheaf.IsSheaf (topology τ S) F.presheaf)
          (hqc : (asSheaf τ S F hF).IsQuasicoherent),
        (qcRestriction τ S).essImage ⟨asSheaf τ S F hF, hqc⟩,
      ∃ (hF : Presheaf.IsSheaf (topology τ S) F.presheaf)
          (hqc : (asSheaf τ S F hF).IsQuasicoherent),
        HasUniqueSchemeModel τ S ⟨asSheaf τ S F hF, hqc⟩] := sorry

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine
open Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Compatible actual sections glue uniquely on any finite jointly covering étale family,
including the empty family. Only the specified base-change comparisons are used. -/
theorem etaleFamily_glue_existsUnique
    (S : Scheme.{u}) (F : PresheafOfModules.{u} (structurePresheaf .etale S))
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers)
    (s : ∀ i, F.obj (op (family i).left))
    (hs : ∀ i j, F.map (etaleFamily_overlap_first S U n family i j).op (s i) =
      F.map (etaleFamily_overlap_second S U n family i j).op (s j)) :
    ∃! t : F.obj (op U), ∀ i, F.map (family i).hom.op t = s i := by
  let O := commStructurePresheaf .etale S
  let D := etaleFamily S U n family
  letI : IsAffine ((toOver .etale S ⋙ Over.forget S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  letI (i : Fin n) : Algebra Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      Γ((toOver .etale S ⋙ Over.forget S).obj (family i).left, ⊤) :=
    (O.map (family i).hom.op).hom.toAlgebra
  letI (i : Fin n) : IsIso (PresheafOfModules.BaseChange.map O F (family i).hom.op) :=
    hF (family i).hom.op
  let e (i : Fin n) :=
    (asIso (PresheafOfModules.BaseChange.map O F (family i).hom.op)).toLinearEquiv
  let x := fun i ↦ (e i).symm (s i)
  have hx (i : Fin n) : etaleTensorToSections S F (family i).hom (x i) = s i :=
    (e i).apply_symm_apply (s i)
  have hz : D.cechDifference (F.obj (op U)) x = 0 := by
    funext i j
    apply (etaleFamily_overlap_cechDifference_eq_zero_iff S F U n family i j hF x).mpr
    rw [hx, hx]
    exact hs i j
  obtain ⟨t, ht, hu⟩ := etaleFamily_cech_existsUnique S U n family hc (F.obj (op U)) x hz
  have restrict (m : F.obj (op U)) (i : Fin n) :
      etaleTensorToSections S F (family i).hom (D.cechAugmentation (F.obj (op U)) m i) =
        F.map (family i).hom.op m := by
    rw [D.cechAugmentation_apply, etaleTensorToSections_tmul, one_smul]
  refine ⟨t, ?_, ?_⟩
  · intro i
    rw [← restrict, ht, hx]
  · intro y hy
    apply hu y
    funext i
    apply etaleTensorToSections_injective S F hF (family i).hom
    rw [restrict, hx, hy]

/-- The underlying presheaf satisfies the sheaf condition for each actual finite étale cover. -/
theorem etaleFamily_isSheafFor
    (S : Scheme.{u}) (F : PresheafOfModules.{u} (structurePresheaf .etale S))
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget Ab)
      (Presieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom)) := by
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro s hs
  apply etaleFamily_glue_existsUnique S F hF U n family hc s
  intro i j
  exact hs i j _ (etaleFamily_overlap_first S U n family i j)
    (etaleFamily_overlap_second S U n family i j)
    (etaleFamily_overlap_condition S U n family i j)

end AlgebraicGeometry.SmallStandardTopology.Affine
