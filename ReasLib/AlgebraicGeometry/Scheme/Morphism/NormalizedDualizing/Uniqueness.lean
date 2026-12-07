module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme.Hom

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplexOnCover

/-- An isomorphism between normalized dualizing complexes on a fixed cover is compatible when
its restriction intertwines every chosen local normalization isomorphism. -/
abbrev IsCompatibleIso {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {cover : FiniteSeparatedOpenCover f} {duality : ExceptionalInverseImageSetup f cover}
    (K K' : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality)
    (e : K.complex ≅ K'.complex) : Prop :=
  ∀ i : cover.index,
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
        (cover.opens i)).mapIso e ≪≫ K'.normalizationIso i = K.normalizationIso i

/-- A compatible isomorphism intertwines the normalization on each chosen open. -/
theorem IsCompatibleIso.w {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {cover : FiniteSeparatedOpenCover f} {duality : ExceptionalInverseImageSetup f cover}
    {K K' : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality}
    {e : K.complex ≅ K'.complex} (h : IsCompatibleIso K K' e) (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
        (cover.opens i)).mapIso e ≪≫ K'.normalizationIso i = K.normalizationIso i := h i

section Comparison

open RingedSpace.ModuleDerived.Gluing

variable {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {cover : FiniteSeparatedOpenCover f} {duality : ExceptionalInverseImageSetup f cover}
    (K K' : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality)

/-- The local comparison is the first normalization followed by the inverse of the second. -/
noncomputable def localComparison (i : cover.index) :=
  K.normalizationIso i ≪≫ (K'.normalizationIso i).symm

set_option backward.isDefEq.respectTransparency false in
/-- The overlap equations of the normalizations imply descent for their local comparisons. -/
theorem localComparison_compatible :
    ∀ i j,
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).map
          (localComparison K K' i).hom ≫
        ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
          (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).app K'.complex ≪≫
          ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
            (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).app
              K'.complex).symm).hom =
      ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
          (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).app K.complex ≪≫
          ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
            (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).app
              K.complex).symm).hom ≫
        (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).map
            (localComparison K K' j).hom := by
  intro i j
  let Ri := RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
    (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)
  let Rj := RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
    (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)
  have h := (K.overlapCompatibility i j).trans (K'.overlapCompatibility i j).symm
  have h' := congrArg
    (fun q ↦ Ri.mapIso (K.normalizationIso i) ≪≫ q ≪≫
      (Rj.mapIso (K'.normalizationIso j)).symm) h
  simp only [restrictNormalizationIso, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl] at h'
  simpa [localComparison, Ri, Rj, Category.assoc] using congrArg Iso.hom h'.symm

/-- Local normalized dualizing objects have no negative Ext, also on subopens. -/
theorem comparison_negativeExt :
    HomDescent.NegativeExt cover.opens K.complex K'.complex := sorry

/-- Descend the prescribed local maps; no isomorphism is selected from existence. -/
noncomputable def comparisonHom : K.complex ⟶ K'.complex :=
  HomDescent.hom cover.opens cover.iSup_opens K.complex K'.complex
    (comparison_negativeExt K K')
    ⟨fun i ↦ (localComparison K K' i).hom, localComparison_compatible K K'⟩

/-- Restriction of the comparison computes to the explicit local formula. -/
@[simp] theorem comparisonHom_restrict (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).map
        (comparisonHom K K') =
      (K.normalizationIso i).hom ≫ (K'.normalizationIso i).inv :=
  HomDescent.hom_restrict _ _ _ _ _ _ i

/-- The descended comparison preserves every specified normalization. -/
theorem comparisonHom_normalization (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).map
        (comparisonHom K K') ≫ (K'.normalizationIso i).hom =
      (K.normalizationIso i).hom := by
  rw [comparisonHom_restrict]
  simp [Category.assoc]

/-- The forward and reverse descended maps cancel, by descent uniqueness. -/
theorem comparisonHom_comp : comparisonHom K K' ≫ comparisonHom K' K = 𝟙 _ := by
  apply HomDescent.hom_ext cover.opens cover.iSup_opens K.complex K.complex
    (comparison_negativeExt K K)
  intro i
  simp [Functor.map_comp, Category.assoc]

/-- The specified compatible comparison, with explicitly descended inverse. -/
noncomputable def comparisonIso : K.complex ≅ K'.complex where
  hom := comparisonHom K K'
  inv := comparisonHom K' K
  hom_inv_id := comparisonHom_comp K K'
  inv_hom_id := comparisonHom_comp K' K

/-- Both directions of the isomorphism retain the local normalization formulas. -/
@[simp] theorem comparisonIso_inv_restrict (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).map
        (comparisonIso K K').inv =
      (K'.normalizationIso i).hom ≫ (K.normalizationIso i).inv :=
  comparisonHom_restrict K' K i

/-- The forward restriction formula is exposed directly on the descended
isomorphism, so callers do not need to unfold `comparisonIso` to recover the
local normalization composite. -/
@[simp] theorem comparisonIso_hom_restrict (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).map
        (comparisonIso K K').hom =
      (K.normalizationIso i).hom ≫ (K'.normalizationIso i).inv :=
  comparisonHom_restrict K K' i

/-- The specified isomorphism is compatible with the normalization data. -/
theorem comparisonIso_isCompatible : IsCompatibleIso K K' (comparisonIso K K') := by
  intro i
  apply Iso.ext
  exact comparisonHom_normalization K K' i

/-- A morphism is determined by its normalization squares. -/
theorem comparisonHom_unique (g : K.complex ⟶ K'.complex)
    (hg : ∀ i, (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
      (cover.opens i)).map g ≫ (K'.normalizationIso i).hom = (K.normalizationIso i).hom) :
    g = comparisonHom K K' := by
  apply HomDescent.hom_ext cover.opens cover.iSup_opens K.complex K'.complex
    (comparison_negativeExt K K')
  intro i
  apply (cancel_mono (K'.normalizationIso i).hom).mp
  exact (hg i).trans (comparisonHom_normalization K K' i).symm


set_option backward.isDefEq.respectTransparency false in
/-- Restricting a normalization after a global isomorphism is its restricted composite. -/
theorem restrictNormalizationIso_precompose
    (L : RingedSpace.ModuleDerived X.toRingedSpace) (e : L ≅ K.complex)
    {U W : X.Opens} (h : W ≤ U)
    {B : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U}
    (a : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj
      K.complex ≅ B) :
    restrictNormalizationIso L h
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).mapIso e ≪≫ a) =
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).mapIso e ≪≫
        restrictNormalizationIso K.complex h a := by
  apply Iso.ext
  simp [restrictNormalizationIso, Category.assoc] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport actual normalization along a specified isomorphism of underlying objects.
The overlap law follows from naturality of restriction, without selecting new data. -/
noncomputable def precompose
    (L : RingedSpace.ModuleDerived X.toRingedSpace) (e : L ≅ K.complex) :
    NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality :=
  { K with
    complex := L
    normalizationIso := fun i ↦
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
        (cover.opens i)).mapIso e ≪≫ K.normalizationIso i
    overlapCompatibility := by
      intro i j
      rw [restrictNormalizationIso_precompose K, restrictNormalizationIso_precompose K]
      simpa [Iso.trans_assoc] using K.overlapCompatibility i j }

end Comparison

/-- Two normalized dualizing complexes on the same finite separated cover are uniquely
isomorphic compatibly with every local normalization. -/
theorem existsUniqueIso {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (cover : FiniteSeparatedOpenCover f) (duality : ExceptionalInverseImageSetup f cover)
    (K K' : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality) :
    ∃! e : K.complex ≅ K'.complex, IsCompatibleIso K K' e := by
  refine ⟨comparisonIso K K', comparisonIso_isCompatible K K', ?_⟩
  intro e he
  apply Iso.ext
  exact comparisonHom_unique K K' e.hom (fun i ↦ congrArg Iso.hom (he i))

end NormalizedDualizingComplexOnCover
end Hom
end Scheme
end AlgebraicGeometry
