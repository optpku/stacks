module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Invertible

/-!
# Effective Cartier divisors

This leaf owns effective Cartier divisors as closed immersions with invertible
ideal sheaf, together with the ideal-sheaf-data presentation used by divisor
and blowup arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- A scheme morphism defines an effective Cartier divisor when it is a closed immersion whose
ideal sheaf is invertible for the canonical tensor product on ambient scheme modules. -/
class IsEffectiveCartierDivisor {S D : Scheme.{u}} (i : D ⟶ S) : Prop
    extends IsClosedImmersion i where
  /-- The closed-immersion ideal sheaf is tensor-invertible. -/
  invertibleIdealSheaf :
    Scheme.Modules.Invertible (RingedSpace.Hom.idealSheaf i.toShHom)

attribute [instance] IsEffectiveCartierDivisor.invertibleIdealSheaf

/-- Unfold the effective-Cartier condition into closedness and invertibility of the ideal sheaf. -/
theorem isEffectiveCartierDivisor_iff {S D : Scheme.{u}} (i : D ⟶ S) :
    IsEffectiveCartierDivisor i ↔
      IsClosedImmersion i ∧
        Scheme.Modules.Invertible
          (RingedSpace.Hom.idealSheaf i.toShHom) := by
  constructor
  · intro h
    exact ⟨h.toIsClosedImmersion, h.invertibleIdealSheaf⟩
  · rintro ⟨hclosed, hinvertible⟩
    exact { toIsClosedImmersion := hclosed, invertibleIdealSheaf := hinvertible }

set_option backward.isDefEq.respectTransparency false in
/-- Every effective Cartier divisor is a locally principal closed subscheme. -/
instance isLocallyPrincipalClosedSubscheme_of_isEffectiveCartierDivisor
    {S D : Scheme.{u}} {i : D ⟶ S}
    [IsEffectiveCartierDivisor i] :
    IsLocallyPrincipalClosedSubscheme i := by
  let M := RingedSpace.Hom.idealSheaf i.toShHom
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank 1 M :=
    RingedSpace.rankOne_of_isInvertible M (fun x ↦ inferInstance)
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteLocallyFreeOfRank.exists_rank_data (r := 1) (M := M)
  letI := hq
  refine { idealSheaf_isGeneratedBy_one := ?_ }
  intro x
  obtain ⟨V, _, ⟨j, ⟨g⟩⟩, hx⟩ := q.coversTop ⊤ x (by trivial)
  refine ⟨q.X j, g.le hx, ?_⟩
  obtain ⟨e⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin (q := q) (r := 1) j
  let f : PUnit → (q.generators j).I := fun _ ↦ e.symm 0
  have hf : Function.Surjective f := by
    intro a
    refine ⟨PUnit.unit, e.injective ?_⟩
    exact Subsingleton.elim _ _
  haveI : Epi (SheafOfModules.freeMap (R := S.toRingedSpace.ringCatSheaf.over (q.X j)) f) := by
    constructor
    intro N a b h
    apply N.freeHomEquiv.injective
    funext k
    obtain ⟨t, rfl⟩ := hf k
    have ht := congrArg (fun z ↦ N.freeHomEquiv z t) h
    change SheafOfModules.sectionsMap a (SheafOfModules.freeSection (f t)) =
      SheafOfModules.sectionsMap b (SheafOfModules.freeSection (f t))
    simpa only [SheafOfModules.freeHomEquiv_comp_apply,
      SheafOfModules.freeHomEquiv_freeMap, Function.comp_apply] using ht
  refine ⟨(q.generators j).s (e.symm 0), ?_⟩
  have hcomp :
      SheafOfModules.freeMap (R := S.toRingedSpace.ringCatSheaf.over (q.X j)) f ≫
          (q.generators j).π =
        (M.over (q.X j)).freeHomEquiv.symm
          (fun _ : PUnit ↦ (q.generators j).s (e.symm 0)) := by
    apply (M.over (q.X j)).freeHomEquiv.injective
    funext a
    rw [SheafOfModules.freeHomEquiv_comp_apply,
      SheafOfModules.freeHomEquiv_freeMap, Equiv.apply_symm_apply]
    exact SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (q.generators j).s (f a)
  rw [← hcomp]
  infer_instance

end AlgebraicGeometry
