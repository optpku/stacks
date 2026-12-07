module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials.Composition
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transitivity for relative differentials on ringed spaces

For composable morphisms X ⟶ Y ⟶ S, the canonical comparison morphisms form the right-exact
transitivity sequence

  f^* Ω[Y/S] ⟶ Ω[X/S] ⟶ Ω[X/Y] ⟶ 0.

The maps and short complex are explicit data; exactness and epimorphy are exposed separately.
-/

@[expose] public section

open CategoryTheory Limits TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity

variable {X Y S : RingedSpace.{u}}

/-- The commutative square defining the base-change map in the transitivity sequence. -/
theorem baseChangeSquare (f : X ⟶ Y) (g : Y ⟶ S) :
    CommSq f (f ≫ g) g (𝟙 S) := by
  exact ⟨by simp⟩

/-- The canonical map f^* Ω[Y/S] ⟶ Ω[X/S] in the transitivity sequence. -/
@[stacks 0H79 "base-change transitivity morphism"]
noncomputable def baseChange (f : X ⟶ Y) (g : Y ⟶ S) :
    (RingedSpace.Hom.pullback f).obj Ω[g] ⟶ Ω[f ≫ g] :=
  Differentials.comparison (baseChangeSquare f g)

/-- The left transitivity morphism is the differential comparison attached to the canonical
base-change square. -/
@[stacks 0H79 "base-change transitivity characterization"]
theorem baseChange_isComparison (f : X ⟶ Y) (g : Y ⟶ S) :
    Differentials.IsComparison (baseChange f g) := by
  exact Differentials.comparison_isComparison (baseChangeSquare f g)

/-- The adjoint of the left transitivity morphism sends the universal differential over `S` to
the differential of the pulled section on `X`. -/
@[simp, stacks 0H79 "base-change transitivity on universal differentials"]
theorem baseChange_d
    (f : X ⟶ Y) (g : Y ⟶ S) {U : (Opens Y)ᵒᵖ}
    (t : Y.presheaf.obj U) :
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
        (baseChange f g)).val.app U ((d[g]).d t) =
      (d[f ≫ g]).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U t) := by
  exact Differentials.comparison_d (baseChangeSquare f g) t

/-- A morphism with the differential-comparison characterization is the canonical left
transitivity morphism. -/
@[stacks 0H79 "uniqueness of the base-change transitivity morphism"]
theorem eq_baseChange (f : X ⟶ Y) (g : Y ⟶ S)
    {tau : (RingedSpace.Hom.pullback f).obj Ω[g] ⟶ Ω[f ≫ g]}
    (h_tau : Differentials.IsComparison tau) :
    tau = baseChange f g := by
  exact Differentials.eq_comparison (baseChangeSquare f g) h_tau

/-- The differential-comparison characterization uniquely determines the left transitivity
morphism. -/
@[stacks 0H79 "unique base-change transitivity morphism"]
theorem existsUnique_baseChange (f : X ⟶ Y) (g : Y ⟶ S) :
    ∃! tau : (RingedSpace.Hom.pullback f).obj Ω[g] ⟶ Ω[f ≫ g],
      Differentials.IsComparison tau := by
  simpa [baseChange] using Differentials.existsUnique_comparison (baseChangeSquare f g)

/-- The universal Y-relative differential vanishes on sections pulled back from S. -/
theorem projectionDerivation_base
    (f : X ⟶ Y) (g : Y ⟶ S) {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ g).hom.base).obj
      S.sheaf).obj.obj U) :
    (d[f]).d
      ((RingedSpace.Hom.inverseImageStructureSheafHomComm (f ≫ g)).hom.app U a) = 0 := by
  have h : RingedSpace.Hom.inverseImageStructureSheafHomComm (f ≫ g) =
      (RingedSpace.Hom.StructureSheaf.compIso f g).inv ≫
        RingedSpace.Hom.StructureSheaf.compositeMap f g := by
    rw [RingedSpace.Hom.StructureSheaf.compositeMap_eq]
    simp
  rw [h]
  exact (d[f]).d_app _

/-- The universal Y-relative differential, regarded as an S-relative derivation. -/
@[stacks 0H79 "transitivity projection derivation"]
noncomputable def projectionDerivation (f : X ⟶ Y) (g : Y ⟶ S) :
    RingedSpace.Hom.derivations (f ≫ g) Ω[f] where
  d := (d[f]).d
  d_mul := (d[f]).d_mul
  d_map := (d[f]).d_map
  d_app := projectionDerivation_base f g

/-- Evaluation formula for the derivation inducing the transitivity projection. -/
theorem projectionDerivation_d
    (f : X ⟶ Y) (g : Y ⟶ S) {U : (Opens X)ᵒᵖ}
    (t : X.presheaf.obj U) :
    (projectionDerivation f g).d t = (d[f]).d t := by
  rfl

/-- The canonical map Ω[X/S] ⟶ Ω[X/Y] in the transitivity sequence. -/
@[stacks 0H79 "transitivity projection"]
noncomputable def projection (f : X ⟶ Y) (g : Y ⟶ S) :
    Ω[f ≫ g] ⟶ Ω[f] :=
  RingedSpace.Hom.differentialDesc (f ≫ g) (projectionDerivation f g)

/-- A morphism is the right transitivity morphism when it sends every universal S-relative
differential to the corresponding Y-relative differential. -/
def IsProjection (f : X ⟶ Y) (g : Y ⟶ S)
    (tau : Ω[f ≫ g] ⟶ Ω[f]) : Prop :=
  ∀ {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U),
    tau.val.app U ((d[f ≫ g]).d t) = (d[f]).d t

/-- The two canonical transitivity morphisms compose to zero. -/
theorem baseChange_comp_projection (f : X ⟶ Y) (g : Y ⟶ S) :
    baseChange f g ≫ projection f g = 0 := by
  have hp {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
      (projection f g).val.app U ((d[f ≫ g]).d t) = (d[f]).d t := by
    exact congrArg (fun D => D.d t)
      (RingedSpace.Hom.differentialDesc_fac (f ≫ g) (projectionDerivation f g))
  apply ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  have hz : ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _)
      (0 : (RingedSpace.Hom.pullback f).obj Ω[g] ⟶ Ω[f]) = 0 := by
    rw [Adjunction.homEquiv_unit]
    ext U t
    rfl
  rw [hz]
  apply RingedSpace.Hom.universalDerivation_postcomp_injective g
  ext U t
  change (projection f g).val.app _
    ((((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _)
      (baseChange f g)).val.app U ((d[g]).d t)) = 0
  rw [baseChange_d, hp]
  have hs := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      f.hom.base).homEquiv _ _).apply_symm_apply
        (RingedSpace.Hom.commRingSheafPushforwardMap f)
  change (d[f]).d ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U t) = 0
  rw [← hs, Adjunction.homEquiv_unit]
  exact (d[f]).d_app _

/-- The canonical transitivity short complex for relative differentials of composable
morphisms of ringed spaces. -/
@[stacks 0H79 "transitivity short complex"]
noncomputable def complex (f : X ⟶ Y) (g : Y ⟶ S) :
    ShortComplex (RingedSpace.Modules X) :=
  ShortComplex.mk (baseChange f g) (projection f g)
    (baseChange_comp_projection f g)

/-- The transitivity projection sends the universal differential over S to the universal
differential over Y. -/
@[simp]
theorem projection_d
    (f : X ⟶ Y) (g : Y ⟶ S) {U : (TopologicalSpace.Opens X)ᵒᵖ}
    (t : X.presheaf.obj U) :
    (projection f g).val.app U ((d[f ≫ g]).d t) =
      (d[f]).d t := by
  have h := RingedSpace.Hom.differentialDesc_fac (f ≫ g) (projectionDerivation f g)
  exact congrArg (fun D => D.d t) h

/-- The canonical transitivity projection satisfies its generator characterization. -/
theorem projection_isProjection (f : X ⟶ Y) (g : Y ⟶ S) :
    IsProjection f g (projection f g) := by
  intro U t
  exact projection_d f g t

/-- A morphism with the generator characterization is the canonical transitivity
morphism. -/
theorem eq_projection (f : X ⟶ Y) (g : Y ⟶ S)
    {tau : Ω[f ≫ g] ⟶ Ω[f]} (h_tau : IsProjection f g tau) :
    tau = projection f g := by
  apply RingedSpace.Hom.universalDerivation_postcomp_injective (f ≫ g)
  calc
    (d[f ≫ g]).postcomp tau.val = projectionDerivation f g := by
      ext U t
      exact h_tau t
    _ = (d[f ≫ g]).postcomp (projection f g).val :=
      (RingedSpace.Hom.differentialDesc_fac (f ≫ g) (projectionDerivation f g)).symm

/-- The generator characterization uniquely determines the transitivity projection. -/
theorem existsUnique_projection (f : X ⟶ Y) (g : Y ⟶ S) :
    ∃! tau : Ω[f ≫ g] ⟶ Ω[f], IsProjection f g tau := by
  refine ⟨projection f g, projection_isProjection f g, ?_⟩
  intro tau h_tau
  exact eq_projection f g h_tau

/-- The canonical transitivity short complex for relative differentials of composable
morphisms of ringed spaces is exact. -/
@[stacks 0H79]
theorem exact (f : X ⟶ Y) (g : Y ⟶ S) :
    (complex f g).Exact := sorry

/-- The projection in the transitivity sequence for relative differentials is an epimorphism. -/
@[stacks 0H79 "transitivity projection epimorphism"]
instance projection_epi (f : X ⟶ Y) (g : Y ⟶ S) :
    Epi (projection f g) := by
  constructor
  intro F a b h
  apply RingedSpace.Hom.universalDerivation_postcomp_injective f
  ext U t
  have h' := congrArg (fun k => k.val.app U ((d[f ≫ g]).d t)) h
  change a.val.app U ((d[f]).d t) = b.val.app U ((d[f]).d t)
  change a.val.app U ((projection f g).val.app U ((d[f ≫ g]).d t)) =
    b.val.app U ((projection f g).val.app U ((d[f ≫ g]).d t)) at h'
  simpa only [projection_d] using h'

/-- The canonical transitivity sequence for relative differentials is exact through its
terminal zero object. -/
theorem exact_and_epi (f : X ⟶ Y) (g : Y ⟶ S) :
    (complex f g).Exact ∧ Epi (projection f g) := by
  exact ⟨exact f g, projection_epi f g⟩

end AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity
