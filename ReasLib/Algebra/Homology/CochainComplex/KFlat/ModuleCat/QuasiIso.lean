module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor invariance for K-flat module complexes

@stack 064L

This leaf specializes the generic K-flat tensor-invariance theorem to module categories, where
K-flat resolutions are always available.  Consumers therefore need no local resolution instance.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.KFlat

variable {R : Type u} [CommRing R]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Tensoring an arbitrary complex of `R`-modules with a quasi-isomorphism between K-flat
complexes preserves quasi-isomorphisms. -/
@[stacks 064L "module complexes"]
theorem quasiIso_tensorHom_right
    (F : CochainComplex (ModuleCat R) ℤ) {P Q : CochainComplex (ModuleCat R) ℤ}
    (hP : P.IsKFlat) (hQ : Q.IsKFlat) (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 F) f) := by
  letI (X : ModuleCat R) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorLeft X) :=
    (ihom.adjunction X).leftAdjoint_preservesColimits
  have hR (X : ModuleCat R) : Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorRight X) :=
    Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  letI (G₁ G₂ G₃ : GradedObject ℤ (ModuleCat R)) :
      GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃ := by
    intro i₁₂ i₃
    exact (hR (G₃ i₃)).preservesColimitsOfShape.preservesColimit
  letI (G₁ G₂ G₃ : GradedObject ℤ (ModuleCat R)) :
      GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃ := by
    intro i₁ i₂₃
    change Limits.PreservesColimit _ (MonoidalCategory.tensorLeft (G₁ i₁))
    infer_instance
  letI (X : ModuleCat R) : Limits.PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((MonoidalCategory.curriedTensor (ModuleCat R)).flip.obj X) :=
    (hR X).preservesColimitsOfShape.preservesColimit
  letI := hasResolutions R
  exact CochainComplex.IsKFlat.quasiIso_tensorHom_right F hP hQ f

end ModuleCat.KFlat
