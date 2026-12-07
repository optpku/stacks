module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat modules and same-site extension of scalars

Extension of scalars is the canonical owner of same-site base change for module sheaves.  This
leaf records that it preserves flat objects and retains a pullback-form compatibility theorem for
older code expressed through the ringed-site pullback functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O₀ O₁ : Sheaf J CommRingCat.{u}}

namespace IsFlat

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 18.28.13 (05V4): same-site extension of scalars preserves flat module sheaves. -/
@[stacks 05V4]
instance extendAlong (alpha : O₀ ⟶ O₁)
    (M : ringedSiteModuleCategory J O₀) [IsFlat O₀ M] :
    IsFlat O₁ ((SheafOfModules.RingedSite.extendAlong alpha).obj M) := by
  let F := TensorScalarExtension.Commutative.scalarExtension alpha
  let G := restrictionAlong alpha
  letI : G.Faithful :=
    { map_injective := by
        intro X Y f g h
        ext U x
        exact congrArg (fun k => k.val.app U x) h }
  let e : G ⋙ tensorLeft M ≅ tensorLeft (F.obj M) ⋙ G :=
    NatIso.ofComponents
      (fun N => TensorScalarExtension.Commutative.mixedProjectionFormulaIso alpha M N)
      (by
        intro N N' f
        simpa [G, F] using
          TensorScalarExtension.Commutative.mixedProjectionFormulaHom_naturality
            alpha (𝟙 M) f)
  letI : PreservesFiniteLimits (G ⋙ tensorLeft M) := inferInstance
  letI : PreservesFiniteLimits (tensorLeft (F.obj M) ⋙ G) :=
    preservesFiniteLimits_of_natIso e
  letI : (tensorLeft (F.obj M)).PreservesMonomorphisms := ⟨by
    intro X Y f hf
    apply G.mono_of_mono_map
    change Mono (((tensorLeft (F.obj M)) ⋙ G).map f)
    infer_instance⟩
  letI : (tensorLeft (F.obj M)).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  letI : PreservesFiniteLimits (tensorLeft (F.obj M)) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  letI : PreservesFiniteLimits (tensorRight (F.obj M)) :=
    preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (F.obj M))
  have h : IsFlat O₁ (F.obj M) :=
    ⟨(exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  exact CategoryTheory.MonoidalCategory.IsFlat.ofIso h
    ((TensorScalarExtension.canonicalIso (ringSheafMap alpha)
      (TensorScalarExtension.Commutative.source_mul_comm (R := O₀))
      (TensorScalarExtension.Commutative.target_mul_comm (R' := O₁))).app M)

/-- The pullback presentation of same-site extension of scalars preserves flat module sheaves. -/
theorem pullbackSameSite (alpha : O₀ ⟶ O₁)
    (M : ringedSiteModuleCategory J O₀) [IsFlat O₀ M] :
    IsFlat O₁ ((SheafOfModules.pullback (ringedSiteStructureMap alpha)).obj M) := by
  exact CategoryTheory.MonoidalCategory.IsFlat.ofIso
    (extendAlong alpha M) ((pullbackExtendIso alpha).app M).symm

end IsFlat

end SheafOfModules.RingedSite
