module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Global sections in affine change of rings

This leaf owns the global-sections comparisons shared by the pullback and pushforward sides.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ModuleSpecΓ

/-- Global sections identify pushforward along `Spec.map φ` with restriction of scalars. -/
@[stacks 01I9 "global sections of pushforward"]
noncomputable def pushforwardIso
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙ (evaluation _ _).obj (.op ⊤))

/-- The pushforward comparison preserves the underlying top-open section. -/
@[simp]
theorem pushforwardIso_hom_app_apply {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec S).Modules)
    (s : (moduleSpecΓFunctor (R := R)).obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj F)) :
    ((pushforwardIso φ).hom.app F).hom s = s := rfl

/-- The inverse pushforward comparison also preserves the underlying section. -/
@[simp]
theorem pushforwardIso_inv_app_apply {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec S).Modules) (s : (moduleSpecΓFunctor (R := S)).obj F) :
    ((pushforwardIso φ).inv.app F).hom s = s := rfl

end AlgebraicGeometry.ModuleSpecΓ

namespace AlgebraicGeometry.tilde.ChangeOfRings.GlobalSections

/-- The global-sections comparison specialized to affine tilde sheaves. -/
@[stacks 01I9 "global sections of pushforward tilde"]
noncomputable def pushforwardIso
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)) ⋙
        moduleSpecΓFunctor (R := R) ≅
      ModuleCat.restrictScalars φ.hom :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tilde.functor S) (ModuleSpecΓ.pushforwardIso φ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S)).symm
      (ModuleCat.restrictScalars φ.hom) ≪≫
    Functor.leftUnitor _

end AlgebraicGeometry.tilde.ChangeOfRings.GlobalSections
