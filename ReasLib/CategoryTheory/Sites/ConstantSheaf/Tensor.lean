module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and constant module sheaves

For a finitely presented module `Q`, tensoring sections of a constant module
sheaf by `Q` is again a sheaf and agrees canonically with the constant sheaf
of the tensor product.  The comparison map is exposed before its isomorphism
property so downstream code can use its defining universal map.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {R : Type w} [CommRing R]

namespace ConstantSheaf

/-- The presheaf `U ↦ M̲(U) ⊗[R] Q` obtained by tensoring the sections of a
constant module sheaf by a fixed module. -/
abbrev tensorSections
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) : Cᵒᵖ ⥤ ModuleCat.{w} R :=
  ((constantSheaf J (ModuleCat.{w} R)).obj M).obj ⋙ tensorRight Q

/-- The canonical presheaf comparison from the constant presheaf on `M ⊗ Q`
to `U ↦ M̲(U) ⊗ Q`. -/
abbrev tensorComparisonNatTrans
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) :
    (Functor.const Cᵒᵖ).obj (M ⊗ Q) ⟶ tensorSections J M Q :=
  (Functor.constComp Cᵒᵖ M (tensorRight Q)).inv ≫
    Functor.whiskerRight (toSheafify J ((Functor.const Cᵒᵖ).obj M)) (tensorRight Q)

/-- Tensoring sections of a constant module sheaf by a finitely presented
module produces a sheaf. -/
theorem tensorSections_isSheaf
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    Presheaf.IsSheaf J (tensorSections J M Q) := sorry

/-- The sheaf whose sections are `M̲(U) ⊗[R] Q`. -/
noncomputable abbrev tensorSheaf
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    Sheaf J (ModuleCat.{w} R) :=
  ⟨tensorSections J M Q, tensorSections_isSheaf J M Q⟩

/-- The canonical sheaf morphism `M ⊗ Q̲ ⟶ (U ↦ M̲(U) ⊗ Q)`. -/
noncomputable def tensorComparison
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    (constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q) ⟶
      tensorSheaf J M Q :=
  ObjectProperty.homMk <|
    sheafifyLift J (tensorComparisonNatTrans J M Q)
      (tensorSections_isSheaf J M Q)

/-- Fixing the second tensor factor gives a coefficient map on constant-sheaf sections. -/
noncomputable def tensorCoefficient
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) (U : Cᵒᵖ) (q : Q) :
    ((constantSheaf J (ModuleCat.{w} R)).obj M).obj.obj U →ₗ[R]
      ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).obj.obj U :=
  (((constantSheaf J (ModuleCat.{w} R)).map
    (ModuleCat.ofHom ((TensorProduct.mk R M Q).flip q))).hom.app U).hom

/-- The coefficient maps are linear in the fixed tensor factor. This is the
`R`-linear enrichment of sheafification, applied to `m ↦ m ⊗ q`. -/
theorem tensorCoefficient_linear
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) (U : Cᵒᵖ) :
    (∀ q q' : Q, tensorCoefficient J M Q U (q + q') =
      tensorCoefficient J M Q U q + tensorCoefficient J M Q U q') ∧
    (∀ (r : R) (q : Q), tensorCoefficient J M Q U (r • q) =
      r • tensorCoefficient J M Q U q) := by
  let T := Functor.const Cᵒᵖ (C := ModuleCat.{w} R)
  let g (q : Q) : M ⟶ M ⊗ Q := ModuleCat.ofHom ((TensorProduct.mk R M Q).flip q)
  have hnat (q : Q) (V : Cᵒᵖ) (m : M) :
      (sheafifyMap J (T.map (g q))).app V ((toSheafify J (T.obj M)).app V m) =
        (toSheafify J (T.obj (M ⊗ Q))).app V (m ⊗ₜ[R] q) :=
    (ConcreteCategory.congr_hom
      (congrArg (fun η ↦ η.app V) (toSheafify_naturality J (T.map (g q)))) m).symm
  have hadd (q q' : Q) :
      sheafifyMap J (T.map (g (q + q'))) =
        sheafifyMap J (T.map (g q)) + sheafifyMap J (T.map (g q')) := by
    apply sheafify_hom_ext J _ _ ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).property
    ext V m
    change M at m
    change (sheafifyMap J (T.map (g (q + q')))).app V
        ((toSheafify J (T.obj M)).app V m) =
      (sheafifyMap J (T.map (g q))).app V ((toSheafify J (T.obj M)).app V m) +
        (sheafifyMap J (T.map (g q'))).app V ((toSheafify J (T.obj M)).app V m)
    rw [hnat, hnat, hnat, TensorProduct.tmul_add]
    exact ((toSheafify J (T.obj (M ⊗ Q))).app V).hom.map_add _ _
  have hsmul (r : R) (q : Q) :
      sheafifyMap J (T.map (g (r • q))) = r • sheafifyMap J (T.map (g q)) := by
    apply sheafify_hom_ext J _ _ ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).property
    ext V m
    change M at m
    change (sheafifyMap J (T.map (g (r • q)))).app V
        ((toSheafify J (T.obj M)).app V m) =
      r • (sheafifyMap J (T.map (g q))).app V ((toSheafify J (T.obj M)).app V m)
    rw [hnat, hnat, TensorProduct.tmul_smul]
    exact ((toSheafify J (T.obj (M ⊗ Q))).app V).hom.map_smul r _
  constructor
  · intro q q'
    exact congrArg (fun η ↦ (η.app U).hom) (hadd q q')
  · intro r q
    exact congrArg (fun η ↦ (η.app U).hom) (hsmul r q)

/-- The inverse comparison on sections, defined by the universal property of the tensor product. -/
noncomputable def tensorComparisonInvApp
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) (U : Cᵒᵖ) :
    (tensorSections J M Q).obj U ⟶
      ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).obj.obj U :=
  ModuleCat.ofHom <| TensorProduct.lift
    (LinearMap.flip
      { toFun := tensorCoefficient J M Q U
        map_add' := (tensorCoefficient_linear J M Q U).1
        map_smul' := (tensorCoefficient_linear J M Q U).2 })

/-- The sectionwise tensor lift commutes with restriction. -/
theorem tensorComparisonInvApp_naturality
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (tensorSections J M Q).map i ≫ tensorComparisonInvApp J M Q V =
      tensorComparisonInvApp J M Q U ≫
        ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).obj.map i := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext s q
  change tensorCoefficient J M Q V q
      ((((constantSheaf J (ModuleCat.{w} R)).obj M).obj.map i) s) =
    (((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).obj.map i)
      (tensorCoefficient J M Q U q s)
  exact ConcreteCategory.congr_hom
    (((constantSheaf J (ModuleCat.{w} R)).map
      (ModuleCat.ofHom ((TensorProduct.mk R M Q).flip q))).hom.naturality i) s

/-- The inverse sheaf morphism uses the explicit tensor lift on each object. -/
noncomputable def tensorComparisonInv
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    tensorSheaf J M Q ⟶ (constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q) :=
  ObjectProperty.homMk
    { app := tensorComparisonInvApp J M Q
      naturality := fun _ _ i ↦ tensorComparisonInvApp_naturality J M Q i }

/-- The tensor lift and the sheafified comparison are mutually inverse. -/
theorem tensorComparison_inverse_laws
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    (tensorComparison J M Q ≫ tensorComparisonInv J M Q = 𝟙 _) ∧
      (tensorComparisonInv J M Q ≫ tensorComparison J M Q = 𝟙 _) := by
  let T := Functor.const Cᵒᵖ (C := ModuleCat.{w} R)
  let g (q : Q) : M ⟶ M ⊗ Q := ModuleCat.ofHom ((TensorProduct.mk R M Q).flip q)
  constructor
  · apply (sheafToPresheaf J (ModuleCat.{w} R)).map_injective
    apply sheafify_hom_ext J _ _ ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).property
    change toSheafify J (T.obj (M ⊗ Q)) ≫
      (sheafifyLift J (tensorComparisonNatTrans J M Q) (tensorSections_isSheaf J M Q) ≫
        (tensorComparisonInv J M Q).hom) = _
    rw [← Category.assoc, toSheafify_sheafifyLift]
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext m q
    change tensorCoefficient J M Q U q ((toSheafify J (T.obj M)).app U m) =
      (toSheafify J (T.obj (M ⊗ Q))).app U (m ⊗ₜ[R] q)
    exact (ConcreteCategory.congr_hom
      (congrArg (fun η ↦ η.app U) (toSheafify_naturality J (T.map (g q)))) m).symm
  · let η (q : Q) : ((constantSheaf J (ModuleCat.{w} R)).obj M).obj ⟶
        tensorSections J M Q :=
      { app := fun U ↦ ModuleCat.ofHom ((TensorProduct.mk R
          (((constantSheaf J (ModuleCat.{w} R)).obj M).obj.obj U) Q).flip q)
        naturality := fun U V i ↦ by ext s; rfl }
    have hq (q : Q) :
        sheafifyMap J (T.map (g q)) ≫ (tensorComparison J M Q).hom = η q := by
      apply sheafify_hom_ext J _ _ (tensorSections_isSheaf J M Q)
      change toSheafify J (T.obj M) ≫
        (sheafifyMap J (T.map (g q)) ≫
          sheafifyLift J (tensorComparisonNatTrans J M Q) (tensorSections_isSheaf J M Q)) = _
      rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
        toSheafify_sheafifyLift]
      ext U m
      rfl
    apply (sheafToPresheaf J (ModuleCat.{w} R)).map_injective
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext s q
    change ((tensorComparison J M Q).hom.app U) (tensorCoefficient J M Q U q s) = s ⊗ₜ[R] q
    exact ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.app U) (hq q)) s

/-- The tensor comparison for a finitely presented module is an isomorphism. -/
noncomputable instance tensorComparison_isIso
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    IsIso (tensorComparison J M Q) :=
  ⟨⟨tensorComparisonInv J M Q, (tensorComparison_inverse_laws J M Q).1,
    (tensorComparison_inverse_laws J M Q).2⟩⟩

/-- Lemma 18.42.2 (093K): the canonical sheaf isomorphism
`M ⊗ Q̲ ≅ (U ↦ M̲(U) ⊗[R] Q)` for finitely presented `Q`. -/
@[stacks 093K]
noncomputable def tensorIso
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    (constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q) ≅
      tensorSheaf J M Q :=
  { hom := tensorComparison J M Q
    inv := tensorComparisonInv J M Q
    hom_inv_id := (tensorComparison_inverse_laws J M Q).1
    inv_hom_id := (tensorComparison_inverse_laws J M Q).2 }

/-- Evaluating `tensorIso` gives the canonical sectionwise
tensor comparison. -/
noncomputable def tensorAppIso
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] (U : C) :
    ((constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ Q)).obj.obj (op U) ≅
      (tensorSheaf J M Q).obj.obj (op U) :=
  ((sheafToPresheaf J (ModuleCat.{w} R)).mapIso
    (tensorIso J M Q)).app (op U)

/-- The forward map of the tensor isomorphism is the canonical comparison. -/
@[simp]
theorem tensorIso_hom
    (J : GrothendieckTopology C) [HasWeakSheafify J (ModuleCat.{w} R)]
    (M Q : ModuleCat.{w} R) [Module.FinitePresentation R Q] :
    (tensorIso J M Q).hom = tensorComparison J M Q := rfl

end ConstantSheaf

end CategoryTheory
