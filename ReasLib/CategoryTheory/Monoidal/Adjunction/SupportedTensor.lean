module

public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products followed by a supported right adjoint

This file owns the two-adjunction construction used for tensor products with support.  The
left-hand adjunction supplies the projection formula, while the second adjunction supplies the
support functor.  Keeping the construction at this level avoids making geometric files choose a
model for restriction, tensor products, or supported sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe uC uD vC vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {L : D ⥤ C} {P : C ⥤ D} {H : D ⥤ C}

section ExplicitTensor

variable {C₀ : Type uC} [Category.{vC} C₀]
variable {D₀ : Type uD} [Category.{vD} D₀]
variable {L₀ : D₀ ⥤ C₀} {P₀ : C₀ ⥤ D₀} {H₀ : D₀ ⥤ C₀}

namespace SupportTensor

/-- Take the support-adjunction mate of one ambient map for explicitly chosen binary functors.

This pointwise owner is the basic reusable API.  A family of ambient maps is not needed until a
natural transformation is being assembled, so downstream constructions can supply only the map at
the objects they are currently using. -/
@[stacks 0G75 "pointwise tensor support mate from explicit tensor functors"]
noncomputable def of
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (K M : D₀)
    (ambient :
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M) :
    (tensorC.obj (L₀.obj K)).obj (H₀.obj M) ⟶
      H₀.obj ((tensorD.obj K).obj M) :=
  supportAdj.homEquiv _ _ ambient

/-- Transposing the pointwise explicit-functor support mate recovers its ambient map. -/
@[simp, stacks 0G75 "pointwise tensor support mate specification"]
theorem of_spec
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (K M : D₀)
    (ambient :
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M) :
    (supportAdj.homEquiv
        ((tensorC.obj (L₀.obj K)).obj (H₀.obj M))
        ((tensorD.obj K).obj M)).symm
        (of supportAdj tensorC tensorD K M ambient) =
      ambient := by
  exact (supportAdj.homEquiv _ _).symm_apply_apply ambient

/-- Apply the supporting left adjoint to the pointwise support mate and recover the ambient map. -/
@[stacks 0G75 "pointwise tensor support mate counit square"]
theorem of_comp_counit
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (K M : D₀)
    (ambient :
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M) :
    P₀.map (of supportAdj tensorC tensorD K M ambient) ≫
        supportAdj.counit.app ((tensorD.obj K).obj M) =
      ambient := by
  change (supportAdj.homEquiv _ _).symm
      ((supportAdj.homEquiv _ _) ambient) = ambient
  exact (supportAdj.homEquiv _ _).symm_apply_apply ambient

end SupportTensor

/-- Take the support-adjunction mate of an ambient map for explicitly chosen binary functors.

This variant does not require monoidal instances on either category.  It is the reusable owner for
derived tensor models represented by a bifunctor (for example a closed-subset derived category);
`SupportTensor.of` is the pointwise core, while this family form is a convenience bridge. -/
@[stacks 0G75 "tensor product with support from explicit tensor functors"]
noncomputable def supportTensorOfFunctors
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient : ∀ K M : D₀,
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M)
    (K M : D₀) :
    (tensorC.obj (L₀.obj K)).obj (H₀.obj M) ⟶
      H₀.obj ((tensorD.obj K).obj M) :=
  SupportTensor.of supportAdj tensorC tensorD K M (ambient K M)

/-- The mate specification for `supportTensorOfFunctors`. -/
@[stacks 0G75 "explicit tensor support mate specification"]
theorem supportTensorOfFunctors_spec
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient : ∀ K M : D₀,
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M)
    (K M : D₀) :
    (supportAdj.homEquiv
        ((tensorC.obj (L₀.obj K)).obj (H₀.obj M))
        ((tensorD.obj K).obj M)).symm
        (supportTensorOfFunctors supportAdj tensorC tensorD ambient K M) =
      ambient K M := by
  exact (supportAdj.homEquiv _ _).symm_apply_apply (ambient K M)

/-- The counit square for `supportTensorOfFunctors`. -/
@[stacks 0G75 "explicit tensor support counit square"]
theorem supportTensorOfFunctors_commSq
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient : ∀ K M : D₀,
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M)
    (K M : D₀) :
    CommSq
      (P₀.map (supportTensorOfFunctors supportAdj tensorC tensorD ambient K M))
      (ambient K M)
      (supportAdj.counit.app ((tensorD.obj K).obj M))
      (𝟙 ((tensorD.obj K).obj M)) := by
  constructor
  change P₀.map (SupportTensor.of supportAdj tensorC tensorD K M (ambient K M)) ≫
      supportAdj.counit.app ((tensorD.obj K).obj M) =
    ambient K M ≫ 𝟙 ((tensorD.obj K).obj M)
  rw [Category.comp_id]
  exact SupportTensor.of_comp_counit supportAdj tensorC tensorD K M (ambient K M)

/-- The equality form of `supportTensorOfFunctors_commSq`. -/
@[stacks 0G75 "explicit tensor support counit equation"]
theorem supportTensorOfFunctors_comp_counit
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient : ∀ K M : D₀,
      P₀.obj ((tensorC.obj (L₀.obj K)).obj (H₀.obj M)) ⟶
        (tensorD.obj K).obj M)
    (K M : D₀) :
    P₀.map (supportTensorOfFunctors supportAdj tensorC tensorD ambient K M) ≫
        supportAdj.counit.app ((tensorD.obj K).obj M) =
      ambient K M := by
  change (supportAdj.homEquiv _ _).symm
      ((supportAdj.homEquiv _ _) (ambient K M)) = ambient K M
  exact (supportAdj.homEquiv _ _).symm_apply_apply (ambient K M)

namespace supportTensorOfFunctors

/-- Mate an ambient natural transformation to a supported tensor natural transformation for
explicitly chosen bifunctors. -/
@[stacks 0G75 "explicit tensor support natural transformation"]
noncomputable def natTrans
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient :
      (Functor.prod L₀ H₀ ⋙ Functor.uncurry.obj tensorC) ⋙ P₀ ⟶
        Functor.uncurry.obj tensorD) :
    Functor.prod L₀ H₀ ⋙ Functor.uncurry.obj tensorC ⟶
      Functor.uncurry.obj tensorD ⋙ H₀ where
  app KM := SupportTensor.of supportAdj tensorC tensorD KM.1 KM.2
    (ambient.app (KM.1, KM.2))
  naturality X Y f := by
    apply supportAdj.homEquiv_naturality_left_square
    exact ambient.naturality f

/-- The component of `supportTensorOfFunctors.natTrans` is the pointwise explicit tensor mate. -/
@[stacks 0G75 "explicit tensor support natural transformation component"]
theorem natTrans_app
    (supportAdj : P₀ ⊣ H₀)
    (tensorC : C₀ ⥤ C₀ ⥤ C₀)
    (tensorD : D₀ ⥤ D₀ ⥤ D₀)
    (ambient :
      (Functor.prod L₀ H₀ ⋙ Functor.uncurry.obj tensorC) ⋙ P₀ ⟶
        Functor.uncurry.obj tensorD)
    (K M : D₀) :
    (supportTensorOfFunctors.natTrans supportAdj tensorC tensorD ambient).app (K, M) =
      SupportTensor.of supportAdj tensorC tensorD K M (ambient.app (K, M)) := rfl

end supportTensorOfFunctors

end ExplicitTensor

namespace SupportTensor

/-- Take the support-adjunction mate of one ambient tensor map in monoidal categories.

This is the monoidal specialization of `SupportTensor.of`; the ambient morphism is pointwise data,
so no full two-variable family is forced on callers. -/
@[stacks 0G75 "pointwise tensor support mate"]
noncomputable def ofMonoidal
    (supportAdj : P ⊣ H)
    (K M : D)
    (ambient : P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  supportAdj.homEquiv _ _ ambient

/-- Transposing the pointwise monoidal support mate recovers its ambient tensor map. -/
@[simp, stacks 0G75 "pointwise tensor support mate specification"]
theorem ofMonoidal_spec
    (supportAdj : P ⊣ H)
    (K M : D)
    (ambient : P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M) :
    (supportAdj.homEquiv ((L.obj K) ⊗ (H.obj M)) (K ⊗ M)).symm
        (ofMonoidal supportAdj K M ambient) = ambient := by
  exact (supportAdj.homEquiv _ _).symm_apply_apply ambient

/-- Applying the supporting left adjoint to the pointwise monoidal support mate recovers its map. -/
@[stacks 0G75 "pointwise tensor support mate counit equation"]
theorem ofMonoidal_comp_counit
    (supportAdj : P ⊣ H)
    (K M : D)
    (ambient : P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M) :
    P.map (ofMonoidal supportAdj K M ambient) ≫ supportAdj.counit.app (K ⊗ M) = ambient := by
  change (supportAdj.homEquiv _ _).symm
      ((supportAdj.homEquiv _ _) ambient) = ambient
  exact (supportAdj.homEquiv _ _).symm_apply_apply ambient

end SupportTensor

/-- Take the mate of an explicitly supplied ambient tensor map under the support adjunction.

The ambient map is data rather than a typeclass assumption.  This is the source-independent
interface for tensor products with support; `SupportTensor.ofMonoidal` is the pointwise owner and
this family form is a convenience bridge. -/
@[stacks 0G75 "tensor product with support from an ambient map"]
noncomputable def supportTensorOf
    (supportAdj : P ⊣ H)
    (ambient : ∀ K M : D,
      P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M)
    (K M : D) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  SupportTensor.ofMonoidal supportAdj K M (ambient K M)

/-- The mate specification for `supportTensorOf`. -/
@[stacks 0G75 "tensor product with support from an ambient map specification"]
theorem supportTensorOf_spec
    (supportAdj : P ⊣ H)
    (ambient : ∀ K M : D,
      P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M)
    (K M : D) :
    (supportAdj.homEquiv ((L.obj K) ⊗ (H.obj M)) (K ⊗ M)).symm
        (supportTensorOf supportAdj ambient K M) = ambient K M := by
  exact (supportAdj.homEquiv _ _).symm_apply_apply (ambient K M)

/-- Applying the supporting left adjoint to the mate of an ambient map and then the counit
recovers that ambient map. -/
@[stacks 0G75 "tensor product with support from an ambient map counit square"]
theorem supportTensorOf_commSq
    (supportAdj : P ⊣ H)
    (ambient : ∀ K M : D,
      P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M)
    (K M : D) :
    CommSq
      (P.map (supportTensorOf supportAdj ambient K M))
      (ambient K M)
      (supportAdj.counit.app (K ⊗ M))
      (𝟙 (K ⊗ M)) := by
  constructor
  change P.map (SupportTensor.ofMonoidal supportAdj K M (ambient K M)) ≫
      supportAdj.counit.app (K ⊗ M) = ambient K M ≫ 𝟙 (K ⊗ M)
  rw [Category.comp_id]
  exact SupportTensor.ofMonoidal_comp_counit supportAdj K M (ambient K M)

/-- Equality form of `supportTensorOf_commSq`. -/
@[stacks 0G75 "tensor product with support from an ambient map counit equation"]
theorem supportTensorOf_comp_counit
    (supportAdj : P ⊣ H)
    (ambient : ∀ K M : D,
      P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M)
    (K M : D) :
    P.map (supportTensorOf supportAdj ambient K M) ≫ supportAdj.counit.app (K ⊗ M) =
      ambient K M := by
  change (supportAdj.homEquiv _ _).symm
      ((supportAdj.homEquiv _ _) (ambient K M)) = ambient K M
  exact (supportAdj.homEquiv _ _).symm_apply_apply (ambient K M)

section

variable (pullAdj : L ⊣ P) (supportAdj : P ⊣ H)
variable [L.OplaxMonoidal] [pullAdj.ProjectionFormula]

/-- The ambient tensor map underlying the tensor product with support. -/
@[stacks 0G75 "pushforward-side tensor map with support"]
noncomputable def supportTensorPush (K M : D) :
    P.obj ((L.obj K) ⊗ (H.obj M)) ⟶ K ⊗ M :=
  (pullAdj.projectionFormulaIso K (H.obj M)).inv ≫
    (𝟙 K ⊗ₘ supportAdj.counit.app M)

/-- The canonical tensor product with support, obtained by transposing the ambient tensor map. -/
@[stacks 0G75 "tensor product with support"]
noncomputable def supportTensor (K M : D) :
    (L.obj K) ⊗ (H.obj M) ⟶ H.obj (K ⊗ M) :=
  SupportTensor.ofMonoidal supportAdj K M (supportTensorPush pullAdj supportAdj K M)

/-- The ambient tensor maps form a natural transformation in both ambient arguments. -/
@[stacks 0G75 "pushforward-side tensor map with support"]
noncomputable def supportTensorPushNatTrans :
    (Functor.prod L H ⋙ MonoidalCategory.tensor C) ⋙ P ⟶
      MonoidalCategory.tensor D where
  app KM := supportTensorPush pullAdj supportAdj KM.1 KM.2
  naturality X Y f := by
    change P.map (L.map f.1 ⊗ₘ H.map f.2) ≫
        ((pullAdj.projectionFormulaIso Y.1 (H.obj Y.2)).inv ≫
          (𝟙 Y.1 ⊗ₘ supportAdj.counit.app Y.2)) =
      ((pullAdj.projectionFormulaIso X.1 (H.obj X.2)).inv ≫
          (𝟙 X.1 ⊗ₘ supportAdj.counit.app X.2)) ≫
        (f.1 ⊗ₘ f.2)
    have hK :
        P.map (L.map f.1 ⊗ₘ 𝟙 (H.obj X.2)) ≫
            (pullAdj.projectionFormulaIso Y.1 (H.obj X.2)).inv =
          (pullAdj.projectionFormulaIso X.1 (H.obj X.2)).inv ≫
            (f.1 ⊗ₘ 𝟙 (P.obj (H.obj X.2))) := by
      apply (cancel_mono (pullAdj.projectionFormulaIso Y.1 (H.obj X.2)).hom).1
      rw [Category.assoc, Category.assoc]
      rw [CategoryTheory.Adjunction.projectionFormulaIso_hom pullAdj Y.1 (H.obj X.2)]
      rw [pullAdj.projectionFormulaMate_natural_left]
      rw [← CategoryTheory.Adjunction.projectionFormulaIso_hom pullAdj X.1 (H.obj X.2)]
      simp
      rw [← Category.assoc, pullAdj.projectionFormulaMateInv_comp]
      simp
    have hM :
        P.map (𝟙 (L.obj Y.1) ⊗ₘ H.map f.2) ≫
            (pullAdj.projectionFormulaIso Y.1 (H.obj Y.2)).inv =
          (pullAdj.projectionFormulaIso Y.1 (H.obj X.2)).inv ≫
            (𝟙 Y.1 ⊗ₘ P.map (H.map f.2)) := by
      apply (cancel_mono (pullAdj.projectionFormulaIso Y.1 (H.obj Y.2)).hom).1
      rw [Category.assoc, Category.assoc]
      rw [CategoryTheory.Adjunction.projectionFormulaIso_hom pullAdj Y.1 (H.obj Y.2)]
      rw [pullAdj.projectionFormulaMate_natural_right]
      rw [← CategoryTheory.Adjunction.projectionFormulaIso_hom pullAdj Y.1 (H.obj X.2)]
      simp
      rw [← Category.assoc, pullAdj.projectionFormulaMateInv_comp]
      simp
    rw [← tensor_id_comp_id_tensor (H.map f.2) (L.map f.1)]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [hM]
    slice_lhs 1 2 => rw [hK]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [tensor_id_comp_id_tensor]
    have hc := supportAdj.counit.naturality f.2
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hc
    have hTensor :
        (f.1 ⊗ₘ P.map (H.map f.2)) ≫
            (𝟙 Y.1 ⊗ₘ supportAdj.counit.app Y.2) =
          (f.1 ⊗ₘ supportAdj.counit.app X.2) ≫ (𝟙 Y.1 ⊗ₘ f.2) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp]
      exact congrArg (fun q => f.1 ⊗ₘ q) hc
    slice_lhs 2 3 => rw [hTensor]
    slice_lhs 2 3 => rw [tensorHom_comp_tensorHom]
    slice_rhs 2 3 => rw [tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.id_comp]
    rfl

/-- Tensor products with support form a natural transformation in both ambient arguments. -/
@[stacks 0G75 "tensor product with support natural transformation"]
noncomputable def supportTensorNatTrans :
    Functor.prod L H ⋙ MonoidalCategory.tensor C ⟶
      MonoidalCategory.tensor D ⋙ H where
  app KM := supportTensor pullAdj supportAdj KM.1 KM.2
  naturality X Y f := by
    apply supportAdj.homEquiv_naturality_left_square
    exact (supportTensorPushNatTrans pullAdj supportAdj).naturality f

/-- For a fixed ambient left factor, tensor products with support are natural in the supported
right factor. -/
@[stacks 0G75 "fixed-left tensor product with support"]
noncomputable def supportTensorLeftNatTrans (K : D) :
    H ⋙ tensorLeft (L.obj K) ⟶ tensorLeft K ⋙ H where
  app M := supportTensor pullAdj supportAdj K M
  naturality M M' f := by
    refine supportAdj.homEquiv_naturality_left_square
      (f := L.obj K ◁ H.map f)
      (g := supportTensorPush pullAdj supportAdj K M')
      (h := supportTensorPush pullAdj supportAdj K M)
      (k := K ◁ f) ?_
    have h' := (supportTensorPushNatTrans pullAdj supportAdj).naturality
      (Prod.mkHom (𝟙 K) f)
    dsimp [supportTensorPushNatTrans] at h'
    have hw :
        P.map (𝟙 (L.obj K) ⊗ₘ H.map f) ≫
            supportTensorPush pullAdj supportAdj K M' =
          supportTensorPush pullAdj supportAdj K M ≫ (𝟙 K ⊗ₘ f) := by
      convert h' using 1 <;>
        simp only [Functor.prod_map, MonoidalCategory.tensor_map, L.map_id,
          Functor.comp_obj, MonoidalCategory.tensor_obj, Functor.prod_obj] <;> rfl
    simpa only [id_tensorHom] using hw

/-- For a fixed supported right factor, tensor products with support are natural in the ambient
left factor. -/
@[stacks 0G75 "fixed-right tensor product with support"]
noncomputable def supportTensorRightNatTrans (M : D) :
    L ⋙ tensorRight (H.obj M) ⟶ tensorRight M ⋙ H where
  app K := supportTensor pullAdj supportAdj K M
  naturality K K' f := by
    refine supportAdj.homEquiv_naturality_left_square
      (f := L.map f ▷ H.obj M)
      (g := supportTensorPush pullAdj supportAdj K' M)
      (h := supportTensorPush pullAdj supportAdj K M)
      (k := f ▷ M) ?_
    have h' := (supportTensorPushNatTrans pullAdj supportAdj).naturality
      (Prod.mkHom f (𝟙 M))
    dsimp [supportTensorPushNatTrans] at h'
    have hw :
        P.map (L.map f ⊗ₘ 𝟙 (H.obj M)) ≫
            supportTensorPush pullAdj supportAdj K' M =
          supportTensorPush pullAdj supportAdj K M ≫ (f ⊗ₘ 𝟙 M) := by
      convert h' using 1 <;>
        simp only [Functor.prod_map, MonoidalCategory.tensor_map, H.map_id,
          Functor.comp_obj, MonoidalCategory.tensor_obj, Functor.prod_obj] <;> rfl
    simpa only [tensorHom_id] using hw

/-- The component of `supportTensorPushNatTrans` is the ambient tensor map. -/
@[simp, stacks 0G75 "pushforward-side tensor map component"]
theorem supportTensorPushNatTrans_app (K M : D) :
    (supportTensorPushNatTrans pullAdj supportAdj).app (K, M) =
      supportTensorPush pullAdj supportAdj K M := by
  rfl

/-- The component of `supportTensorNatTrans` is the tensor product with support. -/
@[simp, stacks 0G75 "tensor product with support component"]
theorem supportTensorNatTrans_app (K M : D) :
    (supportTensorNatTrans pullAdj supportAdj).app (K, M) =
      supportTensor pullAdj supportAdj K M := by
  rfl

/-- The component of the fixed-left tensor-with-support transformation is `supportTensor`. -/
@[simp, stacks 0G75 "fixed-left tensor product with support component"]
theorem supportTensorLeftNatTrans_app (K M : D) :
    (supportTensorLeftNatTrans pullAdj supportAdj K).app M =
      supportTensor pullAdj supportAdj K M := by
  rfl

/-- The component of the fixed-right tensor-with-support transformation is `supportTensor`. -/
@[simp, stacks 0G75 "fixed-right tensor product with support component"]
theorem supportTensorRightNatTrans_app (K M : D) :
    (supportTensorRightNatTrans pullAdj supportAdj M).app K =
      supportTensor pullAdj supportAdj K M := by
  rfl

/-- The mate specification for `supportTensor`. -/
@[stacks 0G75 "tensor product with support mate specification"]
theorem supportTensor_spec (K M : D) :
    (supportAdj.homEquiv ((L.obj K) ⊗ (H.obj M)) (K ⊗ M)).symm
        (supportTensor pullAdj supportAdj K M) =
      supportTensorPush pullAdj supportAdj K M := by
  simpa only [supportTensor] using
    (SupportTensor.ofMonoidal_spec supportAdj K M
      (supportTensorPush pullAdj supportAdj K M))

/-- Applying the supporting left adjoint to `supportTensor` and then its counit recovers the
ambient tensor map. -/
@[stacks 0G75 "tensor product with support counit square"]
theorem supportTensor_commSq (K M : D) :
    CommSq
      (P.map (supportTensor pullAdj supportAdj K M))
      (supportTensorPush pullAdj supportAdj K M)
      (supportAdj.counit.app (K ⊗ M))
      (𝟙 (K ⊗ M)) := by
  constructor
  change P.map (SupportTensor.ofMonoidal supportAdj K M
      (supportTensorPush pullAdj supportAdj K M)) ≫
      supportAdj.counit.app (K ⊗ M) =
    supportTensorPush pullAdj supportAdj K M ≫ 𝟙 (K ⊗ M)
  rw [Category.comp_id]
  exact SupportTensor.ofMonoidal_comp_counit supportAdj K M
    (supportTensorPush pullAdj supportAdj K M)

/-- Equality form of the counit square for `supportTensor`. -/
@[stacks 0G75 "tensor product with support counit equation"]
theorem supportTensor_comp_counit (K M : D) :
    P.map (supportTensor pullAdj supportAdj K M) ≫
        supportAdj.counit.app (K ⊗ M) =
      supportTensorPush pullAdj supportAdj K M := by
  change (supportAdj.homEquiv _ _).symm
      ((supportAdj.homEquiv _ _) (supportTensorPush pullAdj supportAdj K M)) =
        supportTensorPush pullAdj supportAdj K M
  exact (supportAdj.homEquiv _ _).symm_apply_apply (supportTensorPush pullAdj supportAdj K M)

end

end CategoryTheory.Adjunction
