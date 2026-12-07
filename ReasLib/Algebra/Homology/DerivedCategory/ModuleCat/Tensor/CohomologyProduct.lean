module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Cohomology
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Braiding
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology products on derived module categories

@stack 068H

This file owns the chain-level cohomology product for module complexes and its transport to
the native cell-replacement derived tensor model. The product is computed on specified K-flat
representatives; no strong monoidal structure on the homotopy localization is required.
Historical model-parameter interfaces are retained for downstream compatibility.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct

universe u w

namespace CategoryTheory

section

variable {R : Type u} [CommRing R]

/-- The existing totalized monoidal structure on module cochain complexes, exposed with the
ring abstract so concrete limit-ring specializations need not repeat coherence inference. -/
noncomputable abbrev _root_.ModuleCat.cochainMonoidalCategory :
    MonoidalCategory (CochainComplex (ModuleCat R) ℤ) :=
  HomologicalComplex.monoidalCategory _ _

/-- The existing Koszul monoidal structure on the module homotopy category.
This does not make the localization from homotopy to derived modules strong monoidal. -/
noncomputable abbrev _root_.ModuleCat.homotopyMonoidalCategory :
    MonoidalCategory (HomotopyCategory (ModuleCat R) (up ℤ)) :=
  HomotopyCategory.Koszul.monoidalCategory

open HomologicalComplex

section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The signed tensor differential, directly from mathlib's totalization. -/
theorem moduleTensor_ι_d
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    ιTensorObj K L i j (i + j) rfl ≫ (K ⊗ L).d (i + j) (i + j + 1) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (L.X j)) ≫
        ιTensorObj K L (i + 1) j (i + j + 1) (add_right_comm i 1 j) +
      i.negOnePow • ((𝟙 (K.X i) ⊗ₘ L.d j (j + 1)) ≫
        ιTensorObj K L i (j + 1) (i + j + 1) (add_assoc i j 1).symm) := by
  change ιMapBifunctor K L (curriedTensor (ModuleCat R)) (up ℤ) i j (i + j) rfl ≫
    (mapBifunctor K L (curriedTensor (ModuleCat R)) (up ℤ)).d _ _ = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel i (i + 1) from rfl) j _
      (add_right_comm i 1 j),
    mapBifunctor.d₂_eq _ _ _ _ i (show (up ℤ).Rel j (j + 1) from rfl) _
      (add_assoc i j 1).symm]
  change (1 : ℤˣ) • ((K.d i (i + 1) ▷ L.X j) ≫ _) +
    i.negOnePow • ((K.X i ◁ L.d j (j + 1)) ≫ _) = _
  simp [Units.smul_def, tensorHom_id, id_tensorHom]

/-- The same differential formula with displayed successor and target degrees. This avoids
transporting summand inclusions across degree equalities inside a dependent expression. -/
theorem moduleTensor_ι_d_to
    (K L : CochainComplex (ModuleCat R) ℤ) (i j i' j' n : ℤ)
    (hi : i + 1 = i') (hj : j + 1 = j') (hn : i + j + 1 = n) :
    ιTensorObj K L i j (i + j) rfl ≫ (K ⊗ L).d (i + j) n =
      (K.d i i' ⊗ₘ 𝟙 (L.X j)) ≫
        ιTensorObj K L i' j n (by omega) +
      i.negOnePow • ((𝟙 (K.X i) ⊗ₘ L.d j j') ≫
        ιTensorObj K L i j' n (by omega)) := by
  subst i'
  subst j'
  subst n
  exact moduleTensor_ι_d K L i j

/-- The tensor of two cycle inclusions has zero differential in total cochain degree i + j. -/
@[stacks 068H "cycle tensors are cycles in total degree"]
lemma cycleTensorToComponent_d_eq_zero
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    ((((K.iCycles i) ⊗ₘ (L.iCycles j) : K.cycles i ⊗ L.cycles j ⟶ K.X i ⊗ L.X j) ≫
      (HomologicalComplex.ιTensorObj K L i j (i + j) rfl :
        K.X i ⊗ L.X j ⟶ (K ⊗ L).X (i + j))) ≫
      (K ⊗ L).d (i + j) (i + j + 1) = 0) := by
  rw [Category.assoc, moduleTensor_ι_d]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, iCycles_d,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    Limits.zero_comp, smul_zero, add_zero, zero_add]

/-- The cocycle pairing used by the module tensor product. -/
noncomputable def moduleTensorCycles
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.cycles i ⊗ L.cycles j ⟶ (K ⊗ L).homology (i + j) :=
  (K ⊗ L).liftCycles
    ((K.iCycles i ⊗ₘ L.iCycles j) ≫ ιTensorObj K L i j (i + j) rfl)
    (i + j + 1) (CochainComplex.next ℤ (i + j))
    (cycleTensorToComponent_d_eq_zero K L i j) ≫ (K ⊗ L).homologyπ (i + j)

/-- A boundary in the right factor pairs trivially with a cycle. The Koszul sign
is a unit, so the signed boundary has the same zero homology class. -/
theorem moduleTensorCycles_boundary_right_tensor
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    (𝟙 (K.cycles i) ⊗ₘ (L.sc j).toCycles) ≫ moduleTensorCycles K L i j = 0 := by
  rw [← cancel_mono ((K ⊗ L).homologyι (i + j))]
  simp only [moduleTensorCycles, Category.assoc, homology_π_ι,
    liftCycles_i_assoc, Limits.zero_comp]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.id_comp]
  change ((K.iCycles i ⊗ₘ ((L.sc j).toCycles ≫ (L.sc j).iCycles)) ≫ _) ≫ _ = 0
  rw [ShortComplex.toCycles_i]
  change ((K.iCycles i ⊗ₘ L.d ((up ℤ).prev j) j) ≫
    ιTensorObj K L i j (i + j) rfl) ≫ (K ⊗ L).pOpcycles (i + j) = 0
  erw [CochainComplex.prev]
  have hd := moduleTensor_ι_d_to K L i (j - 1) (i + 1) j (i + j)
    rfl (by omega) (by omega)
  have hz := congrArg (fun f =>
    ((K.iCycles i ⊗ₘ 𝟙 (L.X (j - 1))) ≫ f) ≫ (K ⊗ L).pOpcycles (i + j)) hd
  simp only [Category.assoc, d_pOpcycles, Limits.comp_zero] at hz
  simpa only [Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp,
    ← Category.assoc, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, iCycles_d,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add,
    smul_eq_zero_iff_eq] using hz.symm

/-- A boundary in the left factor pairs trivially with a cycle. -/
theorem moduleTensorCycles_boundary_left_tensor
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    ((K.sc i).toCycles ⊗ₘ 𝟙 (L.cycles j)) ≫ moduleTensorCycles K L i j = 0 := by
  rw [← cancel_mono ((K ⊗ L).homologyι (i + j))]
  simp only [moduleTensorCycles, Category.assoc, homology_π_ι,
    liftCycles_i_assoc, Limits.zero_comp]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.id_comp]
  change ((((K.sc i).toCycles ≫ (K.sc i).iCycles) ⊗ₘ L.iCycles j) ≫ _) ≫ _ = 0
  rw [ShortComplex.toCycles_i]
  change ((K.d ((up ℤ).prev i) i ⊗ₘ L.iCycles j) ≫
    ιTensorObj K L i j (i + j) rfl) ≫ (K ⊗ L).pOpcycles (i + j) = 0
  erw [CochainComplex.prev]
  have hd := moduleTensor_ι_d_to K L (i - 1) j i (j + 1) (i + j)
    (by omega) rfl (by omega)
  have hz := congrArg (fun f =>
    ((𝟙 (K.X (i - 1)) ⊗ₘ L.iCycles j) ≫ f) ≫ (K ⊗ L).pOpcycles (i + j)) hd
  simp only [Category.assoc, d_pOpcycles, Limits.comp_zero] at hz
  simpa only [Preadditive.comp_add, Preadditive.add_comp,
    Linear.comp_units_smul, Linear.units_smul_comp,
    ← Category.assoc, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, iCycles_d,
    MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add,
    smul_eq_zero_iff_eq] using hz.symm

/- The following named propositions are the boundary descent obligations for the two successive
homology quotients. -/
theorem moduleTensorCycles_boundary_right
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    (L.sc j).toCycles ≫ MonoidalClosed.curry (moduleTensorCycles K L i j) = 0 := by
  rw [← MonoidalClosed.curry_natural_left]
  change MonoidalClosed.curry
    ((𝟙 _ ⊗ₘ (L.sc j).toCycles) ≫ moduleTensorCycles K L i j) = 0
  rw [moduleTensorCycles_boundary_right_tensor]
  ext x
  rfl

noncomputable def moduleTensorHomologyRight
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.cycles i ⊗ L.homology j ⟶ (K ⊗ L).homology (i + j) :=
  MonoidalClosed.uncurry
    ((L.sc j).descHomology (MonoidalClosed.curry (moduleTensorCycles K L i j))
      (moduleTensorCycles_boundary_right K L i j))

/-- The first quotient retains the prescribed value on cocycles. -/
@[reassoc]
theorem moduleTensorHomologyRight_π
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.cycles i ◁ L.homologyπ j ≫ moduleTensorHomologyRight K L i j =
      moduleTensorCycles K L i j := by
  rw [moduleTensorHomologyRight, ← MonoidalClosed.uncurry_natural_left]
  change MonoidalClosed.uncurry ((L.sc j).homologyπ ≫ _) = _
  rw [ShortComplex.π_descHomology, MonoidalClosed.uncurry_curry]

theorem moduleTensorCycles_boundary_left
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    (K.sc i).toCycles ≫ MonoidalClosed.curry
      ((β_ (L.homology j) (K.cycles i)).hom ≫ moduleTensorHomologyRight K L i j) = 0 := by
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  simp only [MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp]
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (tensorRight ((K.sc i).X₁))
  haveI : Epi (L.homologyπ j ▷ (K.sc i).X₁) :=
    inferInstanceAs (Epi ((tensorRight ((K.sc i).X₁)).map (L.homologyπ j)))
  rw [← cancel_epi (L.homologyπ j ▷ (K.sc i).X₁)]
  simp only [Limits.comp_zero]
  rw [← MonoidalCategory.whisker_exchange_assoc]
  change L.cycles j ◁ (K.sc i).toCycles ≫
    (L.homologyπ j ▷ K.cycles i) ≫
      (β_ (L.homology j) (K.cycles i)).hom ≫ moduleTensorHomologyRight K L i j = 0
  rw [BraidedCategory.braiding_naturality_left_assoc, moduleTensorHomologyRight_π]
  erw [BraidedCategory.braiding_naturality_right_assoc]
  change (β_ (L.cycles j) (K.sc i).X₁).hom ≫
    (((K.sc i).toCycles ⊗ₘ 𝟙 _) ≫ moduleTensorCycles K L i j) = 0
  rw [moduleTensorCycles_boundary_left_tensor, Limits.comp_zero]

noncomputable def moduleCochainProduct
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.homology i ⊗ L.homology j ⟶ (K ⊗ L).homology (i + j) :=
  (β_ (K.homology i) (L.homology j)).hom ≫
    MonoidalClosed.uncurry
      ((K.sc i).descHomology
        (MonoidalClosed.curry
          ((β_ (L.homology j) (K.cycles i)).hom ≫ moduleTensorHomologyRight K L i j))
        (moduleTensorCycles_boundary_left K L i j))

/-- Changing either cocycle representative preserves the prescribed homology class. -/
@[reassoc]
theorem moduleCochainProduct_π
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    (K.homologyπ i ⊗ₘ L.homologyπ j) ≫ moduleCochainProduct K L i j =
      moduleTensorCycles K L i j := by
  simp only [moduleCochainProduct, ← Category.assoc]
  rw [BraidedCategory.braiding_naturality]
  rw [Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left]
  change (β_ (K.cycles i) (L.cycles j)).hom ≫
    (L.homologyπ j ▷ K.cycles i) ≫
      MonoidalClosed.uncurry ((K.sc i).homologyπ ≫ _) = _
  rw [ShortComplex.π_descHomology, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc,
    moduleTensorHomologyRight_π]
  simp

/-- The chain-level product map on cohomology for cochain complexes of R-modules. -/
@[stacks 068H "chain-level cohomology product"]
noncomputable def cochainCohomologyProduct
    (K L : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.homology i ⊗ L.homology j ⟶ (K ⊗ L).homology (i + j) :=
  moduleCochainProduct K L i j

/-- The cocycle pairing commutes with maps in both complexes. -/
@[reassoc]
theorem moduleTensorCycles_naturality
    {K K' L L' : CochainComplex (ModuleCat R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') (i j : ℤ) :
    (cyclesMap f i ⊗ₘ cyclesMap g j) ≫ moduleTensorCycles K' L' i j =
      moduleTensorCycles K L i j ≫ homologyMap (f ⊗ₘ g) (i + j) := by
  rw [← cancel_mono ((K' ⊗ L').homologyι (i + j))]
  simp only [moduleTensorCycles, Category.assoc, homology_π_ι,
    liftCycles_i_assoc, homologyι_naturality, homology_π_ι_assoc]
  rw [tensorHom_comp_tensorHom_assoc, cyclesMap_i, cyclesMap_i,
    ← tensorHom_comp_tensorHom_assoc, p_opcyclesMap]
  have hι : ιTensorObj K L i j (i + j) rfl ≫ (f ⊗ₘ g).f (i + j) =
      (f.f i ⊗ₘ g.f j) ≫ ιTensorObj K' L' i j (i + j) rfl := by
    change ιMapBifunctor K L (curriedTensor (ModuleCat R)) (up ℤ)
      i j (i + j) rfl ≫ (mapBifunctorMap f g _ _).f (i + j) = _
    rw [ι_mapBifunctorMap]
    change (f.f i ▷ L.X j) ≫ (K'.X i ◁ g.f j) ≫ _ = _
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def]
  simp only [Category.assoc, reassoc_of% hι]

/-- The product on ordinary cochain cohomology is natural in both variables. -/
@[reassoc]
theorem cochainCohomologyProduct_naturality
    {K K' L L' : CochainComplex (ModuleCat R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') (i j : ℤ) :
    (homologyMap f i ⊗ₘ homologyMap g j) ≫ cochainCohomologyProduct K' L' i j =
      cochainCohomologyProduct K L i j ≫ homologyMap (f ⊗ₘ g) (i + j) := by
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (tensorRight (L.cycles j))
  haveI : Epi (K.homologyπ i ▷ L.cycles j) :=
    inferInstanceAs (Epi ((tensorRight (L.cycles j)).map (K.homologyπ i)))
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (tensorLeft (K.homology i))
  haveI : Epi (K.homology i ◁ L.homologyπ j) :=
    inferInstanceAs (Epi ((tensorLeft (K.homology i)).map (L.homologyπ j)))
  haveI : Epi (K.homologyπ i ⊗ₘ L.homologyπ j) := by
    rw [MonoidalCategory.tensorHom_def]
    infer_instance
  rw [← cancel_epi (K.homologyπ i ⊗ₘ L.homologyπ j)]
  simp only [cochainCohomologyProduct, Category.assoc,
    tensorHom_comp_tensorHom_assoc]
  erw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  rw [← tensorHom_comp_tensorHom_assoc, moduleCochainProduct_π,
    moduleCochainProduct_π_assoc]
  exact moduleTensorCycles_naturality f g i j

end

variable [hD : HasDerivedCategory.{w} (ModuleCat R)]

/-- Apply the native K-flat tensor functor to two displayed maps into localized complexes,
then expose the tensor of their specified cell replacements. The source is the canonical
fixed-right derived tensor, with no ambient derived monoidal structure. -/
noncomputable def kFlatDerivedTensorToCellsWith
    (K L : DerivedCategory (ModuleCat R))
    (P Q : CochainComplex (ModuleCat R) ℤ)
    (f : K ⟶ DerivedCategory.Q.obj P) (g : L ⟶ DerivedCategory.Q.obj Q) :
    K ⊗[R]^L L ⟶ DerivedCategory.Q.obj
      (ModuleCat.CellReplacement.replacement P ⊗ ModuleCat.CellReplacement.replacement Q) :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (ModuleCat.DerivedTensorConstruction.model R) L
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L) K).hom ≫
    (ModuleCat.DerivedTensorConstruction.derived R).map (Prod.mkHom f g) ≫
    (ModuleCat.DerivedTensorConstruction.fac R).hom.app (P, Q)

/-- The specified K-flat representative: apply the displayed cell construction to the
localization's complex representative. No K-flat object is selected from an existence theorem. -/
noncomputable def cohomologyProductRepresentative (K : DerivedCategory (ModuleCat R)) :
    CochainComplex (ModuleCat R) ℤ :=
  ModuleCat.CellReplacement.replacement (DerivedCategory.Q.objPreimage K)

/-- The displayed representative is K-flat by the module tensor producer. -/
theorem cohomologyProductRepresentative_isKFlat (K : DerivedCategory (ModuleCat R)) :
    (cohomologyProductRepresentative K).IsKFlat :=
  ModuleCat.DerivedTensorConstruction.replacement_isKFlat R (DerivedCategory.Q.objPreimage K)

/-- Localize the specified cell augmentation and then identify the original representative. -/
noncomputable def cohomologyProductRepresentativeIso (K : DerivedCategory (ModuleCat R)) :
    DerivedCategory.Q.obj (cohomologyProductRepresentative K) ≅ K :=
  ModuleCat.DerivedTensorConstruction.inputAugmentationIso (DerivedCategory.Q.objPreimage K) ≪≫
    DerivedCategory.Q.objObjPreimageIso K

/-- Compare the tensor of the specified cell representatives with fixed-right derived tensoring.
The first leg is the native producer comparison, and the last is uniqueness of fixed-right
left-derived models. This does not compare the tensor of arbitrary unresolved preimages. -/
noncomputable def cohomologyProductRepresentativeTensorIso
    (K L : DerivedCategory (ModuleCat R)) :
    DerivedCategory.Q.obj
      (cohomologyProductRepresentative K ⊗ cohomologyProductRepresentative L) ≅ K ⊗[R]^L L :=
  (ModuleCat.DerivedTensorConstruction.fac R).symm.app
      (DerivedCategory.Q.objPreimage K, DerivedCategory.Q.objPreimage L) ≪≫
    (ModuleCat.DerivedTensorConstruction.derived R).mapIso
      ((DerivedCategory.Q.objObjPreimageIso K).prod
        (DerivedCategory.Q.objObjPreimageIso L)) ≪≫
    (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (ModuleCat.DerivedTensorConstruction.model R) L
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L) K).symm

/-- The cohomology product computed on specified K-flat representatives, for any presentation of
`D(R)`. It needs neither an ambient derived monoidal structure nor a monoidal localization. -/
@[stacks 068H "K-flat derived cohomology product"]
noncomputable def kFlatDerivedCohomologyProductWith (i j : ℤ)
    (K L : DerivedCategory (ModuleCat R)) :
    ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat R) j).obj L) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).obj (K ⊗[R]^L L) :=
  let K' := cohomologyProductRepresentative K
  let L' := cohomologyProductRepresentative L
  ((((DerivedCategory.homologyFunctor (ModuleCat R) i).mapIso
        (cohomologyProductRepresentativeIso K)).inv ⊗ₘ
      ((DerivedCategory.homologyFunctor (ModuleCat R) j).mapIso
        (cohomologyProductRepresentativeIso L)).inv) ≫
    (((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).hom.app K') ⊗ₘ
      ((DerivedCategory.homologyFunctorFactors (ModuleCat R) j).hom.app L')) ≫
    cochainCohomologyProduct K' L' i j ≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) (i + j)).inv.app (K' ⊗ L')) ≫
      (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).map
        (cohomologyProductRepresentativeTensorIso K L).hom)

section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Internal functors for descending the concrete cocycle product. -/
namespace NativeCohomologyProduct

abbrev q : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R) :=
  DerivedCategory.Q

abbrev source (i j : ℤ) :
    DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).prod
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j) ⋙
      MonoidalCategory.tensor (ModuleCat.{u} R)

abbrev cochainSource (i j : ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ ⥤ ModuleCat.{u} R :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) i).prod
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) j) ⋙
      MonoidalCategory.tensor (ModuleCat.{u} R)

def cochainPairing (i j : ℤ) :
    cochainSource (R := R) i j ⟶
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) (i + j) where
  app X := cochainCohomologyProduct X.1 X.2 i j
  naturality _ _ f := cochainCohomologyProduct_naturality f.1 f.2 i j

/-- Homology inverts the specified, proven quasi-isomorphic cell augmentation. -/
def augmentationIso (n : ℤ) :
    ModuleCat.CellReplacement.functor R ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) n ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) n := by
  let α := Functor.whiskerRight (ModuleCat.CellReplacement.augmentationNatTrans R)
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) n)
  haveI : ∀ A, IsIso (α.app A) := fun A => by
    haveI := ModuleCat.CellReplacement.augmentation_quasiIso A
    change IsIso (HomologicalComplex.homologyMap (ModuleCat.CellReplacement.augmentation A) n)
    infer_instance
  letI := NatIso.isIso_of_isIso_app α
  exact asIso α

@[simp]
theorem augmentationIso_hom_app (n : ℤ) (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (augmentationIso (R := R) n).hom.app A =
      HomologicalComplex.homologyMap (ModuleCat.CellReplacement.augmentation A) n := rfl

/-- The ordinary product, with both inputs replaced and the output exposed by `fac`. -/
def onCochains (i j : ℤ) :
    (q.prod q) ⋙ source (R := R) i j ⟶
      (q.prod q) ⋙
        (ModuleCat.DerivedTensorConstruction.derived R ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)) := by
  let P : CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ ⥤
      CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ :=
    (ModuleCat.CellReplacement.functor R).prod (ModuleCat.CellReplacement.functor R)
  let T := MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (up ℤ) (i + j)
  let α : (q.prod q) ⋙ source (R := R) i j ⟶ cochainSource (R := R) i j :=
    (Functor.isoWhiskerRight
      (NatIso.prod (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i)
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j))
      (MonoidalCategory.tensor (ModuleCat.{u} R))).hom
  let β : cochainSource (R := R) i j ⟶ P ⋙ cochainSource (R := R) i j :=
    (Functor.isoWhiskerRight
      (NatIso.prod (augmentationIso (R := R) i) (augmentationIso (R := R) j))
      (MonoidalCategory.tensor (ModuleCat.{u} R))).inv
  let γ : P ⋙ cochainSource (R := R) i j ⟶ (P ⋙ T) ⋙ F :=
    Functor.whiskerLeft P (cochainPairing (R := R) i j)
  let δ : (P ⋙ T) ⋙ F ⟶ ModuleCat.DerivedTensorConstruction.cochain R ⋙ H :=
    (Functor.isoWhiskerLeft (P ⋙ T)
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j))).inv
  let ε : ModuleCat.DerivedTensorConstruction.cochain R ⋙ H ⟶
      (q.prod q) ⋙ (ModuleCat.DerivedTensorConstruction.derived R ⋙ H) :=
    (Functor.isoWhiskerRight (ModuleCat.DerivedTensorConstruction.fac R) H).inv
  exact α ≫ β ≫ γ ≫ δ ≫ ε

/-- Descend the displayed cell product through localization in both variables. -/
def pairing (i j : ℤ) :
    source (R := R) i j ⟶ ModuleCat.DerivedTensorConstruction.derived R ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j) :=
  Localization.liftNatTrans (q.prod q)
    ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).prod
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)))
    ((q (R := R)).prod (q (R := R)) ⋙ source (R := R) i j)
    ((q (R := R)).prod (q (R := R)) ⋙
      (ModuleCat.DerivedTensorConstruction.derived R ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)))
    (source (R := R) i j)
    (ModuleCat.DerivedTensorConstruction.derived R ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j))
    (onCochains (R := R) i j)

@[simp]
theorem pairing_app_Q (i j : ℤ) (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (pairing (R := R) i j).app (DerivedCategory.Q.obj A, DerivedCategory.Q.obj B) =
      (onCochains (R := R) i j).app (A, B) := by
  change (pairing (R := R) i j).app
    (((@q R _ hD).prod (@q R _ hD)).obj (A, B)) = _
  dsimp only [pairing]
  rw [Localization.liftNatTrans_app]
  simp [Localization.Lifting.compLeft]

/-- The input comparison is the inverse of the actual localized augmentation. -/
theorem input_comparison (n : ℤ) (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.app A ≫
        (augmentationIso (R := R) n).inv.app A =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          (ModuleCat.DerivedTensorConstruction.inputAugmentationIso A).inv ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.app
          (ModuleCat.CellReplacement.replacement A) := by
  rw [← cancel_mono ((augmentationIso (R := R) n).hom.app A)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [augmentationIso_hom_app]
  rw [← DerivedCategory.homologyFunctorFactors_hom_naturality]
  rw [← Category.assoc, ← Functor.map_comp]
  change _ = (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
    ((ModuleCat.DerivedTensorConstruction.inputAugmentationIso A).inv ≫
      (ModuleCat.DerivedTensorConstruction.inputAugmentationIso A).hom) ≫ _
  simp

end NativeCohomologyProduct

/-- The native and canonical bifunctor comparisons have the same counit normalization. -/
theorem nativeCohomologyProduct_isoOf_hom (L : DerivedCategory (ModuleCat.{u} R)) :
    (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoOf
      (ModuleCat.DerivedTensorConstruction.model R) L
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L)).hom =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.iso L).hom ≫
      (ModuleCat.DerivedTensorConstruction.rightCanonicalIso R L).hom := by
  apply Functor.leftDerived_ext (ModuleCat.DerivedTensorConstruction.rightFunctor R L)
    (ModuleCat.DerivedTensorConstruction.rightCounit R L)
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))
  rw [Functor.whiskerLeft_comp, Category.assoc,
    ModuleCat.DerivedTensorConstruction.rightCanonicalIso_counit,
    DerivedCategory.DerivedTensor.Bifunctor.Right.iso_counit]
  exact DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoOf_counit
    (ModuleCat.DerivedTensorConstruction.model R) L
    (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L)

/-- The native cell comparison preserves the canonical counit on localized complexes.
The normalization is obtained from the actual homotopy counit and its specified transports. -/
@[reassoc]
theorem nativeCohomologyProduct_canonicalIso_counit
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (ModuleCat.DerivedTensorConstruction.canonicalIso R).hom.app
        (DerivedCategory.Q.obj A, DerivedCategory.Q.obj B) ≫
      (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B) =
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B := by
  let G := DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R)
  let N := ModuleCat.DerivedTensorConstruction.derived R
  let γ := (ModuleCat.DerivedTensorConstruction.canonicalIso R).hom
  let β := DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R)
  let i := ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app A).prod
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app B)
  let X := ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A,
    (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj B)
  let t := DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso A B
  have hγ : Functor.whiskerLeft
      (DerivedCategory.DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) γ ≫
        ModuleCat.DerivedTensorConstruction.homotopyCounit R = β :=
    ModuleCat.DerivedTensorConstruction.extensionLift_fac G β
  have hε : N.map i.inv ≫
      (ModuleCat.DerivedTensorConstruction.homotopyCounit R).app X ≫ t.hom =
      (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B) := by
    change N.map i.inv ≫ (N.map i.hom ≫ _ ≫ t.inv) ≫ t.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← N.map_comp_assoc, Iso.inv_hom_id, N.map_id, Category.id_comp]
    rfl
  have hc := congrArg (fun f ↦ G.map i.inv ≫ f ≫ t.hom) (congr_app hγ X)
  have hn := congrArg (fun f ↦ f ≫
      (ModuleCat.DerivedTensorConstruction.homotopyCounit R).app X ≫ t.hom)
    (γ.naturality i.inv)
  have hε' := congrArg (fun f ↦ γ.app (DerivedCategory.Q.obj A, DerivedCategory.Q.obj B) ≫ f) hε
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc] at hc hn hε'
  exact hε'.symm.trans (hn.symm.trans hc)

/-- The canonical bifunctor counit on complexes is natural in both actual chain maps. -/
@[reassoc]
theorem nativeCohomologyProduct_bifunctorCounit_naturality
    {A A' B B' : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ A') (g : B ⟶ B') :
    DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (DerivedCategory.Q.map f) (DerivedCategory.Q.map g)) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A' B' =
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B ≫
      DerivedCategory.Q.map (f ⊗ₘ g) := by
  let α : (DerivedCategory.Q.prod DerivedCategory.Q) ⋙
      DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R) ⟶
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙ DerivedCategory.Q :=
    Functor.whiskerRight
        (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
          (C := ModuleCat.{u} R)).inv
        DerivedCategory.DerivedTensor.Bifunctor.functor ≫
      Functor.whiskerLeft DerivedCategory.DerivedTensor.Bifunctor.complexQuotient
        DerivedCategory.DerivedTensor.Bifunctor.counit ≫
      (DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso (C := ModuleCat.{u} R)).hom
  have happ (P Q : CochainComplex (ModuleCat.{u} R) ℤ) :
      α.app (P, Q) = DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ P Q := by
    simp only [α, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso_app]
    rfl
  have h := α.naturality (Prod.mkHom f g)
  rw [happ, happ] at h
  exact h

/-- The fixed-right comparison to native cells and the comparison to the canonical bifunctor
have the same augmentation counit. This identifies the maps used by the cohomology product. -/
@[reassoc]
theorem nativeCohomologyProduct_fixedRight_counit
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (ModuleCat.DerivedTensorConstruction.model R) (DerivedCategory.Q.obj B)
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R (DerivedCategory.Q.obj B))
      (DerivedCategory.Q.obj A)).hom ≫
        (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B) =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B := by
  have h := congr_app (nativeCohomologyProduct_isoOf_hom (R := R)
    (DerivedCategory.Q.obj B)) (DerivedCategory.Q.obj A)
  dsimp only [NatTrans.comp_app] at h
  change (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoOf
    (ModuleCat.DerivedTensorConstruction.model R) (DerivedCategory.Q.obj B)
    (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R (DerivedCategory.Q.obj B))).hom.app
      (DerivedCategory.Q.obj A) ≫ _ = _
  rw [h, Category.assoc]
  exact congrArg (fun f ↦
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
      (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫ f)
    (nativeCohomologyProduct_canonicalIso_counit A B)

/-- The fixed-right comparison intertwines the actual derived map in both variables with
its native cell-model realization. -/
@[reassoc]
theorem nativeCohomologyProduct_tensorHom
    {K K' L L' : DerivedCategory (ModuleCat.{u} R)} (f : K ⟶ K') (g : L ⟶ L') :
    (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (ModuleCat.DerivedTensorConstruction.model R) L
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L) K).hom ≫
        (ModuleCat.DerivedTensorConstruction.derived R).map (Prod.mkHom f g) =
    DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g ≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
        (ModuleCat.DerivedTensorConstruction.model R) L'
        (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L') K').hom := by
  have h (A B : DerivedCategory (ModuleCat.{u} R)) := congr_app
    (nativeCohomologyProduct_isoOf_hom (R := R) B) A
  dsimp only [NatTrans.comp_app] at h
  dsimp only [DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf, Iso.app_hom]
  erw [h K L, h K' L']
  simp only [Category.assoc]
  change (DerivedCategory.DerivedTensor.Bifunctor.Right.iso L).hom.app K ≫
    (ModuleCat.DerivedTensorConstruction.canonicalIso R).hom.app (K, L) ≫ _ = _
  erw [← (ModuleCat.DerivedTensorConstruction.canonicalIso R).hom.naturality]
  simp only [DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom,
    Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

namespace NativeCohomologyProduct

/-- Computation of the descended product on localized complexes. -/
theorem onCochains_app (i j : ℤ) (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (onCochains (R := R) i j).app (A, B) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
          (ModuleCat.DerivedTensorConstruction.inputAugmentationIso A).inv ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map
          (ModuleCat.DerivedTensorConstruction.inputAugmentationIso B).inv) ≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app
          (ModuleCat.CellReplacement.replacement A) ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app
          (ModuleCat.CellReplacement.replacement B)) ≫
      cochainCohomologyProduct (ModuleCat.CellReplacement.replacement A)
        (ModuleCat.CellReplacement.replacement B) i j ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app
        (ModuleCat.CellReplacement.replacement A ⊗ ModuleCat.CellReplacement.replacement B) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        ((ModuleCat.DerivedTensorConstruction.fac R).inv.app (A, B)) := by
  change ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app A ⊗ₘ
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app B) ≫
    ((augmentationIso (R := R) i).inv.app A ⊗ₘ
      (augmentationIso (R := R) j).inv.app B) ≫
    cochainCohomologyProduct (ModuleCat.CellReplacement.replacement A)
      (ModuleCat.CellReplacement.replacement B) i j ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app
      (ModuleCat.CellReplacement.replacement A ⊗ ModuleCat.CellReplacement.replacement B) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
      ((ModuleCat.DerivedTensorConstruction.fac R).inv.app (A, B)) = _
  rw [tensorHom_comp_tensorHom_assoc, input_comparison, input_comparison,
    ← tensorHom_comp_tensorHom_assoc]

/-- Evaluation on arbitrary objects is transport from their specified localization preimages. -/
theorem pairing_app (i j : ℤ) (K L : DerivedCategory (ModuleCat.{u} R)) :
    (pairing (R := R) i j).app (K, L) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
          (DerivedCategory.Q.objObjPreimageIso K).inv ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map
          (DerivedCategory.Q.objObjPreimageIso L).inv) ≫
      (onCochains (R := R) i j).app
        (DerivedCategory.Q.objPreimage K, DerivedCategory.Q.objPreimage L) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        ((ModuleCat.DerivedTensorConstruction.derived R).map
          (Prod.mkHom (DerivedCategory.Q.objObjPreimageIso K).hom
            (DerivedCategory.Q.objObjPreimageIso L).hom)) := by
  let e := (DerivedCategory.Q.objObjPreimageIso K).prod
    (DerivedCategory.Q.objObjPreimageIso L)
  have h := congrArg (fun t => t ≫
      (ModuleCat.DerivedTensorConstruction.derived R ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map e.hom)
    ((pairing (R := R) i j).naturality e.inv)
  simpa [e, source, Category.assoc, ← Functor.map_comp] using h.symm

end NativeCohomologyProduct

/-- The existing K-flat formula is the descended cell pairing, followed by the actual
fixed-right model comparison. -/
theorem kFlatDerivedCohomologyProductWith_eq_pairing (i j : ℤ)
    (K L : DerivedCategory (ModuleCat.{u} R)) :
    kFlatDerivedCohomologyProductWith i j K L =
      (NativeCohomologyProduct.pairing (R := R) i j).app (K, L) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
            (ModuleCat.DerivedTensorConstruction.model R) L
            (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L) K).inv := by
  rw [NativeCohomologyProduct.pairing_app, NativeCohomologyProduct.onCochains_app]
  simp only [kFlatDerivedCohomologyProductWith, cohomologyProductRepresentative,
    cohomologyProductRepresentativeIso, cohomologyProductRepresentativeTensorIso,
    Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Functor.map_comp, Iso.prod_hom,
    tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.app_hom, Iso.symm_hom, Category.assoc]

/-- Naturality in arbitrary derived morphisms, using the fixed-right derived tensor map
in both variables. No ambient monoidal structure on the derived category is assumed. -/
@[reassoc]
theorem kFlatDerivedCohomologyProductWith_naturality (i j : ℤ)
    {K K' L L' : DerivedCategory (ModuleCat.{u} R)} (f : K ⟶ K') (g : L ⟶ L') :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map f ⊗ₘ
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map g) ≫
        kFlatDerivedCohomologyProductWith i j K' L' =
      kFlatDerivedCohomologyProductWith i j K L ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g) := by
  let e := DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
    (ModuleCat.DerivedTensorConstruction.model R) L
    (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L) K
  let e' := DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
    (ModuleCat.DerivedTensorConstruction.model R) L'
    (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R L') K'
  have ht : (ModuleCat.DerivedTensorConstruction.derived R).map (Prod.mkHom f g) ≫
      e'.inv = e.inv ≫ DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g := by
    apply (cancel_epi e.hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    erw [nativeCohomologyProduct_tensorHom]
    change (DerivedCategory.DerivedTensor.Bifunctor.Right.tensorHom f g ≫ e'.hom) ≫
      e'.inv = _
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [kFlatDerivedCohomologyProductWith_eq_pairing,
    kFlatDerivedCohomologyProductWith_eq_pairing]
  simp only [Category.assoc]
  change (NativeCohomologyProduct.source (R := R) i j).map (Prod.mkHom f g) ≫ _ = _
  rw [← Category.assoc, (NativeCohomologyProduct.pairing (R := R) i j).naturality]
  simp only [Functor.comp_map, Category.assoc]
  rw [← Functor.map_comp, ht, Functor.map_comp]

namespace NativeCohomologyProduct

/-- After the actual augmentation counit, the descended product is the ordinary cochain product.
This equation holds even for unresolved inputs; on K-flat inputs the counit is invertible. -/
theorem onCochains_counit (i j : ℤ) (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    (onCochains (R := R) i j).app (A, B) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          ((ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B)) =
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app A ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app B) ≫
      cochainCohomologyProduct A B i j ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app (A ⊗ B) := by
  change (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app A ⊗ₘ
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app B) ≫
    ((augmentationIso (R := R) i).inv.app A ⊗ₘ
      (augmentationIso (R := R) j).inv.app B) ≫
    cochainCohomologyProduct (ModuleCat.CellReplacement.replacement A)
      (ModuleCat.CellReplacement.replacement B) i j ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app
      (ModuleCat.CellReplacement.replacement A ⊗ ModuleCat.CellReplacement.replacement B) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
      ((ModuleCat.DerivedTensorConstruction.fac R).inv.app (A, B))) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
      ((ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B)) = _
  have hc : (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B) =
      (ModuleCat.DerivedTensorConstruction.fac R).hom.app (A, B) ≫
        DerivedCategory.Q.map (ModuleCat.CellReplacement.augmentation A ⊗ₘ
          ModuleCat.CellReplacement.augmentation B) := rfl
  rw [hc, Functor.map_comp]
  have hh :
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          ((ModuleCat.DerivedTensorConstruction.fac R).inv.app (A, B)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          ((ModuleCat.DerivedTensorConstruction.fac R).hom.app (A, B)) = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  simp only [Category.assoc]
  rw [reassoc_of% hh]
  erw [← (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.naturality
    (ModuleCat.CellReplacement.augmentation A ⊗ₘ ModuleCat.CellReplacement.augmentation B)]
  erw [← cochainCohomologyProduct_naturality_assoc (ModuleCat.CellReplacement.augmentation A)
    (ModuleCat.CellReplacement.augmentation B) i j]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc,
    ← augmentationIso_hom_app, Iso.inv_hom_id_app, id_tensorHom_id,
    Category.id_comp, Category.comp_id]

end NativeCohomologyProduct

/-- Computation with the ordinary cochain product through the native augmentation counit.
The displayed comparison is the native fixed-right comparison followed by the cell tensor
augmentation, and is an isomorphism whenever the left complex is K-flat. -/
@[reassoc]
theorem kFlatDerivedCohomologyProductWith_cochain (i j : ℤ)
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    kFlatDerivedCohomologyProductWith i j (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        ((DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
          (ModuleCat.DerivedTensorConstruction.model R) (DerivedCategory.Q.obj B)
          (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R (DerivedCategory.Q.obj B))
          (DerivedCategory.Q.obj A)).hom ≫
          (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (A, B)) =
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app A ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app B) ≫
      cochainCohomologyProduct A B i j ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app (A ⊗ B) := by
  rw [kFlatDerivedCohomologyProductWith_eq_pairing]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  simp only [Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  rw [NativeCohomologyProduct.pairing_app_Q]
  exact NativeCohomologyProduct.onCochains_counit i j A B

/-- The native cohomology product computes through the canonical bifunctor counit.
This is the form used by scalar-extension comparisons and their restriction mates. -/
@[reassoc]
theorem kFlatDerivedCohomologyProductWith_bifunctor_counit (i j : ℤ)
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    kFlatDerivedCohomologyProductWith i j (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
        ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
            (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj A)).hom ≫
          DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B) =
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).hom.app A ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) j).hom.app B) ≫
      cochainCohomologyProduct A B i j ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + j)).inv.app (A ⊗ B) := by
  rw [← nativeCohomologyProduct_fixedRight_counit A B]
  exact kFlatDerivedCohomologyProductWith_cochain i j A B

end

variable [MonoidalCategory (DerivedCategory (ModuleCat R))]

/-- The historical comparison model for a supplied strong localization, with ring-level
coherence inferred before specializing the ring. This is a conditional API, not an instance. -/
noncomputable abbrev _root_.ModuleCat.strongLocalizationTensorModel
    [(DerivedCategory.Qh : HomotopyCategory (ModuleCat R) (up ℤ) ⥤
      DerivedCategory (ModuleCat R)).Monoidal] :
    DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R) :=
  DerivedCategory.DerivedTensor.Right.Monoidal.Strong.modelFamily

/-- Compatibility name for the comparison on the specified K-flat representatives.
The historical ambient model argument is retained for callers, but is not used to construct the
comparison. In particular, the source is no longer the tensor of arbitrary `Q.objPreimage`s. -/
noncomputable def preimageTensorIsoWith
    (_T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (K L : DerivedCategory (ModuleCat R)) :
    DerivedCategory.Q.obj
      (cohomologyProductRepresentative K ⊗ cohomologyProductRepresentative L) ≅ K ⊗[R]^L L :=
  cohomologyProductRepresentativeTensorIso K L

/-- Compatibility interface for the K-flat cohomology product. The explicit ambient model is
retained for callers that subsequently map the result to an ambient tensor product. -/
@[stacks 068H "derived cohomology product"]
noncomputable def derivedCohomologyProductWith
    (_T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (i j : ℤ) (K L : DerivedCategory (ModuleCat R)) :
    ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat R) j).obj L) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).obj (K ⊗[R]^L L) :=
  kFlatDerivedCohomologyProductWith i j K L

end

section

variable {R : Type u} [CommRing R]

/-- Compatibility comparison on the specified K-flat representatives in the standard
presentation. The ambient model argument is retained only for existing callers. -/
noncomputable def preimageTensorIso
    [MonoidalCategory (DerivedCategory (ModuleCat R))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (K L : DerivedCategory (ModuleCat R)) :
    DerivedCategory.Q.obj
      (cohomologyProductRepresentative K ⊗ cohomologyProductRepresentative L) ≅ K ⊗[R]^L L :=
  @preimageTensorIsoWith R _ (ModuleCat.hasDerivedCategory R) _ T K L

/-- The standard-presentation derived cohomology product on specified K-flat representatives.
The historical ambient model parameter is retained for downstream compatibility. -/
noncomputable def derivedCohomologyProduct
    [MonoidalCategory (DerivedCategory (ModuleCat R))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (i j : ℤ)
    (K L : DerivedCategory (ModuleCat R)) :
    ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K ⊗
      (DerivedCategory.homologyFunctor (ModuleCat R) j).obj L) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat R) (i + j)).obj (K ⊗[R]^L L) :=
  @derivedCohomologyProductWith R _ (ModuleCat.hasDerivedCategory R) _ T i j K L

end

end CategoryTheory
