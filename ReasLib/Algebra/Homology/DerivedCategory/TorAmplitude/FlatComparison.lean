module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.UnitComparison
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.BoundedAbove

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing derived and termwise tensor products

The ordinary comparison is defined on a given complex, independently of boundedness and
flatness. Its inverse includes the unique nonzero summand of the degree-zero tensor factor.
The derived comparison uses the original `Q` and the current fixed-right derived tensor owner.
-/

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

/-- Re-export the specified counit comparison with only its public type, so the historical algebraic
`CochainComplex.IsTermwiseFlat` alias does not shadow the categorical predicate for callers. -/
public noncomputable def CategoryTheory.DerivedCategory.TorAmplitude.FlatComparison.counitIso {R : Type u} [CommRing R]
    (E S : CochainComplex (ModuleCat R) ℤ) (hK : E.IsKFlat) :
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.obj
        (DerivedCategory.Q.obj E) (DerivedCategory.Q.obj S) ≅
      DerivedCategory.Q.obj (E ⊗ S) :=
  ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft E S hK

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ComplexShape HomologicalComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.ModuleCat.DerivedTensorFlatComparison

variable {R : Type u} [CommRing R]

/-- A module as a cochain complex concentrated in degree zero. -/
abbrev singleComplex (M : ModuleCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{u} R) (0 : ℤ)).obj M

/-- Termwise tensoring by a module on the right. -/
abbrev termwiseTensor (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((tensorRight M).mapHomologicalComplex (up ℤ)).obj K

/-- Collapse totalization onto the summand in which the module factor has degree zero. -/
def tensorSingleCollapse (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R)
    (n : ℤ) : (HomologicalComplex.tensorObj K (singleComplex M)).X n ⟶ (termwiseTensor K M).X n :=
  mapBifunctorDesc (fun p q h ↦ if hq : q = 0 then by
    subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    exact K.X n ◁ (singleObjXSelf (up ℤ) 0 M).hom
  else 0)

/-- Include the surviving degree-zero summand. -/
def tensorSingleInclusion (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R)
    (n : ℤ) : (termwiseTensor K M).X n ⟶ (HomologicalComplex.tensorObj K (singleComplex M)).X n :=
  K.X n ◁ (singleObjXSelf (up ℤ) 0 M).inv ≫
    ιTensorObj K (singleComplex M) n 0 n (add_zero n)

lemma tensorSingleInclusion_collapse (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (n : ℤ) :
    tensorSingleInclusion K M n ≫ tensorSingleCollapse K M n = 𝟙 _ := by
  simp [tensorSingleInclusion, tensorSingleCollapse, singleComplex, ιTensorObj, Category.assoc]

lemma tensorSingleCollapse_inclusion (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (n : ℤ) :
    tensorSingleCollapse K M n ≫ tensorSingleInclusion K M n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    simp [tensorSingleCollapse, tensorSingleInclusion, singleComplex, ιTensorObj]
  · exact ((tensorLeft (K.X p)).map_isZero
      (isZero_single_obj_X (up ℤ) 0 M q hq)).eq_of_src _ _

lemma tensorSingleInclusion_comm (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (i j : ℤ) (hij : (up ℤ).Rel i j) :
    tensorSingleInclusion K M i ≫ (HomologicalComplex.tensorObj K (singleComplex M)).d i j =
      (K.d i j ▷ M) ≫ tensorSingleInclusion K M j := by
  simp only [tensorSingleInclusion, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    ιTensorObj]
  erw [mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₂_eq' _ _ _ _ i (show (up ℤ).Rel 0 1 by simp) j]
  erw [mapBifunctor.d₁_eq _ _ _ _ hij 0 j (by simpa [ComplexShape.π] using (add_zero j))]
  dsimp
  simpa [ιTensorObj, singleComplex, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    using (whisker_exchange_assoc (K.d i j) (singleObjXSelf (up ℤ) 0 M).inv
      (ιTensorObj K (singleComplex M) j 0 j (add_zero j)))

/-- Total tensor with a degree-zero module is canonically the termwise tensor complex.
Both maps are explicit, with no inverse selected from an `IsIso` assertion. -/
def tensorSingleIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    HomologicalComplex.tensorObj K (singleComplex M) ≅ termwiseTensor K M :=
  (Hom.isoOfComponents (fun n ↦
    { hom := tensorSingleInclusion K M n
      inv := tensorSingleCollapse K M n
      hom_inv_id := tensorSingleInclusion_collapse K M n
      inv_hom_id := tensorSingleCollapse_inclusion K M n })
    (fun i j h ↦ tensorSingleInclusion_comm K M i j h)).symm

@[simp]
lemma tensorSingleIso_hom_f (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (n : ℤ) :
    (tensorSingleIso K M).hom.f n = tensorSingleCollapse K M n := rfl

@[simp]
lemma tensorSingleIso_inv_f (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (n : ℤ) :
    (tensorSingleIso K M).inv.f n = tensorSingleInclusion K M n := rfl

end CategoryTheory.ModuleCat.DerivedTensorFlatComparison

namespace CategoryTheory.ModuleCat.DerivedTensorFlatComparison

variable {R : Type u} [CommRing R]

/-- The comparison on a given cochain complex, with the module as the fixed right factor.
It is the displayed extension lift to the native cell functor followed by its augmentation
counit. Neither its target nor its hypotheses refer to a selected representative of `Q K`. -/
def comparisonHom (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    DerivedCategory.DerivedTensor.Right.obj (DerivedCategory.Q.obj K)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj K (singleComplex M)) :=
  (ModuleCat.DerivedTensorConstruction.rightExtensionLift R
    (DerivedCategory.Q.obj (singleComplex M))
    (DerivedCategory.DerivedTensor.Right.functor (DerivedCategory.Q.obj (singleComplex M)))
    (DerivedCategory.DerivedTensor.Right.counit (DerivedCategory.Q.obj (singleComplex M)))).app
      (DerivedCategory.Q.obj K) ≫
    (ModuleCat.DerivedTensorConstruction.cochainCounit R).app (K, singleComplex M)

/-- A K-flat given complex computes the native comparison. -/
theorem comparisonHom_isIso_of_isKFlat (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (hK : K.IsKFlat) : IsIso (comparisonHom K M) := by
  haveI := ModuleCat.DerivedTensorConstruction.rightExtensionLift_canonical_isIso R
    (DerivedCategory.Q.obj (singleComplex M))
  haveI := ModuleCat.DerivedTensorConstruction.cochainCounitApp_isIso_of_isKFlat R
    K (singleComplex M) hK
  dsimp only [comparisonHom]
  infer_instance

/-- The bounded-above facade applies the K-flatness theorem to the given complex, without
requiring its selected derived-category representative to have any degreewise properties. -/
theorem comparisonHom_isIso_of_boundedAbove
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R)
    (hFlat : HomologicalComplex.IsTermwiseFlat K)
    (hbounded : CochainComplex.minus (ModuleCat.{u} R) K) :
    IsIso (comparisonHom K M) :=
  comparisonHom_isIso_of_isKFlat K M
    (HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove hFlat hbounded)

/-- Compose the derived comparison with the explicit ordinary tensor collapse. -/
def termwiseComparisonHom (K : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) :
    DerivedCategory.DerivedTensor.Right.obj (DerivedCategory.Q.obj K)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ⟶
      DerivedCategory.Q.obj (termwiseTensor K M) :=
  comparisonHom K M ≫ DerivedCategory.Q.map (tensorSingleIso K M).hom

theorem termwiseComparisonHom_isIso_of_isKFlat (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) (hK : K.IsKFlat) : IsIso (termwiseComparisonHom K M) := by
  haveI := comparisonHom_isIso_of_isKFlat K M hK
  dsimp only [termwiseComparisonHom]
  infer_instance

end CategoryTheory.ModuleCat.DerivedTensorFlatComparison

namespace CategoryTheory.ModuleCat.DerivedTensorFlatComparison

variable {R : Type u} [CommRing R]

/-- The degree-zero flat case of K-flatness, obtained directly from the explicit tensor
collapse and exactness of tensoring by a flat module. -/
theorem singleComplex_isKFlat (M : ModuleCat.{u} R) (hM : IsFlat M) :
    (singleComplex M).IsKFlat := by
  letI := hM
  letI : PreservesFiniteLimits (tensorRight M) := hM.exact_tensor.1
  letI : PreservesFiniteColimits (tensorRight M) := hM.exact_tensor.2
  intro L _ hL i
  have ht : (termwiseTensor L M).ExactAt i := (hL i).map (tensorRight M)
  exact ht.of_iso (tensorSingleIso L M).symm

/-- A lower Tor bound gives exactness of the ordinary termwise tensor in every degree below
that bound, provided the given complex is K-flat. This proof uses `IsGE` itself, rather than
an admitted homology-support bridge. -/
theorem exactAt_termwiseTensor_of_lowerTor
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ) (hK : K.IsKFlat)
    (hTor : DerivedCategory.HasTorAmplitudeGE R (DerivedCategory.Q.obj K) a)
    (M : ModuleCat.{u} R) (i : ℤ) (hi : i < a) :
    (termwiseTensor K M).ExactAt i := by
  haveI := termwiseComparisonHom_isIso_of_isKFlat K M hK
  have hz := (DerivedCategory.isGE_iff _ a).mp (hTor M) i hi
  have ht := IsZero.of_epi
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map (termwiseComparisonHom K M)) hz
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact ht.of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app (termwiseTensor K M)).symm

end CategoryTheory.ModuleCat.DerivedTensorFlatComparison

namespace CategoryTheory.ModuleCat

variable {R : Type u} [CommRing R]

/-- The lower Tor bound forces the tensorized segment centered at `a - 1` to be exact.
The K-flatness input is the bounded-above termwise-flat theorem on the given complex itself. -/
@[stacks 08G0 "lower Tor bound gives tensor exactness below the bound"]
theorem exact_tensorSegment_of_lowerTor
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (hbounded : CochainComplex.minus (ModuleCat.{u} R) K)
    (hFlat : HomologicalComplex.IsTermwiseFlat K)
    (hTor : DerivedCategory.HasTorAmplitudeGE R (DerivedCategory.Q.obj K) a) :
    ∀ M : ModuleCat.{u} R, ((K.sc (a - 1)).map (tensorRight M)).Exact := by
  intro M
  exact DerivedTensorFlatComparison.exactAt_termwiseTensor_of_lowerTor K a
    (HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove hFlat hbounded)
    hTor M (a - 1) (by omega)

end CategoryTheory.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.TorAmplitude.FlatComparison

variable {R : Type u} [CommRing R]

/-- Compare the Tor test object with termwise tensor, via the canonical counit and the
explicit collapse of tensor totalization onto right degree zero. -/
def tensorSingleIso (E : CochainComplex (ModuleCat R) ℤ)
    (M : ModuleCat R) (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E) :
    DerivedTensor.Right.obj (DerivedCategory.Q.obj E)
        ((DerivedCategory.singleFunctor (ModuleCat R) 0).obj M) ≅
      DerivedCategory.Q.obj (((tensorRight M).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := by
  have hK : E.IsKFlat :=
    HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove hFlat hbounded
  haveI := CategoryTheory.ModuleCat.DerivedTensorFlatComparison.termwiseComparisonHom_isIso_of_isKFlat
    E M hK
  exact asIso (CategoryTheory.ModuleCat.DerivedTensorFlatComparison.termwiseComparisonHom E M)

/-- A lower Tor bound gives exactness of each ordinary tensor segment below that bound. -/
theorem exactAtTensorSingle (E : CochainComplex (ModuleCat R) ℤ)
    (a : ℤ) (hbounded : CochainComplex.minus (ModuleCat R) E)
    (hFlat : HomologicalComplex.IsTermwiseFlat E)
    (hTor : HasTorAmplitudeGE R (DerivedCategory.Q.obj E) a)
    (M : ModuleCat R) (i : ℤ) (hi : i < a) :
    ((E.sc i).map (tensorRight M)).Exact := by
  exact CategoryTheory.ModuleCat.DerivedTensorFlatComparison.exactAt_termwiseTensor_of_lowerTor
    E a (HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove hFlat hbounded) hTor M i hi

/-- Testing against the regular module recovers the ordinary lower support bound. -/
theorem isGE {K : DerivedCategory (ModuleCat R)} {a : ℤ}
    (h : HasTorAmplitudeGE R K a) : K.IsGE a := by
  letI := h (ModuleCat.of R R)
  exact DerivedCategory.TStructure.t.isGE_of_iso (UnitComparison.rightUnitIso K) a

/-- Testing against the regular module recovers the ordinary upper support bound. -/
theorem isLE {K : DerivedCategory (ModuleCat R)} {b : ℤ}
    (h : HasTorAmplitudeLE R K b) : K.IsLE b := by
  letI := h (ModuleCat.of R R)
  exact DerivedCategory.TStructure.t.isLE_of_iso (UnitComparison.rightUnitIso K) b

end CategoryTheory.DerivedCategory.TorAmplitude.FlatComparison
