module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.Algebra.Category.ModuleCat.Tor.Pairing
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Category.ModuleCat.Tor.TensorAction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Tensor
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products on Tor

The product on `Tor⁽*⁾[R](B, A)` is obtained from the cohomology product on the derived tensor
object `B[0] ⊗[R]^L A[0]`.  The construction layer accepts an explicit monoidal derived-tensor
model; the source-facing product uses the native K-flat producer over any commutative ring.

@stack 068K
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ModuleCat
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct TensorProduct ModuleTor

universe u

-- Local instance justification (instance diamond): select the standard derived-category model
-- only for the Tor product construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat.Tor.Product

variable {R : Type u} [CommRing R]
variable {A : Type u} [CommRing A] [Algebra R A]

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)
local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

-- Pin the canonical totalized tensor before specializing its K-flat representatives.
local instance : MonoidalCategory Cpx := ModuleCat.cochainMonoidalCategory

local notation "single₀" => DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)
set_option quotPrecheck false in
local notation "TorA(" n ")" => ((CategoryTheory.Tor (ModuleCat R) n).flip.obj (of R A))

variable (A)

/-- The native cell-replacement derived tensor producer over an arbitrary commutative ring. -/
@[stacks 068K "canonical model for the Tor product"]
noncomputable def model :
    DerivedCategory.DerivedTensor.Bifunctor.Model (C := ModuleCat R) :=
  ModuleCat.DerivedTensorConstruction.model R

/-- Addition of negative cohomological degrees corresponds to addition of Tor degrees. -/
@[stacks 068K "Tor product degree reindexing"]
theorem degree_eq (n m : ℕ) :
    (-(n : ℤ) + -(m : ℤ)) = -((n + m : ℕ) : ℤ) := by
  simp only [Nat.cast_add, neg_add]

/-- Right tensoring a degree-zero single complex remains a degree-zero single complex. -/
@[stacks 068K "right tensor comparison for degree-zero complexes"]
noncomputable def singleRightComplexIso (M N : ModuleCat R) :
    ((MonoidalCategory.tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj M) ≅
      (CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj
        (of R ((↑M) ⊗[R] ↑N)) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (MonoidalCategory.tensorRight N) (ComplexShape.up ℤ) (0 : ℤ)).app M

/-- The canonical augmentation from the fixed-right derived tensor of degree-zero modules
 to their ordinary tensor product. No monoidal localization hypothesis is needed. -/
@[stacks 068K "derived tensor comparison for degree-zero modules"]
noncomputable def singleDerivedTensorComparison (M N : ModuleCat R) :
    (Functor.obj single₀ M ⊗[R]^L Functor.obj single₀ N) ⟶
      Functor.obj single₀ (of R ((↑M) ⊗[R] ↑N)) :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
    (Functor.obj single₀ N) (Functor.obj single₀ M)).hom ≫
    Pairing.singleTensorComparison M N

/-- Naturality in both modules, expressed in the canonical two-variable derived model. -/
theorem singleDerivedTensorComparison_naturality
    {M M' N N' : ModuleCat R} (f : M ⟶ M') (g : N ⟶ N') :
    DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (Functor.map single₀ f) (Functor.map single₀ g)) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (Functor.obj single₀ N') (Functor.obj single₀ M')).inv ≫
      singleDerivedTensorComparison M' N' =
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        (Functor.obj single₀ N) (Functor.obj single₀ M)).inv ≫
      singleDerivedTensorComparison M N ≫ Functor.map single₀ (f ⊗ₘ g) := by
  have cancel (X Y : ModuleCat R) :
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
          (Functor.obj single₀ Y) (Functor.obj single₀ X)).inv ≫
        singleDerivedTensorComparison X Y = Pairing.singleTensorComparison X Y := by
    unfold singleDerivedTensorComparison
    exact Iso.inv_hom_id_assoc _ _
  exact (congrArg
    (fun k => DerivedCategory.DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom (Functor.map single₀ f) (Functor.map single₀ g)) ≫ k)
    (cancel M' N')).trans
      ((Pairing.singleTensorComparison_naturality f g).trans
        ((congrArg (fun k => k ≫ Functor.map single₀ (f ⊗ₘ g))
          (cancel M N)).symm.trans (Category.assoc _ _ _)))

/-- Compare an explicit ambient tensor model with the ordinary tensor product.
Only the supplied model is used; neither `Q.Monoidal` nor `Qh.Monoidal` is required. -/
@[stacks 068K "monoidal tensor comparison for degree-zero modules"]
noncomputable def singleTensorComparisonOf
    [MonoidalCategory DMod]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (M N : ModuleCat R) :
    (Functor.obj single₀ M ⊗ Functor.obj single₀ N) ⟶
      Functor.obj single₀ (of R ((↑M) ⊗[R] ↑N)) :=
  (T.objIsoTensor (Functor.obj single₀ M) (Functor.obj single₀ N)).inv ≫
    singleDerivedTensorComparison M N

/-- Reindex the target of the cohomology product from degree `-n + -m` to degree `-(n + m)`. -/
@[stacks 068K "Tor product target reindexing"]
theorem reindex (B : Type u) [CommRing B] [Algebra R B] (n m : ℕ) :
    (H (-(n : ℤ) + -(m : ℤ))).obj
        ((Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A)) ⊗[R]^L
          (Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A))) =
      (H (-((n + m : ℕ) : ℤ))).obj
        ((Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A)) ⊗[R]^L
          (Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A))) := by
  exact congrArg (fun i => (H i).obj _) (degree_eq n m)

section HomologyComparison

local notation "Q" => (DerivedCategory.Q : Cpx ⥤ DMod)
local notation "E" => ComplexShape.embeddingDownNat
open ComplexShape CategoryTheory.Limits

/-- Extension by zero commutes with termwise tensor on each component. -/
noncomputable def extendTensorLeftXIso (M : ModuleCat R) (K : ChainComplex (ModuleCat R) ℕ) (j : ℤ) :
    ((((tensorLeft M).mapHomologicalComplex (down ℕ)).obj K).extend E).X j ≅
      (((tensorLeft M).mapHomologicalComplex (up ℤ)).obj (K.extend E)).X j :=
  match hj : (E).r j with
  | some _ =>
      ((((tensorLeft M).mapHomologicalComplex (down ℕ)).obj K).extendXIso E
        ((E).f_eq_of_r_eq_some hj)) ≪≫
      ((tensorLeft M).mapIso (K.extendXIso E ((E).f_eq_of_r_eq_some hj))).symm
  | none =>
      (HomologicalComplex.isZero_extend_X' _ E j hj).iso
        ((tensorLeft M).map_isZero (K.isZero_extend_X' E j hj))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem extendTensorLeftXIso_comm (M : ModuleCat R)
    (K : ChainComplex (ModuleCat R) ℕ) (i j : ℤ) (_h : (up ℤ).Rel i j) :
    (extendTensorLeftXIso M K i).hom ≫
        (((tensorLeft M).mapHomologicalComplex (up ℤ)).obj (K.extend E)).d i j =
      ((((tensorLeft M).mapHomologicalComplex (down ℕ)).obj K).extend E).d i j ≫
        (extendTensorLeftXIso M K j).hom := by
  dsimp only [extendTensorLeftXIso]
  split
  · rename_i p hi
    split
    · rename_i q hj
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
      simp only [Category.assoc]
      change _ ≫ _ ≫ (tensorLeft M).map ((K.extend E).d i j) = _
      rw [K.extend_d_eq E ((E).f_eq_of_r_eq_some hi) ((E).f_eq_of_r_eq_some hj),
        HomologicalComplex.extend_d_eq _ E
          ((E).f_eq_of_r_eq_some hi) ((E).f_eq_of_r_eq_some hj)]
      simp [Category.assoc]
    · rename_i hj
      exact ((tensorLeft M).map_isZero (K.isZero_extend_X' E j hj)).eq_of_tgt _ _
  · rename_i hi
    exact (HomologicalComplex.isZero_extend_X' _ E i hi).eq_of_src _ _

/-- Extension to nonpositive cochain degrees commutes with termwise left tensoring. -/
noncomputable def extendTensorLeftIso (M : ModuleCat R) (K : ChainComplex (ModuleCat R) ℕ) :
    ((((tensorLeft M).mapHomologicalComplex (down ℕ)).obj K).extend E) ≅
      (((tensorLeft M).mapHomologicalComplex (up ℤ)).obj (K.extend E)) :=
  HomologicalComplex.Hom.isoOfComponents (extendTensorLeftXIso M K)
    (extendTensorLeftXIso_comm M K)

/-- A projective module resolution, in nonpositive cochain degrees, is K-flat. -/
theorem resolutionCochain_isKFlat {N : ModuleCat R} (P : ProjectiveResolution N) :
    (P.complex.extend E).IsKFlat := by
  apply HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove
  · intro j
    have hp : Projective ((P.complex.extend E).X j) := by
      cases hj : (E).r j with
      | none => exact (P.complex.isZero_extend_X' E j hj).projective
      | some i =>
          exact Projective.of_iso
            (P.complex.extendXIso E ((E).f_eq_of_r_eq_some hj)).symm inferInstance
    letI := hp
    letI : Module.Flat R ((P.complex.extend E).X j) := inferInstance
    letI : PreservesColimits (tensorLeft ((P.complex.extend E).X j)) :=
      (ihom.adjunction _).leftAdjoint_preservesColimits
    letI : PreservesColimits (tensorRight ((P.complex.extend E).X j)) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
    exact ⟨⟨(Module.Flat.iff_preservesFiniteLimits_tensorRight _).mp inferInstance,
      (show PreservesFiniteColimits (tensorRight ((P.complex.extend E).X j)) from
        inferInstance)⟩⟩
  · exact ⟨0, inferInstance⟩

/-- The localized augmentation identifies a projective resolution with its module in degree zero. -/
noncomputable def resolutionDerivedIso {N : ModuleCat R} (P : ProjectiveResolution N) :
    (Q).obj (P.complex.extend E) ≅ (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N :=
  Localization.isoOfHom Q (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ))
    (HomologicalComplex.extendMap P.π E)
      (show QuasiIso (HomologicalComplex.extendMap P.π E) from inferInstance) ≪≫
  (Q).mapIso (HomologicalComplex.extendSingleIso E N 0 0 (by rfl)) ≪≫
  ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat R) (0 : ℤ)).app N).symm

/-- Tensoring a degree-zero left factor with a complex is termwise left tensoring. -/
noncomputable def singleLeftComplexIso (M : ModuleCat R) (K : Cpx) :
    HomologicalComplex.tensorObj
      ((CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj M) K ≅
      ((tensorLeft M).mapHomologicalComplex (up ℤ)).obj K :=
  (β_ _ K) ≪≫ CochainComplex.IsKFlat.tensorSingleZeroIso K M ≪≫
    (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M).symm (up ℤ)).app K

/-- A K-flat right input computes the derived tensor. Both maps come from the cell-model
comparison and the localized tensor augmentation. -/
noncomputable def rightCounitIso (K L : Cpx) (hL : L.IsKFlat) :
    DerivedCategory.DerivedTensor.Bifunctor.obj ((Q).obj K) ((Q).obj L) ≅
      (Q).obj (HomologicalComplex.tensorObj K L) :=
  (ModuleCat.DerivedTensorCellModel.canonicalIso R).app ((Q).obj K, (Q).obj L) ≪≫
    (ModuleCat.DerivedTensorCellModel.fac R).app (K, L) ≪≫
    Localization.isoOfHom Q (HomologicalComplex.quasiIso (ModuleCat R) (up ℤ))
      (HomologicalComplex.tensorHom
        (ModuleCat.CellReplacement.augmentation K) (ModuleCat.CellReplacement.augmentation L))
      (ModuleCat.DerivedTensorCellModel.tensorAugmentation_quasiIso_right K L hL)

/-- Compute module Tor by the homology of the derived tensor of degree-zero modules.
The comparison uses a projective resolution of the second module, extended to nonpositive
cochain degrees. Its inverse is built from the same resolution and the K-flat tensor counit. -/
@[stacks 068J "Tor computed by a projective resolution in cochain degrees"]
noncomputable def moduleObjIsoHomologySingleTensor (M N : ModuleCat R) (n : ℕ) :
    ((CategoryTheory.Tor (ModuleCat R) n).obj M).obj N ≅
      (DerivedCategory.homologyFunctor (ModuleCat R) (-(n : ℤ))).obj
        (DerivedCategory.DerivedTensor.Right.obj
          ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M)
          ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)) :=
  let P := projectiveResolution N
  let K := P.complex.extend E
  let SM := (CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)).obj M
  let TK := ((tensorLeft M).mapHomologicalComplex (up ℤ)).obj K
  let HP := DerivedCategory.homologyFunctor (ModuleCat R) (-(n : ℤ))
  P.isoLeftDerivedObj (tensorLeft M) n ≪≫
    (HomologicalComplex.extendHomologyIso
      (((tensorLeft M).mapHomologicalComplex (down ℕ)).obj P.complex) E (by rfl)).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (up ℤ) (-(n : ℤ))).mapIso
      (extendTensorLeftIso M P.complex) ≪≫
    ((DerivedCategory.homologyFunctorFactors (ModuleCat R) (-(n : ℤ))).app TK).symm ≪≫
    HP.mapIso ((Q).mapIso (singleLeftComplexIso M K).symm ≪≫
      (rightCounitIso SM K (resolutionCochain_isKFlat P)).symm ≪≫
      DerivedCategory.DerivedTensor.Bifunctor.functor.mapIso
        ((((DerivedCategory.singleFunctorIsoCompQ (ModuleCat R) (0 : ℤ)).app M).symm).prod
          (resolutionDerivedIso P)) ≪≫
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)
        ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M)).symm)

/-- The comparison intertwines the first-variable Tor map with derived tensor functoriality.
This is the comparison square used when transporting products along module maps. -/
theorem moduleObjIsoHomologySingleTensor_naturality {M M' : ModuleCat R} (f : M ⟶ M')
    (N : ModuleCat R) (n : ℕ) :
    ((CategoryTheory.Tor (ModuleCat R) n).map f).app N ≫ (moduleObjIsoHomologySingleTensor M' N n).hom =
      (moduleObjIsoHomologySingleTensor M N n).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat R) (-(n : ℤ))).map
          ((DerivedCategory.DerivedTensor.Right.functor
            ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)).map
            ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).map f)) := by
  sorry

end HomologyComparison

/-- The comparison isomorphism from Tor to the homology of the corresponding derived tensor. -/
@[stacks 068K "Tor-single-derived-tensor comparison"]
noncomputable abbrev objIsoHomologySingleTensor
    (B : Type u) [CommRing B] [Algebra R B] (n : ℕ) :
    Tor⁽n⁾[R](B, A) ≅
      (H (-(n : ℤ))).obj
        (Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A)) :=
  moduleObjIsoHomologySingleTensor (of R B) (of R A) n

/-- Multiplication on `B[0] ⊗[R]^L A[0]`, assembled using an explicit monoidal model and the
ordinary multiplication maps of `B` and `A`. -/
@[stacks 068K "derived multiplication underlying the Tor product"]
noncomputable def derivedMultiplicationOf
    [MonoidalCategory DMod] [BraidedCategory DMod]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (B : Type u) [CommRing B] [Algebra R B] :
    let B0 : DMod := Functor.obj single₀ (of R B)
    let A0 : DMod := Functor.obj single₀ (of R A)
    let torObj : DMod := B0 ⊗[R]^L A0
    torObj ⊗[R]^L torObj ⟶ torObj :=
  let B0 : DMod := Functor.obj single₀ (of R B)
  let A0 : DMod := Functor.obj single₀ (of R A)
  let torObj : DMod := B0 ⊗[R]^L A0
  let μB : Functor.obj single₀ (of R (B ⊗[R] B)) ⟶ B0 :=
    Functor.map single₀
      (ofHom ((Algebra.TensorProduct.productMap
        (AlgHom.id R B) (AlgHom.id R B)).toLinearMap))
  let μA : Functor.obj single₀ (of R (A ⊗[R] A)) ⟶ A0 :=
    Functor.map single₀
      (ofHom ((Algebra.TensorProduct.productMap
        (AlgHom.id R A) (AlgHom.id R A)).toLinearMap))
  (T.objIsoTensor torObj torObj).hom ≫
    ((T.objIsoTensor B0 A0).hom ⊗ₘ (T.objIsoTensor B0 A0).hom) ≫
    (α_ B0 A0 (B0 ⊗ A0)).hom ≫
    (𝟙 B0 ⊗ₘ (α_ A0 B0 A0).inv) ≫
    (𝟙 B0 ⊗ₘ ((β_ A0 B0).hom ⊗ₘ 𝟙 A0)) ≫
    (𝟙 B0 ⊗ₘ (α_ B0 A0 A0).hom) ≫
    (α_ B0 B0 (A0 ⊗ A0)).inv ≫
    (singleTensorComparisonOf T (of R B) (of R B) ⊗ₘ
      singleTensorComparisonOf T (of R A) (of R A)) ≫
    (μB ⊗ₘ μA) ≫
    (T.objIsoTensor B0 A0).inv

/-- The Tor product constructed from an explicit ambient monoidal derived-tensor model. -/
@[stacks 068K "Tor product from an explicit derived-tensor model"]
noncomputable def mulOf
    [MonoidalCategory DMod] [BraidedCategory DMod]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat R))
    (B : Type u) [CommRing B] [Algebra R B] (n m : ℕ) :
    (Tor⁽n⁾[R](B, A) ⊗ Tor⁽m⁾[R](B, A) : ModuleCat R) ⟶
      Tor⁽n + m⁾[R](B, A) :=
  let torObj : DMod :=
    Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A)
  ((objIsoHomologySingleTensor A B n).hom ⊗ₘ
      (objIsoHomologySingleTensor A B m).hom) ≫
    derivedCohomologyProduct T (-(n : ℤ)) (-(m : ℤ)) torObj torObj ≫
    eqToHom (reindex A B n m) ≫
      (H (-((n + m : ℕ) : ℤ))).map (derivedMultiplicationOf A T B) ≫
        (objIsoHomologySingleTensor A B (n + m)).inv

/-- The multiplication of an algebra on its specified K-flat representative, with target
in the derived category. The only inverse is the canonical counit on K-flat complexes. -/
noncomputable def representativeMultiplication (B : Type u) [CommRing B] [Algebra R B] :
    let B0 : DMod := Functor.obj single₀ (of R B)
    let P : Cpx := cohomologyProductRepresentative B0
    (DerivedCategory.Q : Cpx ⥤ DMod).obj (HomologicalComplex.tensorObj P P) ⟶ B0 :=
  let B0 : DMod := Functor.obj single₀ (of R B)
  let P : Cpx := cohomologyProductRepresentative B0
  (ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft P P
      (cohomologyProductRepresentative_isKFlat B0)).inv ≫
    DerivedCategory.DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom (cohomologyProductRepresentativeIso B0).hom
        (cohomologyProductRepresentativeIso B0).hom) ≫
    Pairing.singleTensorComparison (of R B) (of R B) ≫
    Functor.map single₀ (ofHom ((Algebra.TensorProduct.productMap
      (AlgHom.id R B) (AlgHom.id R B)).toLinearMap))

/-- Multiplication on the derived tensor of two algebras, computed on the specified
K-flat representatives. The middle interchange is the Koszul interchange of complexes.
Only the canonical tensor counit with a K-flat left input is inverted. -/
noncomputable def derivedMultiplication (B : Type u) [CommRing B] [Algebra R B] :
    let B0 : DMod := Functor.obj single₀ (of R B)
    let A0 : DMod := Functor.obj single₀ (of R A)
    let torObj : DMod := B0 ⊗[R]^L A0
    torObj ⊗[R]^L torObj ⟶ torObj :=
  let B0 : DMod := Functor.obj single₀ (of R B)
  let A0 : DMod := Functor.obj single₀ (of R A)
  let torObj : DMod := B0 ⊗[R]^L A0
  let P : Cpx := cohomologyProductRepresentative B0
  let Q : Cpx := cohomologyProductRepresentative A0
  let e := cohomologyProductRepresentativeTensorIso B0 A0
  (DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
      (model (R := R)) torObj
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived R torObj) torObj).hom ≫
    (ModuleCat.DerivedTensorConstruction.derived R).map (Prod.mkHom e.inv e.inv) ≫
    (ModuleCat.DerivedTensorConstruction.cochainCounit R).app
      (HomologicalComplex.tensorObj P Q, HomologicalComplex.tensorObj P Q) ≫
    (DerivedCategory.Q : Cpx ⥤ DMod).map (tensorμ (C := Cpx) P Q P Q) ≫
    (ModuleCat.DerivedTensorCellModel.counitIsoOfKFlatLeft
      (HomologicalComplex.tensorObj P P) (HomologicalComplex.tensorObj Q Q)
      (CochainComplex.IsKFlat.tensor
        (cohomologyProductRepresentative_isKFlat B0)
        (cohomologyProductRepresentative_isKFlat B0))).inv ≫
    DerivedCategory.DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom (representativeMultiplication B) (representativeMultiplication A)) ≫
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp A0 B0).inv

/-- The canonical product on `Tor⁽*⁾[R](B, A)`. -/
@[stacks 068K "canonical Tor product"]
noncomputable def mul (B : Type u) [CommRing B] [Algebra R B] (n m : ℕ) :
    (Tor⁽n⁾[R](B, A) ⊗ Tor⁽m⁾[R](B, A) : ModuleCat R) ⟶
      Tor⁽n + m⁾[R](B, A) :=
  let torObj : DMod :=
    Functor.obj single₀ (of R B) ⊗[R]^L Functor.obj single₀ (of R A)
  ((objIsoHomologySingleTensor A B n).hom ⊗ₘ
      (objIsoHomologySingleTensor A B m).hom) ≫
    kFlatDerivedCohomologyProductWith (-(n : ℤ)) (-(m : ℤ)) torObj torObj ≫
    eqToHom (reindex A B n m) ≫
      (H (-((n + m : ℕ) : ℤ))).map (derivedMultiplication A B) ≫
        (objIsoHomologySingleTensor A B (n + m)).inv

/-- The canonical degree-zero unit map induced by the structure map `R →ₐ[R] B`. -/
@[stacks 068K "canonical Tor unit"]
abbrev unit (B : Type u) [CommRing B] [Algebra R B] :
    Tor⁽0⁾[R](R, A) ⟶ Tor⁽0⁾[R](B, A) :=
  (TorA(0)).map (ofHom (Algebra.ofId R B).toLinearMap)

section FirstVariableMaps

variable {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
variable (g : B →ₐ[R] C)

/-- Lemma 15.63.1 (1): the first-variable map on Tor preserves products. -/
@[stacks 068K "first-variable Tor map preserves products"]
theorem map_mul (n m : ℕ) :
    CommSq
      (((TorA(n)).map (ofHom g.toLinearMap)) ⊗ₘ
        ((TorA(m)).map (ofHom g.toLinearMap)))
      (mul A B n m) (mul A C n m)
      ((TorA(n + m)).map (ofHom g.toLinearMap)) := sorry

/-- Lemma 15.63.1 (2): the first-variable map on Tor preserves the degree-zero unit. -/
@[stacks 068K "first-variable Tor map preserves the unit"]
theorem map_unit :
    unit A C = unit A B ≫ (TorA(0)).map (ofHom g.toLinearMap) := sorry

/-- Lemma 15.63.1 (3): the first-variable map on Tor is linear for the action of the second
algebra `A`. -/
@[stacks 068K "first-variable Tor map is linear over the second algebra"]
theorem map_scalar (n : ℕ) (a : A) (x : Tor⁽n⁾[R](B, A)) :
    ((TorA(n)).map (ofHom g.toLinearMap)).hom
        (TensorAction.rightScalar (R := R) (A := B) (B := A) n a x) =
      TensorAction.rightScalar (R := R) (A := C) (B := A) n a
        (((TorA(n)).map (ofHom g.toLinearMap)).hom x) := sorry

/-- Lemma 15.63.1: the first-variable map on `Tor⁽*⁾[R](-, A)` preserves the canonical product
and unit, the product-and-unit form of the induced graded `A`-algebra homomorphism. -/
@[stacks 068K "first-variable Tor map preserves product and unit"]
theorem map_preserves_mul_and_unit :
    (∀ n m : ℕ,
      CommSq
        (((TorA(n)).map (ofHom g.toLinearMap)) ⊗ₘ
          ((TorA(m)).map (ofHom g.toLinearMap)))
        (mul A B n m) (mul A C n m)
        ((TorA(n + m)).map (ofHom g.toLinearMap))) ∧
      unit A C = unit A B ≫ (TorA(0)).map (ofHom g.toLinearMap) :=
  ⟨fun n m ↦ map_mul A g n m, map_unit A g⟩

end FirstVariableMaps

end CategoryTheory.ModuleCat.Tor.Product
