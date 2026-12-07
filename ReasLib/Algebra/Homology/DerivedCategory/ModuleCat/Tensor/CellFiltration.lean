module

public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# The total attaching-stage filtration of the actual tensor of cell replacements

The filtration is the sum of the images of the tensors of stages `(a,b)` with
`a + b ≤ p`. These are attaching stages, independent of cochain degrees. All
maps below are restrictions of the actual maps into the direct-sum total complex.
This module does not depend on the derived tensor or its existence witnesses.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped DirectSum

universe v r

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace ModuleCat.CellReplacement.TensorFiltration

variable (R : Type r) [CommRing R]

/-- The ordinary tensor bifunctor, without requiring a tensor unit in `Type v`. -/
def tensor : ModuleCat.{v} R × ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R (TensorProduct R X.1 X.2)
  map f := ModuleCat.ofHom (TensorProduct.map f.1.hom f.2.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    exact TensorProduct.map_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact TensorProduct.map_comp g.1.hom g.2.hom f.1.hom f.2.hom

/-- Componentwise composition for the ordinary tensor bifunctor. -/
theorem tensor_map_comp {A B C D E F : ModuleCat.{v} R}
    (f : A ⟶ B) (g : C ⟶ D) (f' : B ⟶ E) (g' : D ⟶ F) :
    (tensor R).map ((f, g) : (A, C) ⟶ (B, D)) ≫
        (tensor R).map ((f', g') : (B, D) ⟶ (E, F)) =
      (tensor R).map ((f ≫ f', g ≫ g') : (A, C) ⟶ (E, F)) :=
  ((tensor R).map_comp ((f, g) : (A, C) ⟶ (B, D))
    ((f', g') : (B, D) ⟶ (E, F))).symm

theorem tensor_map_id (A B : ModuleCat.{v} R) :
    (tensor R).map ((𝟙 A, 𝟙 B) : (A, B) ⟶ (A, B)) = 𝟙 _ :=
  (tensor R).map_id (A, B)

/-- Curried ordinary tensor. -/
def curried : ModuleCat.{v} R ⥤ ModuleCat.{v} R ⥤ ModuleCat.{v} R :=
  Functor.curry.obj (tensor.{v} R)

instance (M : ModuleCat.{v} R) : ((curried.{v} R).obj M).Additive where
  map_add {X Y} {f g} := by
    apply ModuleCat.hom_ext
    exact TensorProduct.map_add_right _ _ _

instance : (curried.{v} R).Additive where
  map_add {X Y} {f g} := by
    ext M : 2
    apply ModuleCat.hom_ext
    exact TensorProduct.map_add_left _ _ _

/-- Mathlib's direct-sum total tensor. This is definitionally the tensor used in
`UniverseTensor.cochain`, but needs no import of that downstream module. -/
abbrev totalTensor : Complex.{v} R × Complex.{v} R ⥤ Complex.{v} R :=
  Functor.uncurry.obj (curried.{v} R).map₂CochainComplex

/-- Tensor arbitrary graded maps on the actual direct-sum totalizations. No
commutation with differentials is required. -/
def gradedTensorMap {A B C D : Complex.{v} R}
    (f : ∀ i, A.X i ⟶ C.X i) (g : ∀ j, B.X j ⟶ D.X j) (n : ℤ) :
    ((totalTensor R).obj (A, B)).X n ⟶ ((totalTensor R).obj (C, D)).X n :=
  HomologicalComplex.mapBifunctorDesc (fun i j h =>
    (tensor R).map ((f i, g j) : (A.X i, B.X j) ⟶ (C.X i, D.X j)) ≫
      HomologicalComplex.ιMapBifunctor C D (curried R) (up ℤ) i j n h)

@[reassoc (attr := simp)]
theorem ι_gradedTensorMap {A B C D : Complex.{v} R}
    (f : ∀ i, A.X i ⟶ C.X i) (g : ∀ j, B.X j ⟶ D.X j)
    (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιMapBifunctor A B (curried R) (up ℤ) i j n h ≫
        gradedTensorMap R f g n =
      (tensor R).map ((f i, g j) : (A.X i, B.X j) ⟶ (C.X i, D.X j)) ≫
        HomologicalComplex.ιMapBifunctor C D (curried R) (up ℤ) i j n h :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

variable {R} [Small.{v} R] (K L : Complex.{v} R)

/-- The actual target of the filtration. -/
abbrev total : Complex.{v} R :=
  (totalTensor R).obj (replacement K, replacement L)

/-- The tensor of two finite attaching stages. -/
abbrev stageTensor (a b : ℕ) : Complex.{v} R :=
  (totalTensor R).obj ((stage K a).complex, (stage L b).complex)

/-- The specified stage map to the actual total tensor. -/
def stageToTotal (a b : ℕ) : stageTensor K L a b ⟶ total K L :=
  (totalTensor R).map
    ((colimit.ι (diagram K) a, colimit.ι (diagram L) b) :
      ((stage K a).complex, (stage L b).complex) ⟶ (replacement K, replacement L))

/-- Sum of the images of stage tensors whose attaching stages sum to at most `p`.
The seed is stage zero, so the first possibly nonzero piece is `p = 2`. -/
def term (p : ℕ) (i : ℤ) : Submodule R ((total K L).X i) :=
  ⨆ (s : {s : ℕ × ℕ // s.1 + s.2 ≤ p}),
    LinearMap.range ((stageToTotal K L s.1.1 s.1.2).f i).hom

theorem range_le_term (a b p : ℕ) (h : a + b ≤ p) (i : ℤ) :
    LinearMap.range ((stageToTotal K L a b).f i).hom ≤ term K L p i :=
  le_iSup_of_le ⟨(a, b), h⟩ le_rfl

theorem term_mono {p q : ℕ} (h : p ≤ q) (i : ℤ) :
    term K L p i ≤ term K L q i := by
  apply iSup_le
  intro s
  exact range_le_term K L s.1.1 s.1.2 q (s.2.trans h) i

/-- The differential preserves the attaching-stage filtration, because every
summand defining it is the image of a chain map. -/
theorem differential_mem (p : ℕ) (i : ℤ) (x : (total K L).X i)
    (hx : x ∈ term K L p i) :
    (total K L).d i (i + 1) x ∈ term K L p (i + 1) := by
  have hle : term K L p i ≤
      (term K L p (i + 1)).comap ((total K L).d i (i + 1)).hom := by
    apply iSup_le
    intro s x hx
    obtain ⟨y, rfl⟩ := hx
    change (total K L).d i (i + 1) ((stageToTotal K L s.1.1 s.1.2).f i y) ∈
      term K L p (i + 1)
    rw [← ModuleCat.comp_apply, (stageToTotal K L s.1.1 s.1.2).comm,
      ModuleCat.comp_apply]
    exact range_le_term K L _ _ p s.2 (i + 1) ⟨_, rfl⟩
  exact hle hx

/-- Restricted differential on the actual submodule of the total tensor. -/
def differential (p : ℕ) (i : ℤ) :
    ModuleCat.of R (term K L p i) ⟶ ModuleCat.of R (term K L p (i + 1)) :=
  ModuleCat.ofHom
    ((((total K L).d i (i + 1)).hom.comp (term K L p i).subtype).codRestrict
      (term K L p (i + 1)) (fun x => differential_mem K L p i x x.2))

theorem differential_sq (p : ℕ) (i : ℤ) :
    differential K L p i ≫ differential K L p (i + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change ((total K L).d (i + 1) (i + 1 + 1)) ((total K L).d i (i + 1) x.1) = 0
  exact ConcreteCategory.congr_hom ((total K L).d_comp_d i (i + 1) (i + 1 + 1)) x.1

/-- The `p`th stage of the attaching-stage filtration as an actual complex. -/
def filtration (p : ℕ) : Complex.{v} R :=
  CochainComplex.of (fun i => ModuleCat.of R (term K L p i))
    (differential K L p) (differential_sq K L p)

/-- Inclusion into the specified total tensor. -/
def toTotal (p : ℕ) : filtration K L p ⟶ total K L where
  f i := ModuleCat.ofHom (term K L p i).subtype
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [filtration, CochainComplex.of]
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The filtration inclusion for any pair of ordered stages. -/
def inclusion {p q : ℕ} (h : p ≤ q) : filtration K L p ⟶ filtration K L q where
  f i := ModuleCat.ofHom (Submodule.inclusion (term_mono K L h i))
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [filtration, CochainComplex.of]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x
    rfl

@[reassoc]
theorem inclusion_toTotal {p q : ℕ} (h : p ≤ q) :
    inclusion K L h ≫ toTotal K L q = toTotal K L p := by
  ext i x
  rfl

theorem inclusion_id (p : ℕ) : inclusion K L (le_refl p) = 𝟙 _ := by
  ext i x
  rfl

theorem inclusion_comp {p q t : ℕ} (h : p ≤ q) (h' : q ≤ t) :
    inclusion K L h ≫ inclusion K L h' = inclusion K L (h.trans h') := by
  ext i x
  rfl

theorem toTotal_mono (p : ℕ) : Mono (toTotal K L p) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

theorem inclusion_mono {p q : ℕ} (h : p ≤ q) : Mono (inclusion K L h) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : term K L q i => z.1) hxy)

/-- The actual sequential filtration diagram. -/
def filtrationDiagram : ℕ ⥤ Complex.{v} R :=
  Functor.ofSequence (fun p => inclusion K L (Nat.le_succ p))

/-- The actual successive quotient complex, as the cokernel of the specified inclusion. -/
def quotient (p : ℕ) : Complex.{v} R :=
  cokernel (inclusion K L (Nat.le_succ p))

/-- The actual quotient sequence. Identification of its last term with free cell
layers is a further statement, not an assumption in this construction. -/
def quotientSequence (p : ℕ) : ShortComplex (Complex.{v} R) :=
  ShortComplex.cokernelSequence (inclusion K L (Nat.le_succ p))

theorem quotientSequence_shortExact (p : ℕ) :
    (quotientSequence K L p).ShortExact := by
  letI := inclusion_mono K L (Nat.le_succ p)
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_, epi_g := ?_ }
  · change Mono (inclusion K L (Nat.le_succ p))
    infer_instance
  · change Epi (cokernel.π (inclusion K L (Nat.le_succ p)))
    infer_instance

/-- The stage maps factor through the filtration at their total attaching stage. -/
def fromStage (a b p : ℕ) (h : a + b ≤ p) :
    stageTensor K L a b ⟶ filtration K L p where
  f i := ModuleCat.ofHom (((stageToTotal K L a b).f i).hom.codRestrict
    (term K L p i) (fun x => range_le_term K L a b p h i ⟨x, rfl⟩))
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [filtration, CochainComplex.of]
    rw [CochainComplex.of_d]
    apply ModuleCat.hom_ext
    ext x
    exact ConcreteCategory.congr_hom (stageToTotal K L a b |>.comm i (i + 1)) x

@[reassoc]
theorem fromStage_toTotal (a b p : ℕ) (h : a + b ≤ p) :
    fromStage K L a b p h ≫ toTotal K L p = stageToTotal K L a b := by
  ext i x
  rfl

/-- Every element of a replacement term comes from an actual finite stage.
The smallness assumption transports the concrete filtered-colimit theorem. -/
theorem replacement_term_rep (i : ℤ) (x : (replacement K).X i) :
    ∃ (a : ℕ) (y : (stage K a).complex.X i),
      (colimit.ι (diagram K) a).f i y = x := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{v} R)) :=
    forget_preservesFilteredColimits_small (R := R)
  exact Concrete.isColimit_exists_rep _
    (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i)
      (colimit.isColimit (diagram K))) x

/-- Inclusion of a cochain bidegree into the direct-sum total tensor. -/
abbrev totalι (i j n : ℤ) (h : i + j = n) :
    ModuleCat.of R (TensorProduct R ((replacement K).X i) ((replacement L).X j)) ⟶
      (total K L).X n :=
  HomologicalComplex.ιMapBifunctor (replacement K) (replacement L) (curried R)
    (up ℤ) i j n h

theorem stageToTotal_ι (a b : ℕ) (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιMapBifunctor (stage K a).complex (stage L b).complex
        (curried R) (up ℤ) i j n h ≫ (stageToTotal K L a b).f n =
      (tensor R).map
        (((colimit.ι (diagram K) a).f i, (colimit.ι (diagram L) b).f j) :
          ((stage K a).complex.X i, (stage L b).complex.X j) ⟶
            ((replacement K).X i, (replacement L).X j)) ≫ totalι K L i j n h := by
  change _ ≫ ((HomologicalComplex.mapBifunctorMap (colimit.ι (diagram K) a)
    (𝟙 (stage L b).complex) (curried R) (up ℤ) ≫
    HomologicalComplex.mapBifunctorMap (𝟙 (replacement K))
      (colimit.ι (diagram L) b) (curried R) (up ℤ)).f n) = _
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

/-- Explicit graded projection to a rectangle of attaching stages. -/
def tensorTruncation (a b : ℕ) (n : ℤ) :
    (total K L).X n ⟶ (stageTensor K L a b).X n :=
  gradedTensorMap R (truncation K a) (truncation L b) n

/-- Every rectangle of stages is a summand of the actual total tensor in each
cochain degree. This is not yet the splitting of the triangular filtration. -/
@[reassoc]
theorem stageToTotal_tensorTruncation (a b : ℕ) (n : ℤ) :
    (stageToTotal K L a b).f n ≫ tensorTruncation K L a b n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  rw [← Category.assoc, stageToTotal_ι, Category.assoc]
  dsimp only [tensorTruncation]
  rw [ι_gradedTensorMap]
  rw [← Category.assoc, tensor_map_comp, stage_ι_truncation_self,
    stage_ι_truncation_self, tensor_map_id]
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The actual total tensor of the two free attaching layers. Its terms are the
cochain-degree direct sums of the tensors of the displayed free cell modules. -/
abbrev cellTensor (a b : ℕ) : Complex.{v} R :=
  (totalTensor R).obj (layer (stage K a).augmentation, layer (stage L b).augmentation)

/-- Embed a pair of free cell layers in the actual total, as a graded map. -/
def cellTensorInclusion (a b : ℕ) (n : ℤ) :
    (cellTensor K L a b).X n ⟶ (total K L).X n :=
  gradedTensorMap R (cellInclusion K a) (cellInclusion L b) n

/-- Extract the coordinates of a pair of free cell layers from the actual total. -/
def cellTensorCoordinate (a b : ℕ) (n : ℤ) :
    (total K L).X n ⟶ (cellTensor K L a b).X n :=
  gradedTensorMap R (cellCoordinate K a) (cellCoordinate L b) n

@[reassoc]
theorem cellTensorInclusion_coordinate (a b : ℕ) (n : ℤ) :
    cellTensorInclusion K L a b n ≫ cellTensorCoordinate K L a b n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  dsimp only [cellTensorInclusion, cellTensorCoordinate]
  rw [← Category.assoc, ι_gradedTensorMap, Category.assoc, ι_gradedTensorMap,
    ← Category.assoc, tensor_map_comp, cellInclusion_coordinate,
    cellInclusion_coordinate, tensor_map_id]
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Different attaching-step pairs give orthogonal tensor summands. -/
@[reassoc]
theorem cellTensorInclusion_coordinate_of_ne (a b c d : ℕ) (n : ℤ)
    (hne : (a, b) ≠ (c, d)) :
    cellTensorInclusion K L a b n ≫ cellTensorCoordinate K L c d n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  dsimp only [cellTensorInclusion, cellTensorCoordinate]
  rw [← Category.assoc, ι_gradedTensorMap, Category.assoc, ι_gradedTensorMap,
    ← Category.assoc, tensor_map_comp]
  have hz : (tensor R).map
      ((cellInclusion K a i ≫ cellCoordinate K c i,
        cellInclusion L b j ≫ cellCoordinate L d j) :
          (freeCells (stage K a).augmentation i, freeCells (stage L b).augmentation j) ⟶
          (freeCells (stage K c).augmentation i, freeCells (stage L d).augmentation j)) = 0 := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    by_cases ha : a = c
    · have hb : b ≠ d := by intro hb; exact hne (Prod.ext ha hb)
      rw [cellInclusion_coordinate_of_ne L d b j hb]
      simp [tensor, TensorProduct.map_tmul]
    · rw [cellInclusion_coordinate_of_ne K c a i ha]
      simp [tensor, TensorProduct.map_tmul]
  rw [hz]
  simp

/-- Inclusion on a pure tensor is the tensor of the specified cell inclusions. -/
theorem cellTensorInclusion_tmul (a b : ℕ) (i j n : ℤ) (h : i + j = n)
    (x : freeCells (stage K a).augmentation i)
    (y : freeCells (stage L b).augmentation j) :
    cellTensorInclusion K L a b n
      (HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) i j n h
        (TensorProduct.tmul R x y)) =
      totalι K L i j n h (TensorProduct.tmul R (cellInclusion K a i x)
        (cellInclusion L b j y)) := by
  exact ConcreteCategory.congr_hom
    (ι_gradedTensorMap R
      (A := layer (stage K a).augmentation) (B := layer (stage L b).augmentation)
      (C := replacement K) (D := replacement L) (cellInclusion K a) (cellInclusion L b) i j n h)
    (TensorProduct.tmul R x y)

/-- Coordinates on a pure tensor are the tensors of the cell coordinates. -/
theorem cellTensorCoordinate_tmul (a b : ℕ) (i j n : ℤ) (h : i + j = n)
    (x : (replacement K).X i) (y : (replacement L).X j) :
    cellTensorCoordinate K L a b n (totalι K L i j n h (TensorProduct.tmul R x y)) =
      HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) i j n h
        (TensorProduct.tmul R (cellCoordinate K a i x) (cellCoordinate L b j y)) := by
  exact ConcreteCategory.congr_hom
    (ι_gradedTensorMap R
      (A := replacement K) (B := replacement L)
      (C := layer (stage K a).augmentation) (D := layer (stage L b).augmentation)
      (cellCoordinate K a) (cellCoordinate L b) i j n h)
    (TensorProduct.tmul R x y)

/-- The basis of a cell pair in fixed cochain bidegree is the tensor product
of the two specified cell bases; its indices are actual pairs of attaching cells. -/
def cellPairBasis (a b : ℕ) (i j : ℤ) :
    Module.Basis
      (Cell (stage K a).augmentation i × Cell (stage L b).augmentation j) R
      (TensorProduct R (freeCells (stage K a).augmentation i)
        (freeCells (stage L b).augmentation j)) :=
  (cellBasis (stage K a).augmentation i).tensorProduct
    (cellBasis (stage L b).augmentation j)

/-- Cell pairs born at total attaching stage `q`. In particular stages zero
and one have no generators. -/
abbrev cellIndex (q : ℕ) := {s : ℕ × ℕ // s.1 + s.2 + 2 = q}

instance : IsEmpty (cellIndex 0) := ⟨fun s => by have := s.2; omega⟩
instance : IsEmpty (cellIndex 1) := ⟨fun s => by have := s.2; omega⟩

/-- The actual direct sum of the cell-pair totalizations on the birth diagonal. -/
abbrev cellLayerTerm (q : ℕ) (n : ℤ) :=
  ⨁ s : cellIndex q, (cellTensor K L s.1.1 s.1.2).X n

/-- The free birth layer with zero differential. No identification with a
filtration quotient is asserted here. -/
def cellLayer (q : ℕ) : Complex.{v} R :=
  CochainComplex.of (fun n => ModuleCat.of R (cellLayerTerm K L q n))
    (fun _ => 0) (fun _ => by simp)

@[simp]
theorem cellLayer_d (q : ℕ) (i j : ℤ) : (cellLayer K L q).d i j = 0 := by
  with_unfolding_all
    simp [cellLayer, CochainComplex.of, CochainComplex.of.d]

/-- The two first birth diagonals are genuinely empty direct sums. -/
theorem cellLayerTerm_zero (n : ℤ) (x : cellLayerTerm K L 0 n) : x = 0 := by
  with_unfolding_all
    ext s
    exact isEmptyElim s

theorem cellLayerTerm_one (n : ℤ) (x : cellLayerTerm K L 1 n) : x = 0 := by
  with_unfolding_all
    ext s
    exact isEmptyElim s

/-- Inclusion of a birth-diagonal summand. -/
def cellLayerι (q : ℕ) (n : ℤ) (s : cellIndex q) :
    (cellTensor K L s.1.1 s.1.2).X n →ₗ[R] cellLayerTerm K L q n :=
  DirectSum.lof R (cellIndex q)
    (fun t => (cellTensor K L t.1.1 t.1.2).X n) s

/-- The graded inclusion into the actual total tensor. -/
def cellLayerInclusion (q : ℕ) (n : ℤ) :
    ModuleCat.of R (cellLayerTerm K L q n) ⟶ (total K L).X n :=
  ModuleCat.ofHom (DirectSum.toModule R _ _
    (fun s => (cellTensorInclusion K L s.1.1 s.1.2 n).hom))

@[simp]
theorem cellLayerInclusion_ι (q : ℕ) (n : ℤ) (s : cellIndex q)
    (x : (cellTensor K L s.1.1 s.1.2).X n) :
    cellLayerInclusion K L q n (cellLayerι K L q n s x) =
      cellTensorInclusion K L s.1.1 s.1.2 n x :=
  by
    convert (DirectSum.toModule_lof R
      (φ := fun s : cellIndex q => (cellTensorInclusion K L s.1.1 s.1.2 n).hom)
      s x) using 1 <;> rfl

/-- A coordinate in the birth diagonal is exactly the original cell coordinate. -/
theorem cellLayerInclusion_coordinate (q : ℕ) (n : ℤ) (s : cellIndex q) :
    (cellTensorCoordinate K L s.1.1 s.1.2 n).hom.comp
        (cellLayerInclusion K L q n).hom =
      DirectSum.component R _ _ s := by
  with_unfolding_all
    classical
    apply DirectSum.linearMap_ext
    intro t
    apply LinearMap.ext
    intro x
    change (cellTensorCoordinate K L s.1.1 s.1.2 n).hom
      (cellLayerInclusion K L q n (cellLayerι K L q n t x)) = _
    rw [cellLayerInclusion_ι]
    by_cases h : t = s
    · subst t
      convert (ConcreteCategory.congr_hom
        (cellTensorInclusion_coordinate K L s.1.1 s.1.2 n) x) using 1 <;> first
      | rfl
      | simpa only [LinearMap.comp_apply, ModuleCat.id_apply] using
          (DirectSum.component.lof_self
            (M := fun t : cellIndex q => (cellTensor K L t.1.1 t.1.2).X n) R s x)
    · have hne : (t.1.1, t.1.2) ≠ (s.1.1, s.1.2) := by
        intro he
        exact h (Subtype.ext he)
      convert (ConcreteCategory.congr_hom
        (cellTensorInclusion_coordinate_of_ne K L t.1.1 t.1.2 s.1.1 s.1.2 n hne) x) using 1 <;> first | rfl | simp [LinearMap.comp_apply, cellLayerι, DirectSum.component.of, h]

/-- The cochain bidegrees contributing to degree `n`. -/
abbrev cellBidegree (n : ℤ) := {t : ℤ × ℤ // t.1 + t.2 = n}

/-- The tensor module in one cochain bidegree. -/
abbrev cellBidegreeModule (a b : ℕ) (t : ℤ × ℤ) :=
  TensorProduct R (freeCells (stage K a).augmentation t.1)
    (freeCells (stage L b).augmentation t.2)

/-- Assemble the actual totalization from its cochain bidegrees. -/
def cellTensorAssembly (a b : ℕ) (n : ℤ) :
    (⨁ t : cellBidegree n, cellBidegreeModule K L a b t.1) →ₗ[R]
      (cellTensor K L a b).X n :=
  DirectSum.toModule R _ _ (fun t =>
    (HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
      (layer (stage L b).augmentation) (curried R) (up ℤ) t.1.1 t.1.2 n t.2).hom)

/-- Computation of the assembly on a specified bidegree. -/
theorem cellTensorAssembly_lof (a b : ℕ) (n : ℤ) (t : cellBidegree n)
    (x : cellBidegreeModule K L a b t.1) :
    cellTensorAssembly K L a b n (DirectSum.lof R _ _ t x) =
      HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) t.1.1 t.1.2 n t.2 x := by
  convert (DirectSum.toModule_lof R
    (φ := fun t : cellBidegree n =>
      (HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) t.1.1 t.1.2 n t.2).hom)
    t x) using 1 <;> rfl

/-- The reverse map is the coproduct descent, with its specified generators. -/
def cellTensorDecomposition (a b : ℕ) (n : ℤ) :
    (cellTensor K L a b).X n →ₗ[R]
      (⨁ t : cellBidegree n, cellBidegreeModule K L a b t.1) :=
  (HomologicalComplex.mapBifunctorDesc
    (K₁ := layer (stage K a).augmentation) (K₂ := layer (stage L b).augmentation)
    (F := curried R) (c := up ℤ)
    (A := ModuleCat.of R (⨁ t : cellBidegree n, cellBidegreeModule K L a b t.1))
    (fun i j h => ModuleCat.ofHom
      (DirectSum.lof R (cellBidegree n)
        (fun t => cellBidegreeModule K L a b t.1) ⟨(i,j), h⟩))).hom

theorem cellTensorAssembly_decomposition (a b : ℕ) (n : ℤ) :
    (cellTensorDecomposition K L a b n).comp (cellTensorAssembly K L a b n) =
      LinearMap.id := by
  with_unfolding_all
    apply DirectSum.linearMap_ext
    intro t
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, cellTensorAssembly_lof]
    change (cellTensorDecomposition K L a b n)
      ((HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) t.1.1 t.1.2 n t.2) x) = _
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.ι_mapBifunctorDesc
        (K₁ := layer (stage K a).augmentation) (K₂ := layer (stage L b).augmentation)
        (F := curried R) (c := up ℤ)
        (fun i j h => ModuleCat.ofHom (DirectSum.lof R (cellBidegree n)
          (fun t => cellBidegreeModule K L a b t.1) ⟨(i,j), h⟩))
        t.1.1 t.1.2 t.2) x

theorem cellTensorDecomposition_assembly (a b : ℕ) (n : ℤ) :
    (cellTensorAssembly K L a b n).comp (cellTensorDecomposition K L a b n) =
      LinearMap.id := by
  with_unfolding_all
    suffices h :
        (ModuleCat.ofHom (cellTensorDecomposition K L a b n) ≫
          ModuleCat.ofHom (cellTensorAssembly K L a b n) :
            (cellTensor K L a b).X n ⟶ (cellTensor K L a b).X n) = 𝟙 _ by
      exact congrArg (fun f => f.hom) h
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    dsimp only [cellTensorDecomposition]
    simp only [ModuleCat.ofHom_hom]
    rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change cellTensorAssembly K L a b n
      (DirectSum.lof R _ _ (⟨(i,j), h⟩ : cellBidegree n) x) = _
    rw [cellTensorAssembly_lof]
    rfl

/-- A concrete equivalence, proved by the two coproduct computations above. -/
def cellTensorEquiv (a b : ℕ) (n : ℤ) :
    (⨁ t : cellBidegree n, cellBidegreeModule K L a b t.1) ≃ₗ[R]
      (cellTensor K L a b).X n :=
  LinearEquiv.ofLinear (cellTensorAssembly K L a b n)
    (cellTensorDecomposition K L a b n)
    (cellTensorDecomposition_assembly K L a b n)
    (cellTensorAssembly_decomposition K L a b n)

/-- The actual totalized cell-pair basis, retaining cochain bidegrees. -/
def cellTensorBasis (a b : ℕ) (n : ℤ) :
    Module.Basis (Σ t : cellBidegree n,
      Cell (stage K a).augmentation t.1.1 × Cell (stage L b).augmentation t.1.2)
      R ((cellTensor K L a b).X n) :=
  (DFinsupp.basis (fun t : cellBidegree n =>
    cellPairBasis K L a b t.1.1 t.1.2)).map (cellTensorEquiv K L a b n)

/-- The totalized basis vectors are the inclusions of pure cell tensors. -/
theorem cellTensorBasis_apply (a b : ℕ) (n : ℤ) (t : cellBidegree n)
    (c : Cell (stage K a).augmentation t.1.1 ×
      Cell (stage L b).augmentation t.1.2) :
    cellTensorBasis K L a b n ⟨t, c⟩ =
      HomologicalComplex.ιMapBifunctor (layer (stage K a).augmentation)
        (layer (stage L b).augmentation) (curried R) (up ℤ) t.1.1 t.1.2 n t.2
        (TensorProduct.tmul R (cellBasis (stage K a).augmentation t.1.1 c.1)
          (cellBasis (stage L b).augmentation t.1.2 c.2)) := by
  with_unfolding_all
    classical
    rcases c with ⟨c, d⟩
    have hb : (DFinsupp.basis (fun t : cellBidegree n =>
        cellPairBasis K L a b t.1.1 t.1.2)) ⟨t, (c, d)⟩ =
        DirectSum.lof R _ _ t (cellPairBasis K L a b t.1.1 t.1.2 (c, d)) := by
      change ((DFinsupp.mapRange.linearEquiv
        (fun t : cellBidegree n => (cellPairBasis K L a b t.1.1 t.1.2).repr)).trans
          (sigmaFinsuppLequivDFinsupp R).symm).symm
            (Finsupp.single ⟨t, (c, d)⟩ 1) = _
      simp [DirectSum.lof, sigmaFinsuppLequivDFinsupp, DFinsupp.mapRange.linearEquiv, DFinsupp.lsingle]
      rfl
    change cellTensorAssembly K L a b n
      ((DFinsupp.basis (fun t : cellBidegree n =>
        cellPairBasis K L a b t.1.1 t.1.2)) ⟨t, (c, d)⟩) = _
    rw [hb]
    rw [cellTensorAssembly_lof]
    simp [cellPairBasis]

/-- Basis indices display the birth diagonal, cochain diagonal, and both cells. -/
abbrev cellLayerBasisIndex (q : ℕ) (n : ℤ) :=
  Σ s : cellIndex q, Σ t : cellBidegree n,
    Cell (stage K s.1.1).augmentation t.1.1 ×
      Cell (stage L s.1.2).augmentation t.1.2

/-- The free basis of the actual birth-diagonal direct sum. -/
def cellLayerBasis (q : ℕ) (n : ℤ) :
    Module.Basis (cellLayerBasisIndex K L q n) R (cellLayerTerm K L q n) :=
  DFinsupp.basis (fun s : cellIndex q => cellTensorBasis K L s.1.1 s.1.2 n)

/-- A birth-layer basis vector is the indicated summand's pure cell tensor. -/
theorem cellLayerBasis_apply (q : ℕ) (n : ℤ) (s : cellIndex q)
    (t : cellBidegree n)
    (c : Cell (stage K s.1.1).augmentation t.1.1 ×
      Cell (stage L s.1.2).augmentation t.1.2) :
    cellLayerBasis K L q n ⟨s, t, c⟩ =
      cellLayerι K L q n s (cellTensorBasis K L s.1.1 s.1.2 n ⟨t, c⟩) := by
  with_unfolding_all
    classical
    change ((DFinsupp.mapRange.linearEquiv
      (fun s : cellIndex q => (cellTensorBasis K L s.1.1 s.1.2 n).repr)).trans
        (sigmaFinsuppLequivDFinsupp R).symm).symm
          (Finsupp.single ⟨s, ⟨t, c⟩⟩ 1) = _
    simp [cellLayerι, DirectSum.lof, sigmaFinsuppLequivDFinsupp,
      DFinsupp.mapRange.linearEquiv, DFinsupp.lsingle]
    rfl

/-- Generator computation for the graded inclusion into the actual tensor. -/
theorem cellLayerInclusion_basis (q : ℕ) (n : ℤ) (s : cellIndex q)
    (t : cellBidegree n)
    (c : Cell (stage K s.1.1).augmentation t.1.1 ×
      Cell (stage L s.1.2).augmentation t.1.2) :
    cellLayerInclusion K L q n (cellLayerBasis K L q n ⟨s, t, c⟩) =
      totalι K L t.1.1 t.1.2 n t.2
        (TensorProduct.tmul R
          (cellInclusion K s.1.1 t.1.1 (cellBasis (stage K s.1.1).augmentation t.1.1 c.1))
          (cellInclusion L s.1.2 t.1.2 (cellBasis (stage L s.1.2).augmentation t.1.2 c.2))) := by
  with_unfolding_all
    rw [cellLayerBasis_apply, cellLayerInclusion_ι, cellTensorBasis_apply,
      cellTensorInclusion_tmul]

/-- The graded inclusion of a cell pair already lands in the tensor of the
stages at which these cells are attached. -/
def cellTensorToStage (a b : ℕ) (n : ℤ) :
    (cellTensor K L a b).X n ⟶ (stageTensor K L (a + 1) (b + 1)).X n :=
  gradedTensorMap R
    (fun i => (biprod.inr : freeCells (stage K a).augmentation i ⟶
      nextTerm (stage K a).augmentation i))
    (fun j => (biprod.inr : freeCells (stage L b).augmentation j ⟶
      nextTerm (stage L b).augmentation j)) n

@[reassoc]
theorem cellTensorToStage_toTotal (a b : ℕ) (n : ℤ) :
    cellTensorToStage K L a b n ≫ (stageToTotal K L (a + 1) (b + 1)).f n =
      cellTensorInclusion K L a b n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp only [cellTensorToStage, cellTensorInclusion, ι_gradedTensorMap_assoc,
    ι_gradedTensorMap]
  rw [stageToTotal_ι, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- A pair of cells attached at steps `a` and `b` lies in total attaching
stage `(a+1)+(b+1)`, independently of its cochain degrees. -/
theorem cellTensorInclusion_mem (a b : ℕ) (n : ℤ) (x : (cellTensor K L a b).X n) :
    cellTensorInclusion K L a b n x ∈ term K L ((a + 1) + (b + 1)) n := by
  apply range_le_term K L (a + 1) (b + 1) _ le_rfl n
  refine ⟨cellTensorToStage K L a b n x, ?_⟩
  exact ConcreteCategory.congr_hom (cellTensorToStage_toTotal K L a b n) x

/-- The actual stage tensor is a finite sum of its cell-pair components. -/
theorem stageToTotal_eq_sum_cells (A B : ℕ) (n : ℤ) :
    (stageToTotal K L A B).f n =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
        (stageToTotal K L A B).f n ≫ cellTensorCoordinate K L a b n ≫
          cellTensorInclusion K L a b n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  have hx := ConcreteCategory.congr_hom (stage_ι_eq_sum_cells K A i) x
  have hy := ConcreteCategory.congr_hom (stage_ι_eq_sum_cells L B j) y
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.comp_apply] at hx hy
  simp only [Preadditive.comp_sum, ← Category.assoc, stageToTotal_ι]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.comp_apply]
  change totalι K L i j n h
      (TensorProduct.tmul R ((colimit.ι (diagram K) A).f i x)
        ((colimit.ι (diagram L) B).f j y)) = _
  conv_lhs => rw [hx, hy]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change _ = ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
    (cellTensorInclusion K L a b n).hom
      ((cellTensorCoordinate K L a b n).hom
        (totalι K L i j n h
          (TensorProduct.tmul R ((colimit.ι (diagram K) A).f i x)
            ((colimit.ι (diagram L) B).f j y))))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [cellTensorCoordinate_tmul, cellTensorInclusion_tmul]
  rfl

/-- Finite triangle of cell pairs, indexed by their actual birth stages. -/
def cellTriangle (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range p).product (Finset.range p)).filter
    (fun s => (s.1 + 1) + (s.2 + 1) ≤ p)

@[simp]
theorem mem_cellTriangle (p a b : ℕ) :
    (a, b) ∈ cellTriangle p ↔ (a + 1) + (b + 1) ≤ p := by
  simp only [cellTriangle, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_range]
  omega

/-- Keep precisely the cell components of total birth stage at most `p`.
This is a graded linear map, with no asserted differential compatibility. -/
def triangleProjection (p : ℕ) (n : ℤ) : (total K L).X n ⟶ (total K L).X n :=
  ∑ s ∈ cellTriangle p,
    cellTensorCoordinate K L s.1 s.2 n ≫ cellTensorInclusion K L s.1 s.2 n

@[reassoc]
theorem cellTensorInclusion_triangleProjection (p a b : ℕ) (n : ℤ)
    (hab : (a + 1) + (b + 1) ≤ p) :
    cellTensorInclusion K L a b n ≫ triangleProjection K L p n =
      cellTensorInclusion K L a b n := by
  classical
  simp only [triangleProjection, Preadditive.comp_sum, ← Category.assoc]
  rw [Finset.sum_eq_single (a, b)]
  · simp only [cellTensorInclusion_coordinate, Category.id_comp]
  · intro s hs hne
    rw [cellTensorInclusion_coordinate_of_ne K L a b s.1 s.2 n (Ne.symm hne)]
    simp
  · simp [hab]

/-- Every value of the triangular projection is in the original filtration. -/
theorem triangleProjection_mem (p : ℕ) (n : ℤ) (x : (total K L).X n) :
    triangleProjection K L p n x ∈ term K L p n := by
  classical
  simp only [triangleProjection, ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s hs
  exact term_mono K L (mem_cellTriangle p s.1 s.2 |>.mp hs) n
    (cellTensorInclusion_mem K L s.1 s.2 n (cellTensorCoordinate K L s.1 s.2 n x))

/-- The triangular projection fixes every defining stage of the filtration. -/
@[reassoc]
theorem stageToTotal_triangleProjection (A B p : ℕ) (hab : A + B ≤ p) (n : ℤ) :
    (stageToTotal K L A B).f n ≫ triangleProjection K L p n =
      (stageToTotal K L A B).f n := by
  rw [stageToTotal_eq_sum_cells K L A B n]
  simp only [Preadditive.sum_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [cellTensorInclusion_triangleProjection K L p a b n (by
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hb
    omega)]

/-- The projection is the identity on the existing (triangular) filtration term. -/
theorem triangleProjection_eq_self (p : ℕ) (n : ℤ) (x : (total K L).X n)
    (hx : x ∈ term K L p n) : triangleProjection K L p n x = x := by
  have hle : term K L p n ≤ LinearMap.ker
      ((triangleProjection K L p n).hom - LinearMap.id) := by
    apply iSup_le
    intro s y hy
    obtain ⟨z, rfl⟩ := hy
    change triangleProjection K L p n ((stageToTotal K L s.1.1 s.1.2).f n z) -
      (stageToTotal K L s.1.1 s.1.2).f n z = 0
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom
      (stageToTotal_triangleProjection K L s.1.1 s.1.2 p s.2 n) z)
  exact sub_eq_zero.mp (hle hx)

/-- Its image is exactly the original sum of stage-tensor images. -/
theorem range_triangleProjection (p : ℕ) (n : ℤ) :
    LinearMap.range (triangleProjection K L p n).hom = term K L p n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact triangleProjection_mem K L p n x
  · intro x hx
    exact ⟨x, triangleProjection_eq_self K L p n x hx⟩

/-- Explicit degreewise retraction of the adjacent filtration inclusion. -/
def inclusionRetraction (p : ℕ) (n : ℤ) :
    (filtration K L (p + 1)).X n ⟶ (filtration K L p).X n :=
  ModuleCat.ofHom (((triangleProjection K L p n).hom.comp
    (term K L (p + 1) n).subtype).codRestrict (term K L p n)
      (fun x => triangleProjection_mem K L p n x.1))

@[reassoc]
theorem inclusion_inclusionRetraction (p : ℕ) (n : ℤ) :
    (inclusion K L (Nat.le_succ p)).f n ≫ inclusionRetraction K L p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  exact triangleProjection_eq_self K L p n x.1 x.2

/-- Adjacent inclusions of the actual triangular filtration split in each degree. -/
theorem inclusion_degreewise_split (p : ℕ) (n : ℤ) :
    ∃ r : (filtration K L (p + 1)).X n ⟶ (filtration K L p).X n,
      (inclusion K L (Nat.le_succ p)).f n ≫ r = 𝟙 _ :=
  ⟨inclusionRetraction K L p n, inclusion_inclusionRetraction K L p n⟩


/-- A pure tensor has finite total attaching stage, regardless of its cochain degrees. -/
theorem pureTensor_mem (i j n : ℤ) (h : i + j = n)
    (x : (replacement K).X i) (y : (replacement L).X j) :
    ∃ p, totalι K L i j n h (TensorProduct.tmul R x y) ∈ term K L p n := by
  obtain ⟨a, x, rfl⟩ := replacement_term_rep K i x
  obtain ⟨b, y, rfl⟩ := replacement_term_rep L j y
  refine ⟨a + b, range_le_term K L a b (a + b) le_rfl n ?_⟩
  refine ⟨HomologicalComplex.ιMapBifunctor (stage K a).complex (stage L b).complex
    (curried R) (up ℤ) i j n h (TensorProduct.tmul R x y), ?_⟩
  exact ConcreteCategory.congr_hom (stageToTotal_ι K L a b i j n h)
    (TensorProduct.tmul R x y)

/-- Exhaustiveness in every cochain degree. -/
theorem iSup_term (n : ℤ) : (⨆ p, term K L p n) = ⊤ := by
  let U := ⨆ p, term K L p n
  have hq : (ModuleCat.ofHom U.mkQ : (total K L).X n ⟶ ModuleCat.of R ((total K L).X n ⧸ U)) = 0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    obtain ⟨p, hp⟩ := pureTensor_mem K L i j n h x y
    change U.mkQ (totalι K L i j n h (TensorProduct.tmul R x y)) = 0
    exact (Submodule.Quotient.mk_eq_zero U).mpr (le_iSup (term K L · n) p hp)
  apply top_unique
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero U).mp
  exact ConcreteCategory.congr_hom hq x

/-- Exhaustiveness as finite-stage membership, useful for descending compatible maps. -/
theorem exists_mem_term (n : ℤ) (x : (total K L).X n) :
    ∃ p, x ∈ term K L p n := by
  have hx : x ∈ ⨆ p, term K L p n := by rw [iSup_term]; trivial
  refine Submodule.iSup_induction (term K L · n)
    (motive := fun y => ∃ p, y ∈ term K L p n) hx ?_ ?_ ?_
  · intro p y hy
    exact ⟨p, hy⟩
  · exact ⟨0, (term K L 0 n).zero_mem⟩
  · intro x y hx hy
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨max p q, (term K L (max p q) n).add_mem
      (term_mono K L (le_max_left p q) n hp)
      (term_mono K L (le_max_right p q) n hq)⟩

end ModuleCat.CellReplacement.TensorFiltration
