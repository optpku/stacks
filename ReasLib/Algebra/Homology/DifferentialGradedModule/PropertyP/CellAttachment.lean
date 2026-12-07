module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Coproduct

/-!
# Private proposal: explicit free DG cells and a single attachment

No resolution or cover is selected from an existence proposition. A cell of degree `s`
is the shifted regular module `A[-s]`. All carriers are small in `v`, independently of `u`.
The only admitted fields below are equations for the displayed data.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

private theorem castLinearMap_apply {P N N' : ModuleCat.{v} R}
    (h : N = N') (f : P →ₗ[R] N) (x : P) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

private theorem smul_cast_right (M : DifferentialGradedModule.{u, v} A)
    (p : ℤ) {i j : ℤ} (h : i = j) (x : M.X p) (a : A.X i) :
    M.smul p j x (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) a) =
      cast (congrArg (fun n : ℤ ↦ (M.X (p + n) : Type v)) h) (M.smul p i x a) := by
  cases h
  rfl

private theorem cast_module_zero {N N' : ModuleCat.{v} R} (h : N = N') :
    cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (0 : N) = (0 : N') := by
  cases h
  rfl

private theorem cast_prod {P Q P' Q' : Type v} (hp : P = P') (hq : Q = Q')
    (h : (P × Q) = (P' × Q')) (x : P × Q) :
    cast h x = (cast hp x.1, cast hq x.2) := by
  subst P'
  subst Q'
  rfl

private theorem map_component_cast {F G : ℤ → Type v} (f : ∀ n, F n → G n)
    {i j : ℤ} (h : i = j) (x : F i) :
    f j (cast (congrArg F h) x) = cast (congrArg G h) (f i x) := by
  cases h
  rfl

/-- A homogeneous family of free DG cells, with its actual direct-sum carrier. -/
abbrev freeCells {I : Type v} (s : I → ℤ) : DifferentialGradedModule.{u, v} A :=
  Coproduct.obj (fun i ↦ DifferentialGradedModule.shift A.regularModule (-s i))

/-- The presentation of the free piece uses both explicit arrows of the concrete coproduct
comparison; it does not select an inverse from an `IsIso` assertion. -/
def freePiece {I : Type v} (s : I → ℤ) : Piece A (freeCells (A := A) s) where
  index := I
  degree := fun i ↦ -s i
  iso := (Coproduct.iso (fun i ↦ DifferentialGradedModule.shift A.regularModule (-s i))).symm

/-- Inclusion of a coefficient into its specified free cell. -/
def cellCoeff {I : Type v} (s : I → ℤ) (n : ℤ) (i : I) :
    A.X (n + -s i) →ₗ[R] (freeCells (A := A) s).X n :=
  Coproduct.injectionLinearMap
    (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) i n

/-- Send a free cell to a prescribed homogeneous element, without asserting it is closed. -/
def evaluationSummand {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (n : ℤ) (i : I) : A.X (n + -s i) →ₗ[R] M.X n :=
  ModuleCat.castLinearMap (congrArg M.X (by omega)) (M.smul (s i) (n + -s i) (z i))

/-- The actual linear extension of the prescribed generator images. -/
def evaluation {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i)) (n : ℤ) :
    (freeCells (A := A) s).X n →ₗ[R] M.X n := by
  classical
  exact DirectSum.toModule R I _ (evaluationSummand s M z n)

/-- Evaluation on a single coefficient is the specified action on the generator image. -/
theorem evaluation_cellCoeff {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (n : ℤ) (i : I) (a : A.X (n + -s i)) :
    evaluation s M z n (cellCoeff s n i a) = evaluationSummand s M z n i a := by
  classical
  exact DirectSum.toModule_lof R (M := fun j ↦ (A.X (n + -s j) : Type v))
    (φ := evaluationSummand s M z n) i a

private theorem smul_cast_left (M : DifferentialGradedModule.{u, v} A)
    {p q : ℤ} (h : p = q) (i : ℤ) (x : M.X p) (a : A.X i) :
    M.smul q i (cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) h) x) a =
      cast (congrArg (fun n : ℤ ↦ (M.X (n + i) : Type v)) h) (M.smul p i x a) := by
  cases h
  rfl

private theorem shift_action_apply (k n m : ℤ) (x : A.X (n + k)) (a : A.X m) :
    (DifferentialGradedModule.shift A.regularModule k).smul n m x a =
      cast (congrArg (fun t : ℤ ↦ (A.X t : Type v))
        (DifferentialGradedModule.shift_smul_index n m k)) (A.mul (n + k) m x a) := by
  have ht {P Q N N' : ModuleCat.{v} R} (h : N = N')
      (f : P →ₗ[R] Q →ₗ[R] N) (x : P) (y : Q) :
      ModuleCat.castLinearMap
        (congrArg (fun X : ModuleCat.{v} R ↦ ModuleCat.of R (Q →ₗ[R] X)) h) f x y =
        cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x y) := by
    cases h
    rfl
  exact ht (congrArg A.X (DifferentialGradedModule.shift_smul_index n m k))
    (A.mul (n + k) m) x a

/-- Evaluation on a cell respects the homogeneous right action. -/
theorem evaluationSummand_smul {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (n m : ℤ) (i : I) (x : A.X (n + -s i)) (a : A.X m) :
    evaluationSummand s M z (n + m) i
      ((DifferentialGradedModule.shift A.regularModule (-s i)).smul n m x a) =
      M.smul n m (evaluationSummand s M z n i x) a := by
  rw [shift_action_apply]
  unfold evaluationSummand
  simp only [castLinearMap_apply]
  erw [smul_cast_right M (s i) (DifferentialGradedModule.shift_smul_index n m (-s i)),
    smul_cast_left M (by omega : s i + (n + -s i) = n), M.smul_mul]
  simp only [cast_cast]

/-- The displayed linear evaluation is a map of graded right modules. -/
theorem evaluation_smul {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (p i : ℤ) (x : (freeCells (A := A) s).X p) (a : A.X i) :
    evaluation s M z (p + i) ((freeCells (A := A) s).smul p i x a) =
      M.smul p i (evaluation s M z p x) a := by
  have h : (evaluation s M z (p + i)).comp (((freeCells (A := A) s).smul p i).flip a) =
      ((M.smul p i).flip a).comp (evaluation s M z p) := by
    classical
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro y
    change evaluation s M z (p + i)
      ((freeCells (A := A) s).smul p i (cellCoeff s p j y) a) =
        M.smul p i (evaluation s M z p (cellCoeff s p j y)) a
    change evaluation s M z (p + i)
      (Coproduct.action (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) p i
        (Coproduct.injectionLinearMap (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) j p y) a) = _
    rw [Coproduct.action_injection_apply]
    change evaluation s M z (p + i) (cellCoeff s (p + i) j ((DifferentialGradedModule.shift A.regularModule (-s j)).smul p i y a)) =
      M.smul p i (evaluation s M z p (cellCoeff s p j y)) a
    rw [evaluation_cellCoeff, evaluation_cellCoeff]
    exact evaluationSummand_smul s M z p i j y a
  exact LinearMap.congr_fun h x

/-- Change the labels of free cells, preserving their degrees. -/
def reindexLinear {I J : Type v} (s : I → ℤ) (t : J → ℤ)
    (h : I → J) (hs : ∀ i, s i = t (h i)) (n : ℤ) :
    (freeCells (A := A) s).X n →ₗ[R] (freeCells (A := A) t).X n := by
  classical
  exact DirectSum.toModule R I _ (fun i ↦
    (cellCoeff t n (h i)).comp
      (ModuleCat.castLinearMap (congrArg A.X (by rw [hs i])) LinearMap.id))

private theorem shiftEq_hom (p q : ℤ) (e : p = q) (n : ℤ) :
    (eqToHom (congrArg (fun k ↦ DifferentialGradedModule.shift A.regularModule (-k)) e)).hom n =
      ModuleCat.castLinearMap (congrArg A.X (by rw [e])) LinearMap.id := by
  subst q
  rfl

private theorem reindexLinear_eq_desc {I J : Type v} (s : I → ℤ) (t : J → ℤ)
    (h : I → J) (hs : ∀ i, s i = t (h i)) (n : ℤ) :
    reindexLinear (A := A) s t h hs n =
      (Coproduct.desc (fun i ↦ DifferentialGradedModule.shift A.regularModule (-s i))
        (fun i ↦ eqToHom (congrArg (fun k ↦ DifferentialGradedModule.shift A.regularModule (-k))
          (hs i)) ≫ Coproduct.ι
            (fun j ↦ DifferentialGradedModule.shift A.regularModule (-t j)) (h i))).hom n := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro a
  simp only [reindexLinear, DirectSum.toModule_lof, LinearMap.comp_apply,
    Coproduct.desc_hom, Coproduct.descLinearMap,
    DifferentialGradedModule.DirectSum.descWith, DirectSum.toModule_lof]
  change cellCoeff t n (h i)
    (ModuleCat.castLinearMap (congrArg A.X (by rw [hs i])) LinearMap.id a) = cellCoeff t n (h i)
      ((eqToHom (congrArg (fun k ↦ DifferentialGradedModule.shift A.regularModule (-k)) (hs i))).hom n a)
  rw [shiftEq_hom (s i) (t (h i)) (hs i) n]
  rfl

/-- Relabelling carries each coefficient to its labelled summand, with degree transport. -/
theorem reindexLinear_cellCoeff {I J : Type v} (s : I → ℤ) (t : J → ℤ)
    (h : I → J) (hs : ∀ i, s i = t (h i)) (n : ℤ) (i : I)
    (a : A.X (n + -s i)) :
    reindexLinear s t h hs n (cellCoeff s n i a) =
      cellCoeff t n (h i)
        (ModuleCat.castLinearMap (congrArg A.X (by rw [hs i])) LinearMap.id a) := by
  classical
  exact DirectSum.toModule_lof R (φ := fun j ↦
    (cellCoeff t n (h j)).comp
      (ModuleCat.castLinearMap (congrArg A.X (by rw [hs j]))
        (LinearMap.id : A.X (n + -s j) →ₗ[R] A.X (n + -s j)))) i a

/-- The specified relabelling is a DG morphism. -/
def reindex {I J : Type v} (s : I → ℤ) (t : J → ℤ)
    (h : I → J) (hs : ∀ i, s i = t (h i)) :
    freeCells (A := A) s ⟶ freeCells (A := A) t where
  hom := reindexLinear s t h hs
  comm_d := by
    intro n x
    simp only [reindexLinear_eq_desc]
    exact DifferentialGradedModule.Hom.comm_d _ n x
  comm_smul := by
    intro p i x a
    simp only [reindexLinear_eq_desc]
    exact DifferentialGradedModule.Hom.comm_smul _ p i x a

@[simp] theorem reindexLinear_id {I : Type v} (s : I → ℤ) (n : ℤ) :
    reindexLinear (A := A) s s id (fun _ ↦ rfl) n = LinearMap.id := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro a
  change reindexLinear s s id (fun _ ↦ rfl) n (cellCoeff s n i a) = cellCoeff s n i a
  rw [reindexLinear_cellCoeff]
  rfl

/-- Relabelling composes with the corresponding composite of label functions. -/
theorem reindexLinear_comp {I J K : Type v} (s : I → ℤ) (t : J → ℤ) (r : K → ℤ)
    (h : I → J) (k : J → K) (hs : ∀ i, s i = t (h i)) (ht : ∀ j, t j = r (k j)) (n : ℤ) :
    (reindexLinear (A := A) t r k ht n).comp (reindexLinear s t h hs n) =
      reindexLinear s r (k ∘ h) (fun i ↦ (hs i).trans (ht (h i))) n := by
  classical
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro a
  change reindexLinear t r k ht n (reindexLinear s t h hs n (cellCoeff s n i a)) =
    reindexLinear s r (k ∘ h) (fun j ↦ (hs j).trans (ht (h j))) n (cellCoeff s n i a)
  rw [reindexLinear_cellCoeff, reindexLinear_cellCoeff, reindexLinear_cellCoeff]
  simp only [castLinearMap_apply, LinearMap.id_apply, cast_cast, Function.comp_apply]

private theorem differential_cellCoeff {I : Type v} (s : I → ℤ) (n : ℤ) (i : I)
    (a : A.X (n + -s i)) :
    (freeCells (A := A) s).d n (cellCoeff s n i a) =
      cellCoeff s (n + 1) i
        ((DifferentialGradedModule.shift A.regularModule (-s i)).d n a) := by
  exact Coproduct.differential_injection_apply
    (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) i n a

private theorem action_cellCoeff {I : Type v} (s : I → ℤ) (p k : ℤ) (i : I)
    (x : A.X (p + -s i)) (a : A.X k) :
    (freeCells (A := A) s).smul p k (cellCoeff s p i x) a =
      cellCoeff s (p + k) i
        ((DifferentialGradedModule.shift A.regularModule (-s i)).smul p k x a) := by
  exact Coproduct.action_injection_apply
    (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) i p k x a

private theorem module_cast_smul (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (r : R) (x : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x := by
  cases h
  rfl

private theorem action_d (M : DifferentialGradedModule.{u, v} A)
    (p q n : ℤ) (h : p + q = n) (z : M.X p) (a : A.X q) :
    M.d n (cast (congrArg (fun t : ℤ ↦ (M.X t : Type v)) h) (M.smul p q z a)) =
      cast (congrArg (fun t : ℤ ↦ (M.X t : Type v)) (by omega : p + 1 + q = n + 1))
        (M.smul (p + 1) q (M.d p z) a) +
      (p.negOnePow : R) •
        cast (congrArg (fun t : ℤ ↦ (M.X t : Type v)) (by omega : p + (q + 1) = n + 1))
          (M.smul p (q + 1) z (A.d q a)) := by
  subst n
  exact M.comm_d p q z a

private theorem shift_d_apply (k n : ℤ) (a : A.X (n + k)) :
    (DifferentialGradedModule.shift A.regularModule k).d n a =
      cast (congrArg (fun t : ℤ ↦ (A.X t : Type v))
        (DifferentialGradedModule.shift_d_index n k))
        ((k.negOnePow : R) • A.d (n + k) a) := by
  exact castLinearMap_apply _ _ a

/-- Evaluation's differential has the generator-boundary term and the shifted coefficient term. -/
theorem evaluationSummand_d {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (n : ℤ) (i : I) (a : A.X (n + -s i)) :
    M.d n (evaluationSummand s M z n i a) =
      cast (congrArg (fun t : ℤ ↦ (M.X t : Type v))
        (by omega : s i + 1 + (n + -s i) = n + 1))
        (M.smul (s i + 1) (n + -s i) (M.d (s i) (z i)) a) +
      evaluationSummand s M z (n + 1) i
        ((DifferentialGradedModule.shift A.regularModule (-s i)).d n a) := by
  unfold evaluationSummand
  rw [castLinearMap_apply, castLinearMap_apply, action_d M (s i) (n + -s i) n (by omega),
    shift_d_apply, smul_cast_right M (s i) (DifferentialGradedModule.shift_d_index n (-s i)),
    map_smul]
  simp only [cast_cast, Int.negOnePow_neg]
  rw [module_cast_smul M.X (by omega : s i + (n + -s i + 1) = n + 1)]

/-- A family of cycles gives a DG map by its actual right `A`-linear extension. -/
def fromCycles {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i))
    (hz : ∀ i, M.d (s i) (z i) = 0) : freeCells (A := A) s ⟶ M where
  hom := evaluation s M z
  comm_d := by
    intro n x
    have h : (evaluation s M z (n + 1)).comp ((freeCells (A := A) s).d n) =
        (M.d n).comp (evaluation s M z n) := by
      classical
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro a
      change A.X (n + -s i) at a
      change evaluation s M z (n + 1)
        ((freeCells (A := A) s).d n (cellCoeff s n i a)) =
          M.d n (evaluation s M z n (cellCoeff s n i a))
      rw [differential_cellCoeff]
      rw [evaluation_cellCoeff, evaluation_cellCoeff, evaluationSummand_d, hz]
      simp only [map_zero, LinearMap.zero_apply,
        cast_module_zero (congrArg M.X (by omega : s i + 1 + (n + -s i) = n + 1)),
        zero_add]
    exact LinearMap.congr_fun h x
  comm_smul := evaluation_smul s M z

/-- The complete set of homogeneous cycles, rather than chosen representatives. -/
def CycleIndex (M : DifferentialGradedModule.{u, v} A) : Type v :=
  Σ n : ℤ, {z : M.X n // M.d n z = 0}

/-- Stage zero is free on every homogeneous cycle of the target. -/
abbrev initial (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.{u, v} A := freeCells (fun i : CycleIndex M ↦ i.1)

/-- Stage-zero augmentation sends the generator indexed by a cycle to that cycle. -/
def initialπ (M : DifferentialGradedModule.{u, v} A) : initial M ⟶ M :=
  fromCycles (fun i : CycleIndex M ↦ i.1) M (fun i ↦ i.2.1) (fun i ↦ i.2.2)

/-- Target maps act on all cycle labels by their stored degreewise functions. -/
def cycleIndexMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    CycleIndex M → CycleIndex N := fun i ↦
  ⟨i.1, f.hom i.1 i.2.1, by
    rw [← f.comm_d, i.2.2, map_zero]⟩

/-- The actual functorial stage-zero comparison. -/
def initialMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    initial M ⟶ initial N :=
  reindex _ _ (cycleIndexMap f) (fun _ ↦ rfl)

@[simp] theorem initialMap_id (M : DifferentialGradedModule.{u, v} A) :
    initialMap (𝟙 M) = 𝟙 (initial M) := by
  have hi : cycleIndexMap (𝟙 M) = id := by
    funext i
    cases i
    rfl
  apply DifferentialGradedModule.hom_ext
  intro n x
  change reindexLinear (fun i : CycleIndex M ↦ i.1) (fun i : CycleIndex M ↦ i.1) (cycleIndexMap (𝟙 M)) (fun _ ↦ rfl) n x = x
  simp only [hi, reindexLinear_id, LinearMap.id_apply]

@[simp] theorem initialMap_comp {L M N : DifferentialGradedModule.{u, v} A}
    (f : L ⟶ M) (g : M ⟶ N) : initialMap (f ≫ g) = initialMap f ≫ initialMap g := by
  have hi : cycleIndexMap (f ≫ g) = cycleIndexMap g ∘ cycleIndexMap f := by
    funext i
    cases i
    rfl
  apply DifferentialGradedModule.hom_ext
  intro n x
  change reindexLinear (fun i : CycleIndex L ↦ i.1) (fun i : CycleIndex N ↦ i.1) (cycleIndexMap (f ≫ g)) (fun _ ↦ rfl) n x =
    ((reindexLinear (fun i : CycleIndex M ↦ i.1) (fun i : CycleIndex N ↦ i.1) (cycleIndexMap g) (fun _ ↦ rfl) n).comp
      (reindexLinear (fun i : CycleIndex L ↦ i.1) (fun i : CycleIndex M ↦ i.1) (cycleIndexMap f) (fun _ ↦ rfl) n)) x
  rw [reindexLinear_comp]
  simp only [hi]

/-- An attachment label specifies the new generator degree, its closed boundary, and its
augmentation image, including the equality that makes the augmentation a chain map. -/
structure AttachIndex {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) where
  degree : ℤ
  cycle : P.X (degree + 1)
  closed : P.d (degree + 1) cycle = 0
  image : M.X degree
  boundary : π.hom (degree + 1) cycle = M.d degree image

/-- Free graded cells to add in the next stage. The coefficient universe is `v`. -/
abbrev newCells {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) :
    DifferentialGradedModule.{u, v} A :=
  freeCells (fun i : AttachIndex π ↦ i.degree)

/-- The off-diagonal differential on one cell coefficient is `c · a`. -/
def boundarySummand {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (n : ℤ) (i : AttachIndex π) : A.X (n + -i.degree) →ₗ[R] P.X (n + 1) :=
  ModuleCat.castLinearMap (congrArg P.X (by omega))
    (P.smul (i.degree + 1) (n + -i.degree) i.cycle)

/-- Extend the off-diagonal differential over the actual direct sum. -/
def boundaryLinear {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) (n : ℤ) :
    (newCells π).X n →ₗ[R] P.X (n + 1) := by
  classical
  exact DirectSum.toModule R (AttachIndex π) _ (boundarySummand π n)

/-- The off-diagonal differential on each coefficient is the actual old-cycle action. -/
theorem boundaryLinear_cellCoeff {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (n : ℤ) (i : AttachIndex π) (a : A.X (n + -i.degree)) :
    boundaryLinear π n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a) =
      boundarySummand π n i a := by
  classical
  exact DirectSum.toModule_lof R (M := fun j : AttachIndex π ↦ (A.X (n + -j.degree) : Type v))
    (φ := boundarySummand π n) i a

/-- The boundary is a degree-one homomorphism of graded right modules. -/
theorem boundaryLinear_smul {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (p k : ℤ) (x : (newCells π).X p) (a : A.X k) :
    boundaryLinear π (p + k) ((newCells π).smul p k x a) =
      cast (congrArg (fun t : ℤ ↦ (P.X t : Type v))
        (by omega : p + 1 + k = p + k + 1))
        (P.smul (p + 1) k (boundaryLinear π p x) a) := by
  have h : (boundaryLinear π (p + k)).comp (((newCells π).smul p k).flip a) =
      (ModuleCat.castLinearMap (congrArg P.X (by omega : p + 1 + k = p + k + 1))
        ((P.smul (p + 1) k).flip a)).comp (boundaryLinear π p) := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro y
    change A.X (p + -i.degree) at y
    change boundaryLinear π (p + k)
      ((newCells π).smul p k (cellCoeff (fun j : AttachIndex π ↦ j.degree) p i y) a) = _
    rw [action_cellCoeff]
    change boundaryLinear π (p + k)
      (cellCoeff (fun j : AttachIndex π ↦ j.degree) (p + k) i
        ((DifferentialGradedModule.shift A.regularModule (-i.degree)).smul p k y a)) = _
    rw [boundaryLinear_cellCoeff]
    change boundarySummand π (p + k) i
      ((DifferentialGradedModule.shift A.regularModule (-i.degree)).smul p k y a) =
        ModuleCat.castLinearMap (congrArg P.X (by omega : p + 1 + k = p + k + 1))
          ((P.smul (p + 1) k).flip a) (boundaryLinear π p (cellCoeff _ p i y))
    rw [boundaryLinear_cellCoeff, shift_action_apply]
    unfold boundarySummand
    simp only [castLinearMap_apply, LinearMap.flip_apply]
    erw [smul_cast_right P (i.degree + 1) (DifferentialGradedModule.shift_smul_index p k (-i.degree)),
      smul_cast_left P (by omega : i.degree + 1 + (p + -i.degree) = p + 1), P.smul_mul]
    simp only [cast_cast]
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, castLinearMap_apply] using LinearMap.congr_fun h x

/-- The off-diagonal differential anticommutes with the two diagonal differentials. -/
theorem boundaryLinear_d {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (n : ℤ) (x : (newCells π).X n) :
    P.d (n + 1) (boundaryLinear π n x) +
      boundaryLinear π (n + 1) ((newCells π).d n x) = 0 := by
  have h : (P.d (n + 1)).comp (boundaryLinear π n) +
      (boundaryLinear π (n + 1)).comp ((newCells π).d n) = 0 := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    change A.X (n + -i.degree) at a
    change P.d (n + 1) (boundaryLinear π n (cellCoeff _ n i a)) +
      boundaryLinear π (n + 1)
        ((newCells π).d n (cellCoeff _ n i a)) = 0
    rw [differential_cellCoeff]
    change P.d (n + 1) (boundaryLinear π n (cellCoeff _ n i a)) +
      boundaryLinear π (n + 1) (cellCoeff _ (n + 1) i
        ((DifferentialGradedModule.shift A.regularModule (-i.degree)).d n a)) = 0
    rw [boundaryLinear_cellCoeff, boundaryLinear_cellCoeff]
    unfold boundarySummand
    rw [castLinearMap_apply, castLinearMap_apply,
      action_d P (i.degree + 1) (n + -i.degree) (n + 1) (by omega), i.closed]
    simp only [map_zero, LinearMap.zero_apply,
      cast_module_zero (congrArg P.X (by omega : i.degree + 1 + 1 + (n + -i.degree) = n + 1 + 1)),
      zero_add]
    rw [shift_d_apply,
      smul_cast_right P (i.degree + 1) (DifferentialGradedModule.shift_d_index n (-i.degree)),
      map_smul]
    simp only [cast_cast]
    rw [module_cast_smul P.X (by omega : i.degree + 1 + (n + -i.degree + 1) = n + 1 + 1)]
    simp only [Int.negOnePow_succ, Int.negOnePow_neg, Units.val_neg, Int.cast_neg, neg_smul]
    exact neg_add_cancel _
  exact LinearMap.congr_fun h x

/-- The label's boundary equation makes evaluation compatible with the attachment differential. -/
theorem evaluation_attachment_d {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (n : ℤ) (x : (newCells π).X n) :
    π.hom (n + 1) (boundaryLinear π n x) +
      evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) (n + 1)
        ((newCells π).d n x) =
      M.d n (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n x) := by
  have h : (π.hom (n + 1)).comp (boundaryLinear π n) +
      (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) (n + 1)).comp
        ((newCells π).d n) =
      (M.d n).comp (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n) := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    change A.X (n + -i.degree) at a
    change π.hom (n + 1) (boundaryLinear π n (cellCoeff _ n i a)) +
      evaluation _ M _ (n + 1) ((newCells π).d n (cellCoeff _ n i a)) =
        M.d n (evaluation _ M _ n (cellCoeff _ n i a))
    rw [differential_cellCoeff]
    change π.hom (n + 1) (boundaryLinear π n (cellCoeff _ n i a)) +
      evaluation _ M _ (n + 1) (cellCoeff _ (n + 1) i
        ((DifferentialGradedModule.shift A.regularModule (-i.degree)).d n a)) =
        M.d n (evaluation _ M _ n (cellCoeff _ n i a))
    rw [boundaryLinear_cellCoeff, evaluation_cellCoeff, evaluation_cellCoeff, evaluationSummand_d]
    apply congrArg (fun y ↦ y + _)
    unfold boundarySummand
    rw [castLinearMap_apply, map_component_cast (fun n x ↦ π.hom n x)
      (by omega : i.degree + 1 + (n + -i.degree) = n + 1), π.comm_smul, i.boundary]
  exact LinearMap.congr_fun h x

/-- The attached module is the graded direct sum `P ⊕ newCells π`, with
`d(p,x) = (d p + boundary x, d x)`. In particular `d(e_(c,m)) = c`. -/
def attach {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) :
    DifferentialGradedModule.{u, v} A where
  X n := ModuleCat.of R (P.X n × (newCells π).X n)
  d n := ((P.d n).comp (LinearMap.fst R _ _) +
      (boundaryLinear π n).comp (LinearMap.snd R _ _)).prod
    ((newCells π).d n |>.comp (LinearMap.snd R _ _))
  smul p i :=
    { toFun := fun x ↦
        (P.smul p i x.1).prod ((newCells π).smul p i x.2)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro a
        change (P.smul p i (x.1 + y.1) a, (newCells π).smul p i (x.2 + y.2) a) =
          (P.smul p i x.1 a + P.smul p i y.1 a,
            (newCells π).smul p i x.2 a + (newCells π).smul p i y.2 a)
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro a
        change (P.smul p i (r • x.1) a, (newCells π).smul p i (r • x.2) a) =
          (r • P.smul p i x.1 a, r • (newCells π).smul p i x.2 a)
        simp only [map_smul, LinearMap.smul_apply] }
  d_sq := by
    intro n x
    apply Prod.ext
    · change P.d (n + 1) (P.d n x.1 + boundaryLinear π n x.2) +
        boundaryLinear π (n + 1) ((newCells π).d n x.2) = 0
      rw [map_add, P.d_sq, zero_add, boundaryLinear_d]
    · exact (newCells π).d_sq n x.2
  smul_one := by
    intro r p x
    rw [cast_prod (zeroActionTarget (M := P.X) p)
      (zeroActionTarget (M := (newCells π).X) p)]
    exact Prod.ext (P.smul_one r p x.1) ((newCells π).smul_one r p x.2)
  smul_mul := by
    intro p i j x a b
    rw [cast_prod (mulActionTarget (M := P.X) p i j)
      (mulActionTarget (M := (newCells π).X) p i j)]
    exact Prod.ext (P.smul_mul p i j x.1 a b) ((newCells π).smul_mul p i j x.2 a b)
  comm_d := by
    intro p i x a
    rw [cast_prod (dLeftActionTarget (M := P.X) p i)
      (dLeftActionTarget (M := (newCells π).X) p i),
      cast_prod (dRightActionTarget (M := P.X) p i)
      (dRightActionTarget (M := (newCells π).X) p i)]
    apply Prod.ext
    · change P.d (p + i) (P.smul p i x.1 a) +
        boundaryLinear π (p + i) ((newCells π).smul p i x.2 a) =
          cast (dLeftActionTarget p i)
            (P.smul (p + 1) i (P.d p x.1 + boundaryLinear π p x.2) a) +
          (p.negOnePow : R) • cast (dRightActionTarget p i)
            (P.smul p (i + 1) x.1 (A.d i a))
      rw [P.comm_d, boundaryLinear_smul, map_add, LinearMap.add_apply]
      have hc {j k : ℤ} (h : j = k) (y z : P.X j) :
          cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) h) (y + z) =
            cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) h) y +
              cast (congrArg (fun t : ℤ ↦ (P.X t : Type v)) h) z := by
        cases h
        rfl
      rw [hc (by omega : p + 1 + i = p + i + 1)]
      abel
    · exact (newCells π).comm_d p i x.2 a

/-- Actual stage transition, inclusion into the first coordinate. -/
def inclusion {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) : P ⟶ attach π where
  hom n := LinearMap.inl R _ _
  comm_d := by
    intro n x
    change (P.d n x, 0) = (P.d n x + boundaryLinear π n 0, (newCells π).d n 0)
    rw [map_zero, map_zero, add_zero]
  comm_smul := by
    intro p i x a
    change (P.smul p i x a, 0) = (P.smul p i x a, (newCells π).smul p i 0 a)
    rw [map_zero]
    rfl

/-- The next augmentation sends each new generator `(c,m)` to `m`. -/
def attachπ {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) : attach π ⟶ M where
  hom n := (π.hom n).comp (LinearMap.fst R _ _) +
    (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n).comp
      (LinearMap.snd R _ _)
  comm_d := by
    intro n x
    change π.hom (n + 1) (P.d n x.1 + boundaryLinear π n x.2) +
      evaluation _ M _ (n + 1) ((newCells π).d n x.2) =
        M.d n (π.hom n x.1 + evaluation _ M _ n x.2)
    rw [map_add, map_add, π.comm_d, add_assoc, evaluation_attachment_d]
  comm_smul := by
    intro p i x a
    change π.hom (p + i) (P.smul p i x.1 a) +
      evaluation _ M _ (p + i) ((newCells π).smul p i x.2 a) =
        M.smul p i (π.hom p x.1 + evaluation _ M _ p x.2) a
    rw [π.comm_smul, evaluation_smul, map_add, LinearMap.add_apply]

/-- Projection to the explicit successive free piece is a DG map. -/
def projection {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) :
    attach π ⟶ newCells π where
  hom n := LinearMap.snd R _ _
  comm_d := by intro n x; rfl
  comm_smul := by intro p i x a; rfl

/-- The underlying graded splitting is inclusion into the second coordinate. It is deliberately
not asserted to be a DG map: the new generator has boundary `c`. -/
def gradedSection {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) :
    Graded.Hom (newCells π).toGraded (attach π).toGraded where
  hom n := LinearMap.inr R _ _
  comm_smul := by
    intro p i x a
    change (0, (newCells π).smul p i x a) = (P.smul p i 0 a, (newCells π).smul p i x a)
    rw [map_zero]
    rfl

/-- A commuting square sends the label `(c,m)` to `(g(c),f(m))`. -/
def attachIndexMap {P Q M N : DifferentialGradedModule.{u, v} A}
    {π : P ⟶ M} {ρ : Q ⟶ N} (g : P ⟶ Q) (f : M ⟶ N)
    (h : g ≫ ρ = π ≫ f) : AttachIndex π → AttachIndex ρ := fun i ↦
  { degree := i.degree
    cycle := g.hom (i.degree + 1) i.cycle
    closed := by rw [← g.comm_d, i.closed, map_zero]
    image := f.hom i.degree i.image
    boundary := by
      have hh := congrArg (fun k ↦ k.hom (i.degree + 1) i.cycle) h
      change ρ.hom _ (g.hom _ i.cycle) = f.hom _ (π.hom _ i.cycle) at hh
      rw [hh, i.boundary, f.comm_d] }

/-- The off-diagonal differential respects the actual map on attachment labels. -/
theorem boundaryLinear_reindex {P Q M N : DifferentialGradedModule.{u, v} A}
    {π : P ⟶ M} {ρ : Q ⟶ N} (g : P ⟶ Q) (f : M ⟶ N)
    (h : g ≫ ρ = π ≫ f) (n : ℤ) (x : (newCells π).X n) :
    boundaryLinear ρ n (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n x) =
      g.hom (n + 1) (boundaryLinear π n x) := by
  have hl : (boundaryLinear ρ n).comp
      (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n) =
      (g.hom (n + 1)).comp (boundaryLinear π n) := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    change boundaryLinear ρ n (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a)) =
      g.hom (n + 1) (boundaryLinear π n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a))
    rw [reindexLinear_cellCoeff]
    change boundaryLinear ρ n (cellCoeff (fun i : AttachIndex ρ ↦ i.degree) n (attachIndexMap g f h i) a) = _
    rw [boundaryLinear_cellCoeff, boundaryLinear_cellCoeff]
    unfold boundarySummand
    rw [castLinearMap_apply, castLinearMap_apply, map_component_cast (fun n x ↦ g.hom n x)
      (by omega : i.degree + 1 + (n + -i.degree) = n + 1)]
    congr 1
    exact (g.comm_smul _ _ _ _).symm
  exact LinearMap.congr_fun hl x

/-- The actual attached comparison is block diagonal, with the induced relabelling on new cells. -/
def attachMap {P Q M N : DifferentialGradedModule.{u, v} A}
    {π : P ⟶ M} {ρ : Q ⟶ N} (g : P ⟶ Q) (f : M ⟶ N)
    (h : g ≫ ρ = π ≫ f) : attach π ⟶ attach ρ where
  hom n := (g.hom n).prodMap
    (reindexLinear (fun i : AttachIndex π ↦ i.degree)
      (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n)
  comm_d := by
    intro n x
    apply Prod.ext
    · change g.hom (n + 1) (P.d n x.1 + boundaryLinear π n x.2) =
        Q.d n (g.hom n x.1) + boundaryLinear ρ n
          (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n x.2)
      rw [map_add, g.comm_d, boundaryLinear_reindex]
    · exact (reindex (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl)).comm_d n x.2
  comm_smul := by
    intro p i x a
    apply Prod.ext
    · exact g.comm_smul p i x.1 a
    · exact (reindex (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl)).comm_smul p i x.2 a

@[simp] theorem attachMap_id {P M : DifferentialGradedModule.{u, v} A}
    (π : P ⟶ M) (h : (𝟙 P) ≫ π = π ≫ (𝟙 M)) :
    attachMap (𝟙 P) (𝟙 M) h = 𝟙 (attach π) := by
  have hi : attachIndexMap (𝟙 P) (𝟙 M) h = id := by
    funext i
    cases i
    rfl
  apply DifferentialGradedModule.hom_ext
  intro n x
  change (x.1, reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex π ↦ i.degree) (attachIndexMap (𝟙 P) (𝟙 M) h) (fun _ ↦ rfl) n x.2) = x
  simp only [hi, reindexLinear_id, LinearMap.id_apply]
  rfl

@[simp] theorem attachMap_comp {P Q S L M N : DifferentialGradedModule.{u, v} A}
    {π : P ⟶ L} {ρ : Q ⟶ M} {σ : S ⟶ N}
    (g₁ : P ⟶ Q) (f₁ : L ⟶ M) (h₁ : g₁ ≫ ρ = π ≫ f₁)
    (g₂ : Q ⟶ S) (f₂ : M ⟶ N) (h₂ : g₂ ≫ σ = ρ ≫ f₂)
    (h₃ : (g₁ ≫ g₂) ≫ σ = π ≫ (f₁ ≫ f₂)) :
    attachMap (g₁ ≫ g₂) (f₁ ≫ f₂) h₃ = attachMap g₁ f₁ h₁ ≫ attachMap g₂ f₂ h₂ := by
  have hi : attachIndexMap (g₁ ≫ g₂) (f₁ ≫ f₂) h₃ =
      attachIndexMap g₂ f₂ h₂ ∘ attachIndexMap g₁ f₁ h₁ := by
    funext i
    cases i
    rfl
  apply DifferentialGradedModule.hom_ext
  intro n x
  apply Prod.ext
  · rfl
  · change reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex σ ↦ i.degree) (attachIndexMap (g₁ ≫ g₂) (f₁ ≫ f₂) h₃) (fun _ ↦ rfl) n x.2 =
      ((reindexLinear (fun i : AttachIndex ρ ↦ i.degree) (fun i : AttachIndex σ ↦ i.degree) (attachIndexMap g₂ f₂ h₂) (fun _ ↦ rfl) n).comp
        (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g₁ f₁ h₁) (fun _ ↦ rfl) n)) x.2
    rw [reindexLinear_comp]
    simp only [hi]

@[simp] theorem inclusion_attachπ {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M) :
    inclusion π ≫ attachπ π = π := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  change π.hom n x + evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n 0 = π.hom n x
  rw [map_zero, add_zero]

@[simp] theorem initialMap_naturality {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    initialMap f ≫ initialπ N = initialπ M ≫ f := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  have h : ((initialπ N).hom n).comp ((initialMap f).hom n) =
      (f.hom n).comp ((initialπ M).hom n) := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    change evaluation (fun i : CycleIndex N ↦ i.1) N (fun i ↦ i.2.1) n (reindexLinear (fun i : CycleIndex M ↦ i.1) (fun i : CycleIndex N ↦ i.1) (cycleIndexMap f) (fun _ ↦ rfl) n (cellCoeff (fun i : CycleIndex M ↦ i.1) n i a)) =
      f.hom n (evaluation (fun i : CycleIndex M ↦ i.1) M (fun i ↦ i.2.1) n (cellCoeff (fun i : CycleIndex M ↦ i.1) n i a))
    rw [reindexLinear_cellCoeff]
    change evaluation (fun i : CycleIndex N ↦ i.1) N (fun i ↦ i.2.1) n (cellCoeff (fun i : CycleIndex N ↦ i.1) n (cycleIndexMap f i) a) =
      f.hom n (evaluation (fun i : CycleIndex M ↦ i.1) M (fun i ↦ i.2.1) n (cellCoeff (fun i : CycleIndex M ↦ i.1) n i a))
    rw [evaluation_cellCoeff, evaluation_cellCoeff]
    unfold evaluationSummand
    rw [castLinearMap_apply, castLinearMap_apply, map_component_cast (fun n x ↦ f.hom n x)
      (by omega : i.1 + (n + -i.1) = n)]
    congr 1
    exact (f.comm_smul _ _ _ _).symm
  exact LinearMap.congr_fun h x

@[simp] theorem attachMap_naturality {P Q M N : DifferentialGradedModule.{u, v} A}
    {π : P ⟶ M} {ρ : Q ⟶ N} (g : P ⟶ Q) (f : M ⟶ N)
    (h : g ≫ ρ = π ≫ f) : attachMap g f h ≫ attachπ ρ = attachπ π ≫ f := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  have hl : (evaluation (fun i : AttachIndex ρ ↦ i.degree) N (fun i ↦ i.image) n).comp
      (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n) =
      (f.hom n).comp (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n) := by
    classical
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro a
    change evaluation (fun i : AttachIndex ρ ↦ i.degree) N (fun i ↦ i.image) n (reindexLinear (fun i : AttachIndex π ↦ i.degree) (fun i : AttachIndex ρ ↦ i.degree) (attachIndexMap g f h) (fun _ ↦ rfl) n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a)) =
      f.hom n (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a))
    rw [reindexLinear_cellCoeff]
    change evaluation (fun i : AttachIndex ρ ↦ i.degree) N (fun i ↦ i.image) n (cellCoeff (fun i : AttachIndex ρ ↦ i.degree) n (attachIndexMap g f h i) a) =
      f.hom n (evaluation (fun i : AttachIndex π ↦ i.degree) M (fun i ↦ i.image) n (cellCoeff (fun i : AttachIndex π ↦ i.degree) n i a))
    rw [evaluation_cellCoeff, evaluation_cellCoeff]
    unfold evaluationSummand
    rw [castLinearMap_apply, castLinearMap_apply, map_component_cast (fun n x ↦ f.hom n x)
      (by omega : i.degree + (n + -i.degree) = n)]
    congr 1
    exact (f.comm_smul _ _ _ _).symm
  have hh := congrArg (fun k ↦ k.hom n x.1) h
  change ρ.hom n (g.hom n x.1) = f.hom n (π.hom n x.1) at hh
  change ρ.hom n (g.hom n x.1) + _ = f.hom n (π.hom n x.1 + _)
  rw [map_add, hh]
  exact congrArg (fun y ↦ f.hom n (π.hom n x.1) + y) (LinearMap.congr_fun hl x.2)

/-- The unit coefficient in the generator's degree, with its actual degree transport. -/
def cellUnit {I : Type v} (s : I → ℤ) (i : I) : A.X (s i + -s i) :=
  cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (add_neg_cancel (s i)).symm) A.one

/-- Evaluation of the transported unit is the prescribed generator image. -/
theorem evaluationSummand_cellUnit {I : Type v} (s : I → ℤ)
    (M : DifferentialGradedModule.{u, v} A) (z : ∀ i, M.X (s i)) (i : I) :
    evaluationSummand s M z (s i) i (cellUnit s i) = z i := by
  unfold evaluationSummand cellUnit
  rw [castLinearMap_apply, smul_cast_right M (s i) (add_neg_cancel (s i)).symm]
  have h := congrArg (fun x ↦
    cast (congrArg (fun n : ℤ ↦ (M.X n : Type v)) (add_zero (s i))) x)
    (M.smul_one 1 (s i) (z i))
  simpa only [one_smul, cast_cast, cast_eq] using h

/-- The actual free generator with coefficient one. -/
def cellGenerator {I : Type v} (s : I → ℤ) (i : I) : (freeCells (A := A) s).X (s i) :=
  cellCoeff s (s i) i (cellUnit s i)

/-- The actual newly attached generator has zero old coordinate and unit new coefficient. -/
def attachedGenerator {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (i : AttachIndex π) : (attach π).X i.degree :=
  (0, cellGenerator (fun i : AttachIndex π ↦ i.degree) i)

/-- The differential on a free coefficient is the shifted algebra differential, including
its sign. This statement specializes correctly when `2 = 0`. -/
theorem free_d_cellCoeff {I : Type v} (s : I → ℤ) (n : ℤ) (i : I)
    (a : A.X (n + -s i)) :
    (freeCells (A := A) s).d n (cellCoeff s n i a) =
      cellCoeff s (n + 1) i
        (ModuleCat.castLinearMap
          (congrArg A.X (DifferentialGradedModule.shift_d_index n (-s i)))
          (((-s i).negOnePow : R) • (A.d (n + -s i)).hom) a) := by
  exact Coproduct.differential_injection_apply
    (fun j ↦ DifferentialGradedModule.shift A.regularModule (-s j)) i n a

private theorem algebra_d_cast {i j : ℤ} (h : i = j) (a : A.X i) :
    A.d j (cast (congrArg (fun n : ℤ ↦ (A.X n : Type v)) h) a) =
      cast (congrArg (fun n : ℤ ↦ (A.X (n + 1) : Type v)) h) (A.d i a) := by
  cases h
  rfl

/-- The unit generator of each free cell is closed. -/
theorem d_cellGenerator {I : Type v} (s : I → ℤ) (i : I) :
    (freeCells (A := A) s).d (s i) (cellGenerator s i) = 0 := by
  rw [cellGenerator, free_d_cellCoeff]
  have h : A.d (s i + -s i) (cellUnit s i) = 0 := by
    unfold cellUnit
    rw [algebra_d_cast (add_neg_cancel (s i)).symm, CochainDGAlgebra.d_one_eq_zero]
    exact cast_module_zero (congrArg A.X (by omega : 0 + 1 = s i + -s i + 1))
  change cellCoeff s (s i + 1) i
    (ModuleCat.castLinearMap (congrArg A.X (DifferentialGradedModule.shift_d_index (s i) (-s i))) (((-s i).negOnePow : R) • (A.d (s i + -s i)).hom)
      (cellUnit s i)) = 0
  rw [castLinearMap_apply]
  change cellCoeff s (s i + 1) i (cast
    (congrArg (fun n : ℤ ↦ (A.X n : Type v)) (DifferentialGradedModule.shift_d_index (s i) (-s i)))
    (((-s i).negOnePow : R) •
    (A.d (s i + -s i) (cellUnit s i)))) = 0
  rw [h, smul_zero,
    cast_module_zero (congrArg A.X (DifferentialGradedModule.shift_d_index (s i) (-s i))), map_zero]

/-- The off-diagonal differential sends a cell unit to its stored boundary. -/
theorem boundarySummand_cellUnit {P M : DifferentialGradedModule.{u, v} A}
    (π : P ⟶ M) (i : AttachIndex π) :
    boundarySummand π i.degree i (cellUnit (fun j : AttachIndex π ↦ j.degree) i) =
      i.cycle := by
  unfold boundarySummand cellUnit
  rw [castLinearMap_apply,
    smul_cast_right P (i.degree + 1) (add_neg_cancel i.degree).symm]
  have h := congrArg (fun x ↦
    cast (congrArg (fun n : ℤ ↦ (P.X n : Type v)) (add_zero (i.degree + 1))) x)
    (P.smul_one 1 (i.degree + 1) i.cycle)
  simpa only [one_smul, cast_cast, cast_eq] using h

/-- The new generator has the prescribed cycle as its boundary. -/
theorem d_attachedGenerator {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (i : AttachIndex π) :
    (attach π).d i.degree (attachedGenerator π i) =
      (inclusion π).hom (i.degree + 1) i.cycle := by
  change (P.d i.degree 0 + boundaryLinear π i.degree (cellGenerator _ i),
    (newCells π).d i.degree (cellGenerator _ i)) = (i.cycle, 0)
  rw [map_zero, zero_add, d_cellGenerator, cellGenerator,
    boundaryLinear_cellCoeff, boundarySummand_cellUnit]

/-- The new generator maps to the specified target element. -/
theorem π_attachedGenerator {P M : DifferentialGradedModule.{u, v} A} (π : P ⟶ M)
    (i : AttachIndex π) :
    (attachπ π).hom i.degree (attachedGenerator π i) = i.image := by
  change π.hom i.degree 0 + evaluation _ M _ i.degree (cellGenerator _ i) = i.image
  rw [map_zero, zero_add, cellGenerator, evaluation_cellCoeff, evaluationSummand_cellUnit]

/-- Stage zero hits every target cycle on its corresponding actual free generator. -/
theorem initialπ_cellGenerator (M : DifferentialGradedModule.{u, v} A) (i : CycleIndex M) :
    (initialπ M).hom i.1 (cellGenerator (fun j : CycleIndex M ↦ j.1) i) = i.2.1 := by
  change evaluation _ M _ i.1 (cellGenerator _ i) = i.2.1
  rw [cellGenerator, evaluation_cellCoeff, evaluationSummand_cellUnit]

end DifferentialGradedModule.PropertyP.PrivateConstruction
