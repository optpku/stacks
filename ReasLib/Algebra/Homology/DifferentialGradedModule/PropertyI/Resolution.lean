module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Embedding
public import ReasLib.Algebra.Homology.DifferentialGradedModule.QuasiIso

/-!
# Property I resolutions
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open Opposite
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyI

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/-- A property I resolution of `M` is a specified quasi-isomorphism to a specified right DG
module equipped with a concrete property I filtration. -/
@[stacks 09KU "property-I resolutions"]
structure Resolution (M : DifferentialGradedModule.{u, v} A) where
  /-- The resolving right DG module. -/
  obj : DifferentialGradedModule.{u, v} A
  /-- The comparison map from the original module to the resolving module. -/
  ι : M ⟶ obj
  /-- A chosen property I filtration of the resolving module. -/
  filtration : Filtration A obj
  /-- The comparison map is a quasi-isomorphism. -/
  quasiIso_ι : quasiIso A ((toK A).map ι)

namespace Resolution

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] Product.obj DifferentialGradedModule.shift shiftMap
  DegreewiseSubmodule.quotient DegreewiseSubmodule.asModule Hom.explicitKernel Hom.kernelSubmodule

private theorem resolutionCast_apply {P Q Q' : ModuleCat.{v} R} (h : Q = Q')
    (f : P →ₗ[R] Q) (x : P) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun T : ModuleCat.{v} R ↦ (T : Type v)) h) (f x) := by
  cases h
  rfl

private theorem resolutionCast_zero {P Q : ModuleCat.{v} R} (h : P = Q) :
    cast (congrArg (fun T : ModuleCat.{v} R ↦ (T : Type v)) h) (0 : P) = (0 : Q) := by
  cases h
  rfl

/-- The resolving object of a property I resolution has property I. -/
@[stacks 09KU "property I of a resolution object"]
theorem propertyI_obj {M : DifferentialGradedModule.{u, v} A} (I : Resolution A M) :
    HasPropertyI A I.obj := ⟨I.filtration⟩

/-- Pull a homogeneous character back along the given DG map. -/
def characterPull {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N)
    (i : Embedding.characterIndex A N) : Embedding.characterIndex A M :=
  ⟨i.1, i.2.comp (f.hom (-i.1)).toAddMonoidHom⟩

/-- The good-sub comparison reindexes all disk and closed-character coordinates by
precomposition.  No extension of a character or choice of a comparison is involved. -/
def goodSubMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    (Embedding.ofModule A M).target ⟶ (Embedding.ofModule A N).target :=
  Product.lift _ fun i ↦ match i with
    | .inl i => Product.proj (Embedding.middleFactor A M) (Sum.inl (characterPull A f i))
    | .inr i => Product.proj (Embedding.middleFactor A M) (Sum.inr ⟨i.1, f ≫ i.2⟩)

/-- Evaluation at pulled-back characters gives the good-sub comparison square. -/
theorem goodSubMap_naturality {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    (Embedding.ofModule A M).ι ≫ goodSubMap A f =
      f ≫ (Embedding.ofModule A N).ι := sorry

/-- Reindexing by the identity preserves every coordinate. -/
@[simp] theorem goodSubMap_id (M : DifferentialGradedModule.{u, v} A) :
    goodSubMap A (𝟙 M) = 𝟙 _ := by
  apply hom_ext
  intro n x
  funext i
  cases i with
  | inl i => rfl
  | inr i => rfl

/-- Character pullback composes in the required order. -/
@[simp] theorem goodSubMap_comp {M N P : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) :
    goodSubMap A (f ≫ g) = goodSubMap A f ≫ goodSubMap A g := by
  apply hom_ext
  intro n x
  funext i
  cases i with
  | inl i => rfl
  | inr i => rfl

/-- A commuting square carries the explicit range of its top arrow into that of its
bottom arrow. -/
theorem cokernelMap_mem {L M N P : DifferentialGradedModule.{u, v} A}
    (a : L ⟶ M) (b : N ⟶ P) (f : L ⟶ N) (g : M ⟶ P)
    (h : a ≫ g = f ≫ b) (n : ℤ) :
    LinearMap.range (a.hom n) ≤ (LinearMap.range (b.hom n)).comap (g.hom n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f.hom n x, (congrArg (fun k : L ⟶ P ↦ k.hom n x) h).symm⟩

/-- The comparison of explicit cokernels sends the class of `x` to the class of `g x`. -/
def cokernelMap {L M N P : DifferentialGradedModule.{u, v} A}
    (a : L ⟶ M) (b : N ⟶ P) (f : L ⟶ N) (g : M ⟶ P)
    (h : a ≫ g = f ≫ b) : a.explicitCokernel ⟶ b.explicitCokernel where
  hom n := (LinearMap.range (a.hom n)).mapQ (LinearMap.range (b.hom n))
    (g.hom n) (cokernelMap_mem A a b f g h n)
  comm_d n x := by
    refine Quotient.inductionOn' x fun x ↦ ?_
    exact congrArg (fun y ↦ (LinearMap.range (b.hom (n + 1))).mkQ y) (g.comm_d n x)
  comm_smul p i x a' := by
    refine Quotient.inductionOn' x fun x ↦ ?_
    exact congrArg (fun y ↦ (LinearMap.range (b.hom (p + i))).mkQ y)
      (g.comm_smul p i x a')

/-- The successive cokernels in the good-sub coresolution.  Each successor is a
quotient by an explicit range, rather than a categorical cokernel selected from existence. -/
def syzygy (M : DifferentialGradedModule.{u, v} A) : ℕ → DifferentialGradedModule.{u, v} A
  | 0 => M
  | i + 1 => (Embedding.ofModule A (syzygy M i)).ι.explicitCokernel

/-- The specified good-sub row in degree `i`. -/
def row (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    Embedding A (syzygy A M i) := Embedding.ofModule A (syzygy A M i)

/-- Iterated quotient comparisons, starting with the original arbitrary morphism. -/
def syzygyMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    ∀ i, syzygy A M i ⟶ syzygy A N i
  | 0 => f
  | i + 1 => cokernelMap A (row A M i).ι (row A N i).ι
      (syzygyMap f i) (goodSubMap A (syzygyMap f i))
      (goodSubMap_naturality A (syzygyMap f i))

/-- The comparison in each good-sub row. -/
def rowMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) (i : ℕ) :
    (row A M i).target ⟶ (row A N i).target := goodSubMap A (syzygyMap A f i)

@[simp] theorem syzygyMap_id (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    syzygyMap A (𝟙 M) i = 𝟙 _ := by
  induction i with
  | zero => rfl
  | succ i hi =>
    apply hom_ext
    intro n x
    refine Quotient.inductionOn' x fun x ↦ ?_
    change (LinearMap.range ((row A M i).ι.hom n)).mkQ
      ((goodSubMap A (syzygyMap A (𝟙 M) i)).hom n x) = _
    rw [hi, goodSubMap_id]
    rfl

@[simp] theorem syzygyMap_comp {M N P : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) :
    syzygyMap A (f ≫ g) i = syzygyMap A f i ≫ syzygyMap A g i := by
  induction i with
  | zero => rfl
  | succ i hi =>
    apply hom_ext
    intro n x
    refine Quotient.inductionOn' x fun x ↦ ?_
    change (LinearMap.range ((row A P i).ι.hom n)).mkQ
      ((goodSubMap A (syzygyMap A (f ≫ g) i)).hom n x) = _
    rw [hi, goodSubMap_comp]
    rfl

@[simp] theorem rowMap_id (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    rowMap A (𝟙 M) i = 𝟙 _ := by simp [rowMap, row]

@[simp] theorem rowMap_comp {M N P : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) :
    rowMap A (f ≫ g) i = rowMap A f i ≫ rowMap A g i := by simp [rowMap, row]

/-- The horizontal coresolution map is the cokernel projection followed by the next embedding. -/
def step (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    (row A M i).target ⟶ (row A M (i + 1)).target :=
  (row A M i).ι.explicitCokernelπ ≫ (row A M (i + 1)).ι

/-- The quotient comparison intertwines the horizontal coresolution arrows. -/
theorem rowMap_step {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (i : ℕ) :
    step A M i ≫ rowMap A f (i + 1) = rowMap A f i ≫ step A N i := by
  rw [step, step, Category.assoc, show
    (row A M (i + 1)).ι ≫ rowMap A f (i + 1) =
      syzygyMap A f (i + 1) ≫ (row A N (i + 1)).ι from
        goodSubMap_naturality A (syzygyMap A f (i + 1)), ← Category.assoc]
  rfl

/-- Successive horizontal maps compose to zero. -/
@[reassoc (attr := simp)] theorem step_comp_step (M : DifferentialGradedModule.{u, v} A)
    (i : ℕ) : step A M i ≫ step A M (i + 1) = 0 := by
  simp [step, Category.assoc]

/-- Column `i` contributes internal degree `n-i` to total degree `n`. -/
abbrev column (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :=
  DifferentialGradedModule.shift (row A M i).target (-(i : ℤ))

/-- The graded module of the product totalization, with its vertical differential. -/
abbrev gradedProduct (M : DifferentialGradedModule.{u, v} A) := Product.obj (column A M)

/-- The horizontal differential into a specified coordinate.  At coordinate zero it vanishes;
at coordinate `i+1` it is `f_i` applied to coordinate `i`, with the forced degree transport. -/
def horizontalComponent (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    ∀ i : ℕ, (gradedProduct A M).X n →ₗ[R] (column A M i).X (n + 1)
  | 0 => 0
  | i + 1 =>
    (ModuleCat.castLinearMap
      (congrArg (row A M (i + 1)).target.X (by push_cast; omega :
        n + -(i : ℤ) = n + 1 + -((i + 1 : ℕ) : ℤ)))
      ((step A M i).hom (n + -(i : ℤ)))).comp (LinearMap.proj i)

/-- The product-total differential: vertical `(-1)^i d_i` plus the incoming horizontal map. -/
def totalD (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    (gradedProduct A M).X n →ₗ[R] (gradedProduct A M).X (n + 1) :=
  (gradedProduct A M).d n + LinearMap.pi (horizontalComponent A M n)

/-- Anticommutation of the vertical and horizontal maps, together with `f_i f_{i+1}=0`,
gives the square-zero law for the displayed total differential. -/
theorem totalD_sq (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (gradedProduct A M).X n) : totalD A M (n + 1) (totalD A M n x) = 0 := sorry

/-- The horizontal maps are graded right-linear, so the total differential obeys Leibniz. -/
theorem totalCommD (M : DifferentialGradedModule.{u, v} A) (p i : ℤ)
    (x : (gradedProduct A M).X p) (a : A.X i) :
    totalD A M (p + i) ((gradedProduct A M).smul p i x a) =
      cast (DifferentialGradedModule.dLeftActionTarget p i)
        ((gradedProduct A M).smul (p + 1) i (totalD A M p x) a) +
      (p.negOnePow : R) • cast (DifferentialGradedModule.dRightActionTarget p i)
        ((gradedProduct A M).smul p (i + 1) x (A.d i a)) := sorry

/-- The actual product total DG module, with degree `n` equal to `∏ i, I_i^(n-i)`. -/
def total (M : DifferentialGradedModule.{u, v} A) : DifferentialGradedModule.{u, v} A :=
  { gradedProduct A M with
    d := totalD A M
    d_sq := totalD_sq A M
    comm_d := totalCommD A M }

set_option allowUnsafeReducibility true in
attribute [local reducible] total

/-- The total comparison is the product of the shifted row comparisons. -/
def totalMapLinear {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) (n : ℤ) :
    (total A M).X n →ₗ[R] (total A N).X n :=
  LinearMap.pi fun i ↦
    ((DifferentialGradedModule.shiftMap (rowMap A f i) (-(i : ℤ))).hom n).comp
      (LinearMap.proj i)

/-- The horizontal square and the shifted DG squares give the total DG square. -/
theorem totalMap_comm_d {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N)
    (n : ℤ) (x : (total A M).X n) :
    totalMapLinear A f (n + 1) ((total A M).d n x) =
      (total A N).d n (totalMapLinear A f n x) := sorry

/-- The total comparison respects the action coordinatewise. -/
theorem totalMap_comm_smul {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N)
    (p i : ℤ) (x : (total A M).X p) (a : A.X i) :
    totalMapLinear A f (p + i) ((total A M).smul p i x a) =
      (total A N).smul p i (totalMapLinear A f p x) a := by
  funext j
  exact (DifferentialGradedModule.shiftMap (rowMap A f j) (-(j : ℤ))).comm_smul p i (x j) a

/-- The specified strict map of total resolutions over any DG module map. -/
def totalMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    total A M ⟶ total A N where
  hom := totalMapLinear A f
  comm_d := totalMap_comm_d A f
  comm_smul := totalMap_comm_smul A f

@[simp] theorem totalMap_id (M : DifferentialGradedModule.{u, v} A) :
    totalMap A (𝟙 M) = 𝟙 _ := by
  apply hom_ext
  intro n x
  funext i
  change (rowMap A (𝟙 M) i).hom (n + -(i : ℤ)) (x i) = x i
  rw [rowMap_id]
  rfl

@[simp] theorem totalMap_comp {M N P : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (g : N ⟶ P) :
    totalMap A (f ≫ g) = totalMap A f ≫ totalMap A g := by
  apply hom_ext
  intro n x
  funext i
  change (rowMap A (f ≫ g) i).hom (n + -(i : ℤ)) (x i) = _
  rw [rowMap_comp]
  rfl

/-- The functor of specified product-total resolutions. -/
def totalFunctor : CategoryTheory.Functor (DifferentialGradedModule.{u, v} A)
    (DifferentialGradedModule.{u, v} A) where
  obj := total A
  map := totalMap A
  map_id := totalMap_id A
  map_comp := totalMap_comp A

/-- The zeroth-column embedding, using the explicit zero-shift comparison. -/
def augmentationHead (M : DifferentialGradedModule.{u, v} A) : M ⟶ column A M 0 :=
  (row A M 0).ι ≫ (Shift.zeroApp (row A M 0).target).inv

/-- The augmentation has the given embedding in coordinate zero and zero in every positive
coordinate. -/
def augmentationLinear (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    M.X n →ₗ[R] (total A M).X n :=
  LinearMap.pi fun
    | 0 => (augmentationHead A M).hom n
    | _ + 1 => 0

/-- The augmentation commutes with the total differential, since the first horizontal map
kills the original embedding. -/
theorem augmentation_comm_d (M : DifferentialGradedModule.{u, v} A) (n : ℤ) (x : M.X n) :
    augmentationLinear A M (n + 1) (M.d n x) =
      (total A M).d n (augmentationLinear A M n x) := by
  funext j
  cases j with
  | zero =>
    change (augmentationHead A M).hom (n + 1) (M.d n x) =
      (column A M 0).d n ((augmentationHead A M).hom n x) + 0
    rw [add_zero]
    exact (augmentationHead A M).comm_d n x
  | succ j =>
    change 0 = (column A M (j + 1)).d n 0 +
      horizontalComponent A M n (j + 1) (augmentationLinear A M n x)
    rw [map_zero, zero_add]
    cases j with
    | zero =>
      have hz : (step A M 0).hom n ((row A M 0).ι.hom n x) = 0 :=
        congrArg (fun f : syzygy A M 0 ⟶ (row A M 1).target ↦ f.hom n x)
          (show (row A M 0).ι ≫ step A M 0 = 0 by simp [step])
      change 0 = ModuleCat.castLinearMap _ ((step A M 0).hom (n + 0))
        ((Shift.zeroApp (row A M 0).target).inv.hom n ((row A M 0).ι.hom n x))
      simp only [Shift.zeroApp_inv_hom, resolutionCast_apply, LinearMap.id_apply]
      rw [DegreewiseSubmodule.map_cast (fun k ↦ (step A M 0).hom k)
        (add_zero n).symm ((row A M 0).ι.hom n x), hz]
      rw [resolutionCast_zero (congrArg (row A M 1).target.X (add_zero n).symm)]
      rw [resolutionCast_zero (congrArg (row A M 1).target.X
        (by push_cast; omega : n + 0 = n + 1 + -((0 + 1 : ℕ) : ℤ))) ]
    | succ j =>
      change 0 = (ModuleCat.castLinearMap _ ((step A M (j + 1)).hom _)) 0
      rw [map_zero]

/-- The coordinate-zero augmentation preserves the right action. -/
theorem augmentation_comm_smul (M : DifferentialGradedModule.{u, v} A) (p i : ℤ)
    (x : M.X p) (a : A.X i) :
    augmentationLinear A M (p + i) (M.smul p i x a) =
      (total A M).smul p i (augmentationLinear A M p x) a := by
  funext j
  cases j with
  | zero => exact (augmentationHead A M).comm_smul p i x a
  | succ j =>
    change 0 = (column A M (j + 1)).smul p i 0 a
    rw [map_zero, LinearMap.zero_apply]

/-- The specified DG augmentation of the product totalization. -/
def augmentation (M : DifferentialGradedModule.{u, v} A) : M ⟶ total A M where
  hom := augmentationLinear A M
  comm_d := augmentation_comm_d A M
  comm_smul := augmentation_comm_smul A M

/-- The total comparison lies over the original arbitrary DG morphism. -/
theorem augmentation_naturality {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    augmentation A M ≫ totalMap A f = f ≫ augmentation A N := by
  have hhead : augmentationHead A M ≫
      DifferentialGradedModule.shiftMap (rowMap A f 0) 0 = f ≫ augmentationHead A N := by
    change ((Embedding.ofModule A M).ι ≫ (Shift.zeroApp _).inv) ≫
      DifferentialGradedModule.shiftMap (goodSubMap A f) 0 = _
    have hz := (Shift.zero A).inv.naturality (goodSubMap A f)
    change goodSubMap A f ≫ (Shift.zeroApp _).inv =
      (Shift.zeroApp _).inv ≫ DifferentialGradedModule.shiftMap (goodSubMap A f) 0 at hz
    rw [Category.assoc, ← hz, ← Category.assoc, goodSubMap_naturality, Category.assoc]
    rfl
  apply hom_ext
  intro n x
  funext i
  cases i with
  | zero =>
    exact congrArg (fun k : M ⟶ column A N 0 ↦ k.hom n x) hhead
  | succ i =>
    change (DifferentialGradedModule.shiftMap (rowMap A f (i + 1))
      (-((i + 1 : ℕ) : ℤ))).hom n 0 = 0
    exact map_zero _

/-- The augmentations form a natural transformation to the specified resolution functor. -/
def augmentationNatTrans : 𝟭 (DifferentialGradedModule.{u, v} A) ⟶ totalFunctor A where
  app := augmentation A
  naturality _ _ f := (augmentation_naturality A f).symm

/-- The decreasing tail filtration.  At stage `2i` the first `i` coordinates vanish;
at stage `2i+1` the `i`th coordinate is additionally in `ker(I_i → I_i'') = I_i'`.
This corrects the indexing slip in the final paragraph of the source proof. -/
def tailSubmodule (M : DifferentialGradedModule.{u, v} A) (k : ℕ) (n : ℤ) :
    Submodule R ((total A M).X n) where
  carrier x := ∀ j : ℕ,
    (2 * j < k → (row A M j).sequence.g.hom (n + -(j : ℤ)) (x j) = 0) ∧
    (2 * j + 1 < k → x j = 0)
  zero_mem' := by
    intro j
    constructor
    · intro _
      exact map_zero _
    · intro _
      rfl
  add_mem' := by
    intro x y hx hy j
    constructor
    · intro h
      simp only [Pi.add_apply, map_add, (hx j).1 h, (hy j).1 h, add_zero]
    · intro h
      simp only [Pi.add_apply, (hx j).2 h, (hy j).2 h, add_zero]
  smul_mem' := by
    intro r x hx j
    constructor
    · intro h
      simp only [Pi.smul_apply, map_smul, (hx j).1 h, smul_zero]
    · intro h
      simp only [Pi.smul_apply, (hx j).2 h, smul_zero]

/-- Even tails are exactly the products of the columns with index at least `i`. -/
theorem mem_tail_even (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ)
    (x : (total A M).X n) :
    x ∈ tailSubmodule A M (2 * i) n ↔ ∀ j < i, x j = 0 := by
  constructor
  · intro hx j hj
    exact (hx j).2 (by omega)
  · intro hx j
    constructor
    · intro h
      rw [hx j (by omega), map_zero]
    · intro h
      exact hx j (by omega)

/-- Odd tails retain the `I_i'` factor in the current column. -/
theorem mem_tail_odd (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ)
    (x : (total A M).X n) :
    x ∈ tailSubmodule A M (2 * i + 1) n ↔
      (∀ j < i, x j = 0) ∧
        (row A M i).sequence.g.hom (n + -(i : ℤ)) (x i) = 0 := by
  constructor
  · intro hx
    exact ⟨fun j hj ↦ (hx j).2 (by omega), (hx i).1 (by omega)⟩
  · rintro ⟨hx, hi⟩ j
    constructor
    · intro h
      by_cases hj : j = i
      · subst j
        exact hi
      · rw [hx j (by omega), map_zero]
    · intro h
      exact hx j (by omega)

/-- The tails decrease as the stage increases. -/
theorem tail_antitone (M : DifferentialGradedModule.{u, v} A) {k l : ℕ} (h : k ≤ l)
    (n : ℤ) : tailSubmodule A M l n ≤ tailSubmodule A M k n := by
  intro x hx j
  exact ⟨fun hj ↦ (hx j).1 (lt_of_lt_of_le hj h),
    fun hj ↦ (hx j).2 (lt_of_lt_of_le hj h)⟩

/-- The incoming horizontal coordinate vanishes on every tail for which the current
coordinate is constrained: its predecessor has already vanished. -/
theorem horizontal_tail_zero (M : DifferentialGradedModule.{u, v} A) (k : ℕ) (n : ℤ)
    (x : (total A M).X n) (hx : x ∈ tailSubmodule A M k n)
    (j : ℕ) (hj : 2 * j < k) : horizontalComponent A M n j x = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    change (ModuleCat.castLinearMap _ ((step A M j).hom (n + -(j : ℤ)))) (x j) = 0
    rw [(hx j).2 (by omega), map_zero]

/-- The total differential preserves the even and odd tails.  The incoming horizontal
coordinate comes from an already vanishing earlier column. -/
theorem tail_d_mem (M : DifferentialGradedModule.{u, v} A) (k : ℕ) (n : ℤ)
    (x : (total A M).X n) (hx : x ∈ tailSubmodule A M k n) :
    (total A M).d n x ∈ tailSubmodule A M k (n + 1) := by
  intro j
  constructor
  · intro hj
    change (row A M j).sequence.g.hom (n + 1 + -(j : ℤ))
      ((column A M j).d n (x j) + horizontalComponent A M n j x) = 0
    rw [horizontal_tail_zero A M k n x hx j hj, add_zero]
    have h := (DifferentialGradedModule.shiftMap (row A M j).sequence.g (-(j : ℤ))).comm_d n (x j)
    change (row A M j).sequence.g.hom (n + 1 + -(j : ℤ))
      ((column A M j).d n (x j)) = _ at h
    rw [show (row A M j).sequence.g.hom (n + -(j : ℤ)) (x j) = 0 from (hx j).1 hj,
      map_zero] at h
    exact h
  · intro hj
    change (column A M j).d n (x j) + horizontalComponent A M n j x = 0
    rw [horizontal_tail_zero A M k n x hx j (by omega), (hx j).2 hj, map_zero, zero_add]

/-- Each tail is stable under the homogeneous right action. -/
theorem tail_smul_mem (M : DifferentialGradedModule.{u, v} A) (k : ℕ) (p i : ℤ)
    (x : (total A M).X p) (hx : x ∈ tailSubmodule A M k p) (a : A.X i) :
    (total A M).smul p i x a ∈ tailSubmodule A M k (p + i) := by
  intro j
  constructor
  · intro hj
    change (row A M j).sequence.g.hom (p + i + -(j : ℤ))
      ((column A M j).smul p i (x j) a) = 0
    have h := (DifferentialGradedModule.shiftMap (row A M j).sequence.g (-(j : ℤ))).comm_smul p i (x j) a
    change (row A M j).sequence.g.hom (p + i + -(j : ℤ))
      ((column A M j).smul p i (x j) a) = _ at h
    rw [show (row A M j).sequence.g.hom (p + -(j : ℤ)) (x j) = 0 from (hx j).1 hj,
      map_zero, LinearMap.zero_apply] at h
    exact h
  · intro hj
    change (column A M j).smul p i (x j) a = 0
    rw [(hx j).2 hj, map_zero, LinearMap.zero_apply]

/-- The actual stable tail submodules used for the finite quotients. -/
def tail (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    DegreewiseSubmodule (total A M) where
  obj := tailSubmodule A M k
  d_mem := tail_d_mem A M k
  smul_mem := tail_smul_mem A M k

/-- Finite prefixes are the explicit degreewise quotients by the specified tails. -/
def prefixObj (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    DifferentialGradedModule.{u, v} A := (tail A M k).quotient

/-- Prefix truncation is induced by the inclusion of the respective tails. -/
def prefixMap (M : DifferentialGradedModule.{u, v} A) {k l : ℕ} (h : k ≤ l) :
    prefixObj A M l ⟶ prefixObj A M k :=
  (tail A M l).map (tail A M k) (tail_antitone A M h)

set_option allowUnsafeReducibility true in
attribute [local reducible] prefixObj prefixMap

/-- The actual inverse system of finite prefixes. -/
def prefixTower (M : DifferentialGradedModule.{u, v} A) :
    SequentialInverseSystem (DifferentialGradedModule.{u, v} A) where
  obj k := prefixObj A M k.unop
  map f := prefixMap A M (leOfHom f.unop)
  map_id k := by
    apply hom_ext
    intro n x
    refine Quotient.inductionOn' x fun x ↦ ?_
    rfl
  map_comp f g := by
    apply hom_ext
    intro n x
    refine Quotient.inductionOn' x fun x ↦ ?_
    rfl

/-- The quotient projections form the cone from the full totalization. -/
def prefixCone (M : DifferentialGradedModule.{u, v} A) : Cone (prefixTower A M) where
  pt := total A M
  π :=
    { app k := (tail A M k.unop).π
      naturality := by
        intro k l f
        apply hom_ext
        intro n x
        rfl }

/-- The `j`th coordinate can be recovered from prefixObj `2j+2` without choosing a quotient
representative: the tail is contained in the kernel of that coordinate projection. -/
def prefixCoordinate (M : DifferentialGradedModule.{u, v} A) (n : ℤ) (j : ℕ) :
    (prefixObj A M (2 * j + 2)).X n →ₗ[R] (column A M j).X n :=
  (tailSubmodule A M (2 * j + 2) n).liftQ (LinearMap.proj j)
    (by intro x hx; exact (hx j).2 (by omega))

/-- The lift of a compatible cone assembles its recovered coordinates, one finite prefixObj
per coordinate.  It uses no selected inverse or selected limit object. -/
def prefixLiftLinear (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (n : ℤ) : s.pt.X n →ₗ[R] (total A M).X n :=
  LinearMap.pi fun j ↦ (prefixCoordinate A M n j).comp
    ((s.π.app (op (2 * j + 2))).hom n)

/-- A coordinate recovered from a compatible cone agrees with that coordinate in every
longer prefix.  This is the computation rule used for the limit lift. -/
theorem prefixLift_coordinate (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (n : ℤ) (x : s.pt.X n) (k j : ℕ)
    (h : 2 * j + 2 ≤ k) (y : (total A M).X n)
    (hy : (s.π.app (op k)).hom n x = (tail A M k).π.hom n y) :
    prefixLiftLinear A M s n x j = y j := by
  have hc := s.w (homOfLE h).op
  have he := congrArg (fun f : s.pt ⟶ prefixObj A M (2 * j + 2) ↦
    prefixCoordinate A M n j (f.hom n x)) hc
  change prefixCoordinate A M n j
    ((prefixMap A M h).hom n ((s.π.app (op k)).hom n x)) =
      prefixLiftLinear A M s n x j at he
  rw [hy] at he
  exact he.symm

/-- Compatibility of the cone with adjacent prefixes makes its coordinate lift a chain map. -/
theorem prefixLift_comm_d (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (n : ℤ) (x : s.pt.X n) :
    prefixLiftLinear A M s (n + 1) (s.pt.d n x) =
      (total A M).d n (prefixLiftLinear A M s n x) := by
  funext j
  obtain ⟨y, hy⟩ := Quotient.exists_rep ((s.π.app (op (2 * j + 2))).hom n x)
  have hy' : (s.π.app (op (2 * j + 2))).hom n x =
      (tail A M (2 * j + 2)).π.hom n y := hy.symm
  have hd : (s.π.app (op (2 * j + 2))).hom (n + 1) (s.pt.d n x) =
      (tail A M (2 * j + 2)).π.hom (n + 1) ((total A M).d n y) := by
    let q : s.pt ⟶ prefixObj A M (2 * j + 2) := s.π.app (op (2 * j + 2))
    have hyq : q.hom n x = (tail A M (2 * j + 2)).π.hom n y := hy'
    change q.hom (n + 1) (s.pt.d n x) = _
    rw [q.comm_d, hyq]
    exact ((tail A M (2 * j + 2)).π.comm_d n y).symm
  rw [prefixLift_coordinate A M s (n + 1) (s.pt.d n x) (2 * j + 2) j le_rfl _ hd]
  change (column A M j).d n (y j) + horizontalComponent A M n j y =
    (column A M j).d n (prefixLiftLinear A M s n x j) +
      horizontalComponent A M n j (prefixLiftLinear A M s n x)
  rw [prefixLift_coordinate A M s n x (2 * j + 2) j le_rfl y hy']
  congr 1
  cases j with
  | zero => rfl
  | succ j =>
    change _ = (ModuleCat.castLinearMap _ ((step A M j).hom _))
      (prefixLiftLinear A M s n x j)
    rw [prefixLift_coordinate A M s n x (2 * (j + 1) + 2) j (by omega) y hy']
    rfl

/-- The recovered coordinate preserves the action of every homogeneous algebra element. -/
theorem prefixCoordinate_smul (M : DifferentialGradedModule.{u, v} A) (j : ℕ) (p i : ℤ)
    (x : (prefixObj A M (2 * j + 2)).X p) (a : A.X i) :
    prefixCoordinate A M (p + i) j ((prefixObj A M (2 * j + 2)).smul p i x a) =
      (column A M j).smul p i (prefixCoordinate A M p j x) a := by
  refine Quotient.inductionOn' x fun x ↦ ?_
  rfl

/-- The coordinate lift preserves the right action. -/
theorem prefixLift_comm_smul (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (p i : ℤ) (x : s.pt.X p) (a : A.X i) :
    prefixLiftLinear A M s (p + i) (s.pt.smul p i x a) =
      (total A M).smul p i (prefixLiftLinear A M s p x) a := by
  funext j
  change prefixCoordinate A M (p + i) j
    ((s.π.app (op (2 * j + 2))).hom (p + i) (s.pt.smul p i x a)) = _
  exact (congrArg (prefixCoordinate A M (p + i) j)
    ((s.π.app (op (2 * j + 2))).comm_smul p i x a)).trans
      (prefixCoordinate_smul A M j p i _ a)

/-- The concrete DG lift used by the limit witness. -/
def prefixLift (M : DifferentialGradedModule.{u, v} A) (s : Cone (prefixTower A M)) :
    s.pt ⟶ total A M where
  hom := prefixLiftLinear A M s
  comm_d := prefixLift_comm_d A M s
  comm_smul := prefixLift_comm_smul A M s

/-- The displayed lift recovers each prefixObj of the compatible cone. -/
theorem prefixLift_fac (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (k : ℕᵒᵖ) :
    prefixLift A M s ≫ (prefixCone A M).π.app k = s.π.app k := by
  apply hom_ext
  intro n x
  let l := 2 * k.unop + 2
  obtain ⟨y, hy⟩ := Quotient.exists_rep ((s.π.app (op l)).hom n x)
  have hy' : (s.π.app (op l)).hom n x = (tail A M l).π.hom n y := hy.symm
  have hkl : k.unop ≤ l := by dsimp [l]; omega
  have hc := s.w (homOfLE hkl).op
  have he := congrArg (fun f : s.pt ⟶ prefixObj A M k.unop ↦ f.hom n x) hc
  change (prefixMap A M hkl).hom n ((s.π.app (op l)).hom n x) =
    (s.π.app k).hom n x at he
  rw [hy'] at he
  let q : s.pt ⟶ prefixObj A M k.unop := s.π.app k
  have heq : (prefixMap A M hkl).hom n ((tail A M l).π.hom n y) = q.hom n x := he
  change (tail A M k.unop).π.hom n (prefixLiftLinear A M s n x) = q.hom n x
  rw [← heq]
  change (Submodule.Quotient.mk (prefixLiftLinear A M s n x) :
    (total A M).X n ⧸ tailSubmodule A M k.unop n) = Submodule.Quotient.mk y
  apply (Submodule.Quotient.eq _).2
  intro j
  constructor
  · intro hj
    have hj' : 2 * j + 2 ≤ l := by dsimp [l]; omega
    change (row A M j).sequence.g.hom _ (prefixLiftLinear A M s n x j - y j) = 0
    rw [prefixLift_coordinate A M s n x l j hj' y hy', sub_self, map_zero]
  · intro hj
    change prefixLiftLinear A M s n x j - y j = 0
    rw [prefixLift_coordinate A M s n x l j (by dsimp [l]; omega) y hy', sub_self]

/-- A morphism to the totalization is determined by all its finite prefixes. -/
theorem prefixLift_unique (M : DifferentialGradedModule.{u, v} A)
    (s : Cone (prefixTower A M)) (f : s.pt ⟶ total A M)
    (hf : ∀ k, f ≫ (prefixCone A M).π.app k = s.π.app k) :
    f = prefixLift A M s := by
  apply hom_ext
  intro n x
  funext j
  exact congrArg (fun g : s.pt ⟶ prefixObj A M (2 * j + 2) ↦
    prefixCoordinate A M n j (g.hom n x))
    (hf (op (2 * j + 2)))

/-- The actual limiting cone, including its explicit `lift` data. -/
def prefixIsLimit (M : DifferentialGradedModule.{u, v} A) : IsLimit (prefixCone A M) where
  lift := prefixLift A M
  fac := prefixLift_fac A M
  uniq := prefixLift_unique A M

/-- The successive kernel is a degreewise subtype, not a kernel object chosen from an
unproved limits instance. -/
def prefixPiece (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    DifferentialGradedModule.{u, v} A :=
  (prefixMap A M (Nat.le_succ k)).explicitKernel

/-- The concrete inclusion of each successive kernel. -/
def prefixPieceι (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    prefixPiece A M k ⟶ prefixObj A M (k + 1) :=
  (prefixMap A M (Nat.le_succ k)).explicitKernelι

set_option allowUnsafeReducibility true in
attribute [local reducible] prefixPiece prefixPieceι

/-- The canonical map from the left term of a good-sub row to the kernel of its right map. -/
def leftKernelComparison {N : DifferentialGradedModule.{u, v} A} (E : Embedding A N) :
    E.sequence.X₁ ⟶ E.sequence.g.explicitKernel :=
  E.sequence.f.explicitKernelLift E.sequence.g E.sequence.zero

/-- Exactness of a good-sub row makes its specified left-kernel comparison invertible.
Only the inverse of this fixed morphism is used below. -/
theorem leftKernelComparison_isIso {N : DifferentialGradedModule.{u, v} A}
    (E : Embedding A N) : IsIso (leftKernelComparison A E) := by
  let e := E.admissible.shortExact.fIsKernel.conePointUniqueUpToIso
    (Hom.explicitKernelIsLimit E.sequence.g)
  have he : e.hom = leftKernelComparison A E := by
    apply Fork.IsLimit.hom_ext (Hom.explicitKernelIsLimit E.sequence.g)
    change e.hom ≫ E.sequence.g.explicitKernelι = E.sequence.f
    exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  rw [← he]
  infer_instance

/-- On an odd prefixObj, applying `I_i → I_i''` to the current coordinate descends to the quotient. -/
def evenPieceCoordinate (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ) :
    (prefixObj A M (2 * i + 1)).X n →ₗ[R] (row A M i).sequence.X₃.X (n + -(i : ℤ)) :=
  (tailSubmodule A M (2 * i + 1) n).liftQ
    (((row A M i).sequence.g.hom (n + -(i : ℤ))).comp (LinearMap.proj i))
    (by intro x hx; exact (hx i).1 (by omega))

/-- An element killed by the odd truncation has its current coordinate in the left term's
kernel presentation. -/
theorem oddPieceCoordinate_mem (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ)
    (x : (prefixPiece A M (2 * i + 1)).X n) :
    (prefixCoordinate A M n i x.val) ∈
      LinearMap.ker ((row A M i).sequence.g.hom (n + -(i : ℤ))) := by
  have h : ∀ y : (prefixObj A M (2 * i + 2)).X n,
      (prefixMap A M (Nat.le_succ (2 * i + 1))).hom n y = 0 →
      (row A M i).sequence.g.hom (n + -(i : ℤ)) (prefixCoordinate A M n i y) = 0 := by
    intro y
    refine Quotient.inductionOn' y fun z hz ↦ ?_
    change (Submodule.Quotient.mk z :
      (total A M).X n ⧸ tailSubmodule A M (2 * i + 1) n) = 0 at hz
    have hz' := (Submodule.Quotient.mk_eq_zero _).1 hz
    exact (hz' i).1 (by omega)
  exact h x.val x.property

/-- Recover the left coordinate using the unique inverse of the specified left-kernel map. -/
def oddPieceCoordinate (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ) :
    (prefixPiece A M (2 * i + 1)).X n →ₗ[R] (row A M i).sequence.X₁.X (n + -(i : ℤ)) := by
  letI := leftKernelComparison_isIso A (row A M i)
  let c : (prefixPiece A M (2 * i + 1)).X n →ₗ[R]
      (row A M i).target.X (n + -(i : ℤ)) :=
    (prefixCoordinate A M n i).comp
      (LinearMap.ker ((prefixMap A M (Nat.le_succ (2 * i + 1))).hom n)).subtype
  let c' : (prefixPiece A M (2 * i + 1)).X n →ₗ[R]
      (row A M i).sequence.g.explicitKernel.X (n + -(i : ℤ)) :=
    c.codRestrict _ (oddPieceCoordinate_mem A M i n)
  exact ((inv (leftKernelComparison A (row A M i))).hom (n + -(i : ℤ))).comp c'

/-- The shifted dual factors of the even successive piece. -/
def evenPieceFactor (M : DifferentialGradedModule.{u, v} A) (i : ℕ)
    (j : (row A M i).rightPiece.index) : DifferentialGradedModule.{u, v} A :=
  DifferentialGradedModule.shift A.dualRegularModule
    ((row A M i).rightPiece.degree j - (i : ℤ))

/-- The shifted dual factors of the odd successive piece. -/
def oddPieceFactor (M : DifferentialGradedModule.{u, v} A) (i : ℕ)
    (j : (row A M i).leftPiece.index) : DifferentialGradedModule.{u, v} A :=
  DifferentialGradedModule.shift A.dualRegularModule
    ((row A M i).leftPiece.degree j - (i : ℤ))

/-- The even-piece comparison is the specified quotient coordinate followed by the original
right-piece projections, with the forced shift reindexing. -/
def evenPieceLinear (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ) :
    (prefixPiece A M (2 * i)).X n →ₗ[R] (Product.obj (evenPieceFactor A M i)).X n :=
  LinearMap.pi fun j ↦ ModuleCat.castLinearMap
    (congrArg A.dualRegularModule.X (by omega :
      n + -(i : ℤ) + (row A M i).rightPiece.degree j =
        n + ((row A M i).rightPiece.degree j - (i : ℤ))))
    ((((row A M i).rightPiece.π j).hom (n + -(i : ℤ))).comp
      ((evenPieceCoordinate A M i n).comp
        (LinearMap.ker ((prefixMap A M (Nat.le_succ (2 * i))).hom n)).subtype))

/-- The odd-piece comparison uses the recovered left coordinate and the original left-piece
projections, with the forced shift reindexing. -/
def oddPieceLinear (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ) :
    (prefixPiece A M (2 * i + 1)).X n →ₗ[R] (Product.obj (oddPieceFactor A M i)).X n :=
  LinearMap.pi fun j ↦ ModuleCat.castLinearMap
    (congrArg A.dualRegularModule.X (by omega :
      n + -(i : ℤ) + (row A M i).leftPiece.degree j =
        n + ((row A M i).leftPiece.degree j - (i : ℤ))))
    ((((row A M i).leftPiece.π j).hom (n + -(i : ℤ))).comp (oddPieceCoordinate A M i n))

/-- The even-piece coordinate map respects differentials. -/
theorem evenPiece_comm_d (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ)
    (x : (prefixPiece A M (2 * i)).X n) :
    evenPieceLinear A M i (n + 1) ((prefixPiece A M (2 * i)).d n x) =
      (Product.obj (evenPieceFactor A M i)).d n (evenPieceLinear A M i n x) := sorry

/-- The even-piece coordinate map respects the action. -/
theorem evenPiece_comm_smul (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (p q : ℤ)
    (x : (prefixPiece A M (2 * i)).X p) (a : A.X q) :
    evenPieceLinear A M i (p + q) ((prefixPiece A M (2 * i)).smul p q x a) =
      (Product.obj (evenPieceFactor A M i)).smul p q (evenPieceLinear A M i p x) a := sorry

/-- The odd-piece coordinate map respects differentials. -/
theorem oddPiece_comm_d (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (n : ℤ)
    (x : (prefixPiece A M (2 * i + 1)).X n) :
    oddPieceLinear A M i (n + 1) ((prefixPiece A M (2 * i + 1)).d n x) =
      (Product.obj (oddPieceFactor A M i)).d n (oddPieceLinear A M i n x) := sorry

/-- The odd-piece coordinate map respects the action. -/
theorem oddPiece_comm_smul (M : DifferentialGradedModule.{u, v} A) (i : ℕ) (p q : ℤ)
    (x : (prefixPiece A M (2 * i + 1)).X p) (a : A.X q) :
    oddPieceLinear A M i (p + q) ((prefixPiece A M (2 * i + 1)).smul p q x a) =
      (Product.obj (oddPieceFactor A M i)).smul p q (oddPieceLinear A M i p x) a := sorry

/-- The specified even-piece comparison morphism. -/
def evenPieceComparison (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    prefixPiece A M (2 * i) ⟶ Product.obj (evenPieceFactor A M i) where
  hom := evenPieceLinear A M i
  comm_d := evenPiece_comm_d A M i
  comm_smul := evenPiece_comm_smul A M i

/-- The specified odd-piece comparison morphism. -/
def oddPieceComparison (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    prefixPiece A M (2 * i + 1) ⟶ Product.obj (oddPieceFactor A M i) where
  hom := oddPieceLinear A M i
  comm_d := oddPiece_comm_d A M i
  comm_smul := oddPiece_comm_smul A M i

/-- The canonical even-piece comparison is invertible. -/
theorem evenPieceComparison_isIso (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    IsIso (evenPieceComparison A M i) := sorry

/-- The canonical odd-piece comparison is invertible. -/
theorem oddPieceComparison_isIso (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    IsIso (oddPieceComparison A M i) := sorry

/-- The actual product presentation of every even successive kernel. -/
def evenPieceData (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    Piece A (prefixPiece A M (2 * i)) := by
  letI := evenPieceComparison_isIso A M i
  exact
    { index := (row A M i).rightPiece.index
      degree := fun j ↦ (row A M i).rightPiece.degree j - (i : ℤ)
      iso := asIso (evenPieceComparison A M i) ≪≫ (Product.iso (evenPieceFactor A M i)).symm }

/-- The actual product presentation of every odd successive kernel. -/
def oddPieceData (M : DifferentialGradedModule.{u, v} A) (i : ℕ) :
    Piece A (prefixPiece A M (2 * i + 1)) := by
  letI := oddPieceComparison_isIso A M i
  exact
    { index := (row A M i).leftPiece.index
      degree := fun j ↦ (row A M i).leftPiece.degree j - (i : ℤ)
      iso := asIso (oddPieceComparison A M i) ≪≫ (Product.iso (oddPieceFactor A M i)).symm }

/-- Parity selects the specified even or odd product presentation; the index is computed as
`k/2`, not selected from an existential parity decomposition. -/
def prefixPieceData (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    Piece A (prefixPiece A M k) := by
  by_cases h : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    let P := evenPieceData A M (k / 2)
    exact
      { index := P.index
        degree := P.degree
        iso := eqToIso (congrArg (prefixPiece A M) hk) ≪≫ P.iso }
  · have hk : k = 2 * (k / 2) + 1 := by omega
    let P := oddPieceData A M (k / 2)
    exact
      { index := P.index
        degree := P.degree
        iso := eqToIso (congrArg (prefixPiece A M) hk) ≪≫ P.iso }

/-- Prefix zero is the quotient by the entire total module. -/
theorem prefix_zero (M : DifferentialGradedModule.{u, v} A) : IsZero (prefixObj A M 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply hom_ext
  intro n x
  refine Quotient.inductionOn' x fun x ↦ ?_
  change (Submodule.Quotient.mk x : (total A M).X n ⧸ tailSubmodule A M 0 n) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 (by intro j; constructor <;> omega)

/-- Each explicit kernel inclusion is killed by truncation. -/
theorem prefixPiece_zero (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    prefixPieceι A M k ≫ (prefixTower A M).transitionMap (Nat.le_succ k) = 0 := by
  apply hom_ext
  intro n x
  exact x.property

/-- The degreewise quotient transitions are surjective and the displayed subtype is their
kernel. -/
theorem prefix_shortExact (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    (ShortComplex.mk (prefixPieceι A M k)
      ((prefixTower A M).transitionMap (Nat.le_succ k)) (prefixPiece_zero A M k)).ShortExact := by
  let f := (prefixTower A M).transitionMap (Nat.le_succ k)
  let S := ShortComplex.mk (prefixPieceι A M k) f (prefixPiece_zero A M k)
  have hl : IsLimit (KernelFork.ofι S.f S.zero) := Hom.explicitKernelIsLimit f
  have hm : Mono S.f := mono_of_isLimit_fork hl
  have he : Epi S.g := by
    constructor
    intro Z g h hgh
    apply hom_ext
    intro n x
    refine Quotient.inductionOn' x fun y ↦ ?_
    exact congrArg (fun t : prefixObj A M (k + 1) ⟶ Z ↦
      t.hom n ((tail A M (k + 1)).π.hom n y)) hgh
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hl) hm he

/-- After forgetting the differential, a prefixObj transition is split epic by the good-sub
row's graded splitting. -/
theorem prefix_admissible (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    IsAdmissibleEpi ((prefixTower A M).transitionMap (Nat.le_succ k)) := sorry

/-- The specified Property-I filtration of the actual product totalization. -/
def totalFiltration (M : DifferentialGradedModule.{u, v} A) : Filtration A (total A M) where
  tower := prefixTower A M
  towerZero := prefix_zero A M
  toCone := (prefixCone A M).π
  isLimit := prefixIsLimit A M
  piece := prefixPiece A M
  inclusion := prefixPieceι A M
  zero_comp := prefixPiece_zero A M
  shortExact := prefix_shortExact A M
  admissible := prefix_admissible A M
  pieceProperty k := ⟨prefixPieceData A M k⟩
  pieceData := prefixPieceData A M

/-- The good-sub embeddings are monic on incoming differential cokernels, so the augmentation
of their product totalization is a quasi-isomorphism (Stacks, good right resolution criterion). -/
theorem augmentation_quasiIso (M : DifferentialGradedModule.{u, v} A) :
    quasiIso A ((toK A).map (augmentation A M)) := sorry

/-- The good-sub product-total resolution, with every data field specified. -/
def ofModule (M : DifferentialGradedModule.{u, v} A) : Resolution A M where
  obj := total A M
  ι := augmentation A M
  filtration := totalFiltration A M
  quasiIso_ι := augmentation_quasiIso A M

/-- Lemma 22.21.4 (09KU): every right DG `A`-module admits a property I resolution. -/
@[stacks 09KU]
theorem nonempty (M : DifferentialGradedModule.{u, v} A) :
    Nonempty (Resolution A M) := ⟨ofModule A M⟩

end Resolution

end DifferentialGradedModule.PropertyI
