module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.CellAttachment

/-!
# Private proposal: the actual finite stages of the all-pairs attachment tower

This file constructs the initial augmentation, every successor augmentation, and their
functorial maps. It does not assert that a finite stage is a resolution.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

/-- An actual DG module equipped with its actual augmentation to `M`. -/
structure Augmented (M : DifferentialGradedModule.{u, v} A) where
  obj : DifferentialGradedModule.{u, v} A
  π : obj ⟶ M

/-- A specified commuting square between augmentations. -/
structure AugmentedMap {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (P : Augmented M) (Q : Augmented N) where
  hom : P.obj ⟶ Q.obj
  naturality : hom ≫ Q.π = P.π ≫ f

/-- Start with the actual free module on all cycles. -/
def initialAugmented (M : DifferentialGradedModule.{u, v} A) : Augmented M :=
  ⟨initial M, initialπ M⟩

/-- Adjoin all the specified cycle/image pairs in one step. -/
def next {M : DifferentialGradedModule.{u, v} A} (P : Augmented M) : Augmented M :=
  ⟨attach P.π, attachπ P.π⟩

/-- The all-pairs attachment operation maps commuting squares using both actual maps. -/
def nextMap {M N : DifferentialGradedModule.{u, v} A} {f : M ⟶ N}
    {P : Augmented M} {Q : Augmented N} (g : AugmentedMap f P Q) :
    AugmentedMap f (next P) (next Q) where
  hom := attachMap g.hom f g.naturality
  naturality := attachMap_naturality g.hom f g.naturality

/-- Every finite stage is a recursively specified DG module with a specified augmentation. -/
def stage (M : DifferentialGradedModule.{u, v} A) : ℕ → Augmented M
  | 0 => initialAugmented M
  | n + 1 => next (stage M n)

/-- Consecutive stages are connected by the literal first-coordinate inclusion. -/
def step (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    (stage M n).obj ⟶ (stage M (n + 1)).obj :=
  inclusion (stage M n).π

/-- Each stage comparison is recursively obtained from the actual map on cycle/pair labels. -/
def stageMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    ∀ n, AugmentedMap f (stage M n) (stage N n)
  | 0 => ⟨initialMap f, initialMap_naturality f⟩
  | n + 1 => nextMap (stageMap f n)

/-- The functor sending a target to a specified finite stage. -/
def stageFunctor (A : CochainDGAlgebra.{u, v} R) (n : ℕ) :
    DifferentialGradedModule.{u, v} A ⥤ DifferentialGradedModule.{u, v} A where
  obj M := (stage M n).obj
  map f := (stageMap f n).hom
  map_id := by
    intro M
    induction n with
    | zero => exact initialMap_id M
    | succ n ih =>
      change attachMap (stageMap (𝟙 M) n).hom (𝟙 M) (stageMap (𝟙 M) n).naturality = 𝟙 _
      simp only [ih, attachMap_id]
  map_comp := by
    intro L M N f g
    induction n with
    | zero => exact initialMap_comp f g
    | succ n ih =>
      change attachMap (stageMap (f ≫ g) n).hom (f ≫ g) (stageMap (f ≫ g) n).naturality =
        attachMap (stageMap f n).hom f (stageMap f n).naturality ≫
          attachMap (stageMap g n).hom g (stageMap g n).naturality
      simp only [ih]
      exact attachMap_comp (stageMap f n).hom f (stageMap f n).naturality
        (stageMap g n).hom g (stageMap g n).naturality (by
          rw [Category.assoc, (stageMap g n).naturality, ← Category.assoc,
            (stageMap f n).naturality, Category.assoc])

/-- The actual augmentation is natural at every finite stage. -/
def stageAugmentation (A : CochainDGAlgebra.{u, v} R) (n : ℕ) :
    stageFunctor A n ⟶ 𝟭 (DifferentialGradedModule.{u, v} A) where
  app M := (stage M n).π
  naturality _ _ f := (stageMap f n).naturality

/-- The tower's transition inclusions commute with augmentation. -/
theorem step_π (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    step M n ≫ (stage M (n + 1)).π = (stage M n).π :=
  inclusion_attachπ (stage M n).π

/-- The transition inclusions commute with all induced stage maps. -/
theorem step_naturality {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (n : ℕ) :
    step M n ≫ (stageMap f (n + 1)).hom = (stageMap f n).hom ≫ step N n := by
  apply DifferentialGradedModule.hom_ext
  intro k x
  change ((stageMap f n).hom.hom k x, reindexLinear (fun i : AttachIndex (stage M n).π ↦ i.degree)
      (fun i : AttachIndex (stage N n).π ↦ i.degree) (attachIndexMap (stageMap f n).hom f (stageMap f n).naturality)
      (fun _ ↦ rfl) k 0) =
    ((stageMap f n).hom.hom k x, 0)
  rw [map_zero]

/-- The free piece presented by stage zero has its concrete coproduct isomorphism. -/
def initialPiece (M : DifferentialGradedModule.{u, v} A) : Piece A (stage M 0).obj :=
  freePiece (fun i : CycleIndex M ↦ i.1)

/-- Every successor quotient has its explicitly labelled coproduct presentation. -/
def successorPiece (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    Piece A (newCells (stage M n).π) :=
  freePiece (fun i : AttachIndex (stage M n).π ↦ i.degree)

/-- The literal quotient projection of a successor stage. -/
def stepProjection (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    (stage M (n + 1)).obj ⟶ newCells (stage M n).π :=
  projection (stage M n).π

/-- Inclusion followed by projection is zero. -/
theorem step_projection_zero (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    step M n ≫ stepProjection M n = 0 := by
  apply DifferentialGradedModule.hom_ext
  intro k x
  rfl

/-- The displayed pair of maps is a short exact row. -/
theorem step_shortExact (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    (ShortComplex.mk (step M n) (stepProjection M n) (step_projection_zero M n)).ShortExact := by
  let π := (stage M n).π
  let S := ShortComplex.mk (inclusion π) (projection π) (step_projection_zero M n)
  change S.ShortExact
  have hz {T : DifferentialGradedModule.{u, v} A} (g : T ⟶ attach π)
      (hg : g ≫ projection π = 0) (k : ℤ) (x : T.X k) :
      (g.hom k x).2 = 0 := congrArg (fun f ↦ f.hom k x) hg
  let lift {T : DifferentialGradedModule.{u, v} A} (g : T ⟶ attach π)
      (hg : g ≫ projection π = 0) : T ⟶ (stage M n).obj :=
    { hom := fun k ↦ (LinearMap.fst R _ _).comp (g.hom k)
      comm_d := by
        intro k x
        have hd := congrArg Prod.fst (g.comm_d k x)
        change (g.hom (k + 1) (T.d k x)).1 =
          (stage M n).obj.d k (g.hom k x).1 + boundaryLinear π k (g.hom k x).2 at hd
        rw [hz g hg k x, map_zero, add_zero] at hd
        exact hd
      comm_smul := by
        intro p i x a
        exact congrArg Prod.fst (g.comm_smul p i x a) }
  have hk : IsLimit (KernelFork.ofι S.f S.zero) := by
    apply KernelFork.IsLimit.ofι S.f S.zero lift
    · intro T g hg
      apply DifferentialGradedModule.hom_ext
      intro k x
      exact Prod.ext rfl (hz g hg k x).symm
    · intro T g hg m hm
      apply DifferentialGradedModule.hom_ext
      intro k x
      exact congrArg (fun f ↦ (f.hom k x).1) hm
  have he : Epi S.g := by
    constructor
    intro T g h hgh
    apply DifferentialGradedModule.hom_ext
    intro k x
    exact congrArg (fun f ↦ f.hom k (0, x)) hgh
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hk)
    (mono_of_isLimit_fork hk) he

/-- The splitting is by graded `A`-maps; it needs no field or nonzero-ring assumption. -/
theorem step_admissible (M : DifferentialGradedModule.{u, v} A) (n : ℕ) :
    IsAdmissibleMono (step M n) := by
  apply (isAdmissibleMono_iff_exists_retraction _).2
  refine ⟨{ hom := fun k ↦ LinearMap.fst R _ _, comm_smul := ?_ }, ?_⟩
  · intro p i x a
    rfl
  · apply Graded.hom_ext
    intro k
    rfl

/-- Every actual transition is injective in every degree. -/
theorem step_injective (M : DifferentialGradedModule.{u, v} A) (n : ℕ) (k : ℤ) :
    Function.Injective ((step M n).hom k) := by
  intro x y h
  exact congrArg Prod.fst h

end DifferentialGradedModule.PropertyP.PrivateConstruction
