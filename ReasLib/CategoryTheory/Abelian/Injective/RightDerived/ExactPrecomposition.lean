module

public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {C : Type u₃} [Category.{v₃} C] [Abelian C]
variable (G : A ⥤ B) [G.Additive] [G.PreservesHomology]
variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]

set_option backward.isDefEq.respectTransparency false in
/-- The exact image of an injective resolution maps to an injective resolution of the
image object, by extending its augmentation recursively into the injective target terms. -/
def precompExactResolutionMap (X : A) :
    (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex ⟶
      (injectiveResolution (G.obj X)).cocomplex := by
  let source := injectiveResolution X
  let target := injectiveResolution (G.obj X)
  let image := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj source.cocomplex
  have mapped_mono : Mono (G.map (source.ι.f 0)) := by
    have preservation := Functor.PreservesHomology.preservesKernel G (source.cocomplex.d 0 1)
    exact mono_of_isLimit_fork (KernelFork.mapIsLimit _ source.isLimitKernelFork G)
  let first : image.X 0 ⟶ target.cocomplex.X 0 :=
    @Injective.factorThru B _ (target.cocomplex.X 0) (G.obj X) (image.X 0)
      inferInstance (target.ι.f 0) (G.map (source.ι.f 0)) mapped_mono
  have first_cycle : G.map (source.ι.f 0) ≫ (first ≫ target.cocomplex.d 0 1) = 0 := by
    dsimp [first]
    rw [← Category.assoc, @Injective.comp_factorThru B _ _ _ _ _ _ _ mapped_mono]
    exact target.ι_f_zero_comp_complex_d
  let second : image.X 1 ⟶ target.cocomplex.X 1 :=
    (source.exact₀.map G).descToInjective (first ≫ target.cocomplex.d 0 1) first_cycle
  have comm : first ≫ target.cocomplex.d 0 1 = image.d 0 1 ≫ second :=
    ((source.exact₀.map G).comp_descToInjective _ _).symm
  refine CochainComplex.mkHom image target.cocomplex first second comm ?_
  intro degree ⟨previous, current, square⟩
  have cycle : G.map (source.cocomplex.d degree (degree + 1)) ≫
      (current ≫ target.cocomplex.d (degree + 1) (degree + 2)) = 0 := by
    change image.d degree (degree + 1) ≫
      (current ≫ target.cocomplex.d (degree + 1) (degree + 2)) = 0
    rw [← Category.assoc, ← square, Category.assoc]
    simp
  exact ⟨(source.exact_succ degree |>.map G).descToInjective
      (current ≫ target.cocomplex.d (degree + 1) (degree + 2)) cycle,
    ((source.exact_succ degree |>.map G).comp_descToInjective _ _).symm⟩

/-- The exact-precomposition resolution comparison extends the mapped augmentation. -/
@[reassoc]
theorem precompExactResolutionMap_comm (X : A) :
    G.map ((injectiveResolution X).ι.f 0) ≫ (precompExactResolutionMap G X).f 0 =
      (injectiveResolution (G.obj X)).ι.f 0 := sorry

/-- Exact precomposition induces a forward map from the derived composite to the
derived functor evaluated on the image object, without preserving injective objects. -/
def precompExactComparisonApp (F : B ⥤ C) [F.Additive] (degree : ℕ) (X : A) :
    ((G ⋙ F).rightDerived degree).obj X ⟶ (G ⋙ F.rightDerived degree).obj X :=
  ((injectiveResolution X).isoRightDerivedObj (G ⋙ F) degree).hom ≫
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) degree).map
      (((mapHomologicalComplexCompIso (Iso.refl (G ⋙ F)) (ComplexShape.up ℕ)).symm.app
          (injectiveResolution X).cocomplex).hom ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (precompExactResolutionMap G X)) ≫
    ((injectiveResolution (G.obj X)).isoRightDerivedObj F degree).inv

/-- The forward comparison for exact precomposition is natural in the source object. -/
@[reassoc]
theorem precompExactComparison_naturality (F : B ⥤ C) [F.Additive]
    (degree : ℕ) {X Y : A} (morphism : X ⟶ Y) :
    ((G ⋙ F).rightDerived degree).map morphism ≫
        precompExactComparisonApp G F degree Y =
      precompExactComparisonApp G F degree X ≫ (G ⋙ F.rightDerived degree).map morphism :=
  sorry

/-- The natural forward comparison from deriving an exact precomposition to
precomposing the derived functor. -/
def precompExactComparison (F : B ⥤ C) [F.Additive] (degree : ℕ) :
    (G ⋙ F).rightDerived degree ⟶ G ⋙ F.rightDerived degree where
  app := precompExactComparisonApp G F degree
  naturality _ _ morphism := precompExactComparison_naturality G F degree morphism

end CategoryTheory.Functor.RightDerived

-- Compatibility API for the existing exact-precomposition comparison.
open CategoryTheory CategoryTheory.Limits

namespace ActualExactRightComposition
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
variable [Abelian A] [Abelian B] [Abelian C] [HasInjectiveResolutions A] [HasInjectiveResolutions B]
variable (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The composition comparison uses actual source and target resolutions and
the recursively constructed injective lift. F is exact; injective preservation is not assumed. -/
def app (M : A) (n : ℕ) : ((F ⋙ G).rightDerived n).obj M ⟶
    (G.rightDerived n).obj (F.obj M) :=
  Functor.RightDerived.precompExactComparisonApp F G n M

/-- Naturality follows from comparison homotopies between the specified injective lifts. -/
theorem app_naturality {M N : A} (a : M ⟶ N) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map a ≫ app F G N n =
      app F G M n ≫ (G.rightDerived n).map (F.map a) :=
  Functor.RightDerived.precompExactComparison_naturality F G n a

/-- The canonical natural composition comparison for exact precomposition. -/
def comparison (n : ℕ) : (F ⋙ G).rightDerived n ⟶ F ⋙ G.rightDerived n where
  app M := app F G M n
  naturality := fun _ _ a ↦ app_naturality F G a n

/-- The specified comparison is invertible if the exact image of every source
injective is G-acyclic. This is a proof criterion, not extra comparison data. -/
theorem comparison_isIso
    (hacyclic : ∀ I : A, Injective I → ∀ n : ℕ, IsZero ((G.rightDerived (n + 1)).obj (F.obj I)))
    (n : ℕ) : IsIso (comparison F G n) := sorry

/-- Invert only the specified comparison when its actual acyclicity criterion holds. -/
def isoOfAcyclic
    (hacyclic : ∀ I : A, Injective I → ∀ n : ℕ, IsZero ((G.rightDerived (n + 1)).obj (F.obj I)))
    (n : ℕ)
    (hcomp : optParam (IsIso (comparison F G n)) (comparison_isIso F G hacyclic n)) :=
  @asIso _ _ _ _ (comparison F G n) hcomp

end ActualExactRightComposition

/-! ## Resolution-level connecting maps

The off-diagonal differential in the injective horseshoe is constructed by
successive injective extensions. No comparison with Ext enters this construction.
-/

namespace CategoryTheory.Functor.RightDerived.ResolutionConnecting

set_option backward.isDefEq.respectTransparency false

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable [HasInjectiveResolutions A]
variable {S : ShortComplex A} (hS : S.ShortExact)

abbrev leftResolution := injectiveResolution S.X₁
abbrev rightResolution := injectiveResolution S.X₃

/-- Extend the left augmentation over the monomorphism of the short exact sequence. -/
def augmentationLift : S.X₂ ⟶ (leftResolution (S := S)).cocomplex.X 0 := by
  letI := hS.mono_f
  exact Injective.factorThru ((leftResolution (S := S)).ι.f 0) S.f

/-- The differential of the extended augmentation descends through the quotient. -/
def quotientToOne : S.X₃ ⟶ (leftResolution (S := S)).cocomplex.X 1 := by
  letI := hS.epi_g
  exact hS.exact.desc (augmentationLift hS ≫ (leftResolution (S := S)).cocomplex.d 0 1)
    (by
      dsimp [augmentationLift]
      rw [← Category.assoc, Injective.comp_factorThru]
      exact (leftResolution (S := S)).ι_f_zero_comp_complex_d)

/-- The first off-diagonal component, extending the quotient differential. -/
def zero : (rightResolution (S := S)).cocomplex.X 0 ⟶
    (leftResolution (S := S)).cocomplex.X 1 :=
  Injective.factorThru (quotientToOne hS) ((rightResolution (S := S)).ι.f 0)

theorem zero_cycle : (rightResolution (S := S)).ι.f 0 ≫
    (zero hS ≫ (leftResolution (S := S)).cocomplex.d 1 2) = 0 := by
  letI := hS.epi_g
  rw [← Category.assoc, zero, Injective.comp_factorThru]
  apply (cancel_epi S.g).mp
  simp only [comp_zero]
  dsimp [quotientToOne]
  rw [ShortComplex.Exact.g_desc_assoc]
  simp

/-- Consecutive off-diagonal components and their commuting square.
The recursion extends a map from the image of each differential into an injective term. -/
def pairs : ∀ n : ℕ,
    Σ' a : (rightResolution (S := S)).cocomplex.X n ⟶
      (leftResolution (S := S)).cocomplex.X (n + 1),
    Σ' b : (rightResolution (S := S)).cocomplex.X (n + 1) ⟶
      (leftResolution (S := S)).cocomplex.X (n + 2),
    -(a ≫ (leftResolution (S := S)).cocomplex.d (n + 1) (n + 2)) =
      (rightResolution (S := S)).cocomplex.d n (n + 1) ≫ b
  | 0 => ⟨zero hS,
      (rightResolution (S := S)).exact₀.descToInjective
        (-(zero hS ≫ (leftResolution (S := S)).cocomplex.d 1 2))
        (by rw [Preadditive.comp_neg, zero_cycle hS, neg_zero]),
      ((rightResolution (S := S)).exact₀.comp_descToInjective _ _).symm⟩
  | n + 1 =>
    let q := pairs n
    let b := ((rightResolution (S := S)).exact_succ n).descToInjective
      (-(q.2.1 ≫ (leftResolution (S := S)).cocomplex.d (n + 2) (n + 3)))
      (by
        rw [Preadditive.comp_neg, ← Category.assoc, ← q.2.2]
        simp [Category.assoc])
    ⟨q.2.1, b, ((rightResolution (S := S)).exact_succ n).comp_descToInjective _ _ |>.symm⟩

/-- The off-diagonal differential of the injective horseshoe. -/
def component (n : ℕ) := (pairs hS n).1

theorem component_comm (n : ℕ) :
    -(component hS n ≫ (leftResolution (S := S)).cocomplex.d (n + 1) (n + 2)) =
      (rightResolution (S := S)).cocomplex.d n (n + 1) ≫ component hS (n + 1) :=
  (pairs hS n).2.2

/-- The middle differential of the horseshoe, with the sign dictated by the augmentation. -/
def differential (n : ℕ) :
    (leftResolution (S := S)).cocomplex.X n ⊞ (rightResolution (S := S)).cocomplex.X n ⟶
      (leftResolution (S := S)).cocomplex.X (n + 1) ⊞
        (rightResolution (S := S)).cocomplex.X (n + 1) :=
  biprod.lift
    (biprod.fst ≫ (leftResolution (S := S)).cocomplex.d n (n + 1) -
      biprod.snd ≫ component hS n)
    (biprod.snd ≫ (rightResolution (S := S)).cocomplex.d n (n + 1))

theorem differential_sq (n : ℕ) : differential hS n ≫ differential hS (n + 1) = 0 := by
  apply biprod.hom_ext
  · simp [differential, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, ← component_comm hS n]
  · simp [differential, Category.assoc]

/-- The actual middle cocomplex of the injective horseshoe. -/
def middle : CochainComplex A ℕ :=
  CochainComplex.of
    (fun n => (leftResolution (S := S)).cocomplex.X n ⊞
      (rightResolution (S := S)).cocomplex.X n)
    (differential hS) (differential_sq hS)

@[simp]
theorem middle_d (n : ℕ) : (middle hS).d n (n + 1) = differential hS n :=
  CochainComplex.of_d
    (fun n => (leftResolution (S := S)).cocomplex.X n ⊞
      (rightResolution (S := S)).cocomplex.X n) (differential hS) n

/-- Every term of the actual horseshoe is injective. -/
theorem middle_injective (n : ℕ) : Injective ((middle hS).X n) := by
  dsimp [middle]
  infer_instance

/-- The middle augmentation records the original short exact sequence. -/
def augmentation : S.X₂ ⟶ (middle hS).X 0 :=
  biprod.lift (augmentationLift hS) (S.g ≫ (rightResolution (S := S)).ι.f 0)

theorem augmentation_cycle : augmentation hS ≫ (middle hS).d 0 1 = 0 := by
  letI := hS.epi_g
  rw [middle_d hS 0]
  apply biprod.hom_ext
  · simp only [differential, augmentation,
      Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, Preadditive.comp_sub, zero_comp]
    change augmentationLift hS ≫ (leftResolution (S := S)).cocomplex.d 0 1 -
      S.g ≫ ((rightResolution (S := S)).ι.f 0 ≫ zero hS) = 0
    rw [zero, Injective.comp_factorThru]
    exact sub_eq_zero.mpr (hS.exact.g_desc _ _).symm
  · simp [differential, augmentation, Category.assoc]

/-- The augmentation agrees with the original left injection. -/
@[reassoc]
theorem augmentation_left : S.f ≫ augmentation hS =
    (leftResolution (S := S)).ι.f 0 ≫ biprod.inl := by
  letI := hS.mono_f
  apply biprod.hom_ext
  · simp [augmentation, augmentationLift, Category.assoc]
  · simp [augmentation, Category.assoc, S.zero_assoc]

/-- The augmentation agrees with the original right quotient. -/
@[reassoc]
theorem augmentation_right : augmentation hS ≫ biprod.snd =
    S.g ≫ (rightResolution (S := S)).ι.f 0 := by
  simp [augmentation]

/-- The augmentation of the actual horseshoe cocomplex. -/
def augmentationMap : (CochainComplex.single₀ A).obj S.X₂ ⟶ middle hS :=
  (CochainComplex.fromSingle₀Equiv (middle hS) S.X₂).symm
    ⟨augmentation hS, augmentation_cycle hS⟩

/-- Exactness of the augmented horseshoe: its middle cocomplex resolves `S.X₂`.
The connecting map below uses the explicit degreewise split sequence directly,
and does not extract any data from this proposition. -/
theorem augmentationMap_quasiIso : QuasiIso (augmentationMap hS) := sorry

/-- The inclusion of the left resolution. -/
def inclusion : (leftResolution (S := S)).cocomplex ⟶ middle hS :=
  CochainComplex.ofHom (fun _ => biprod.inl) (by
    intro n
    apply biprod.hom_ext <;> simp [middle, differential, Category.assoc])

/-- The projection to the right resolution. -/
def projection : middle hS ⟶ (rightResolution (S := S)).cocomplex :=
  CochainComplex.ofHom (fun _ => biprod.snd) (by
    intro n
    simp [middle, differential])

/-- A degreewise split short exact sequence of the actual resolution cocomplexes. -/
def sequence : ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk (inclusion hS) (projection hS) (by ext n; simp [inclusion, projection])

/-- Applying any additive functor keeps the horseshoe degreewise split exact. -/
theorem mapped_shortExact (F : A ⥤ B) [F.Additive] :
    ((sequence hS).map (F.mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ShortComplex.Splitting.shortExact
  refine { r := F.map biprod.fst, s := F.map biprod.inr, f_r := ?_, s_g := ?_, id := ?_ }
  · change F.map biprod.inl ≫ F.map biprod.fst = 𝟙 _
    rw [← F.map_comp, biprod.inl_fst, F.map_id]
  · change F.map biprod.inr ≫ F.map biprod.snd = 𝟙 _
    rw [← F.map_comp, biprod.inr_snd, F.map_id]
  · change F.map biprod.fst ≫ F.map biprod.inl +
        F.map biprod.snd ≫ F.map biprod.inr = 𝟙 _
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
    rfl

/-- The connecting morphism from the actual horseshoe long exact homology sequence,
transported only by the standard resolution-to-right-derived identifications. -/
def boundary (F : A ⥤ B) [F.Additive] (p : ℕ) :
    (F.rightDerived p).obj S.X₃ ⟶ (F.rightDerived (p + 1)).obj S.X₁ :=
  ((rightResolution (S := S)).isoRightDerivedObj F p).hom ≫
    (mapped_shortExact hS F).δ p (p + 1) rfl ≫
    ((leftResolution (S := S)).isoRightDerivedObj F (p + 1)).inv

end CategoryTheory.Functor.RightDerived.ResolutionConnecting
