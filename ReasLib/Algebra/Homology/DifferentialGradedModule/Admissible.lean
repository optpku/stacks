module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.CochainHomology
public import ReasLib.CategoryTheory.ShortComplex.Admissible

/-!
# Admissible Differential Graded Module Morphisms

Admissibility for differential graded modules means splitness after forgetting the differential
but retaining the externally graded right action.  This file specializes the generic
functor-relative admissibility API to that faithful forgetful functor and constructs the
connecting DG-module morphism attached to an explicit graded splitting.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- Definition 22.7.1 (1) (09JT): a DG-module morphism is admissibly monic when it has a
retraction which is a morphism of externally graded right `A`-modules. -/
@[stacks 09JT]
abbrev IsAdmissibleMono {K L : DifferentialGradedModule.{u, w} A} (f : K ⟶ L) : Prop :=
  _root_.IsAdmissibleMono (forgetToGraded A) f

/-- Definition 22.7.1 (2) (09JT): a DG-module morphism is admissibly epic when it has a section
which is a morphism of externally graded right `A`-modules. -/
@[stacks 09JT]
abbrev IsAdmissibleEpi {L M : DifferentialGradedModule.{u, w} A} (g : L ⟶ M) : Prop :=
  _root_.IsAdmissibleEpi (forgetToGraded A) g

/-- Definition 22.7.1 (3) (09JT): a short complex of DG-modules is admissibly short exact
relative to the functor which forgets only the differential. -/
@[stacks 09JT]
abbrev IsAdmissibleShortExact
    (S : ShortComplex (DifferentialGradedModule.{u, w} A)) : Prop :=
  _root_.IsAdmissibleShortExact (forgetToGraded A) S

/-- The morphism property of DG-module maps which are split monic after forgetting only the
differential. -/
@[stacks 09JT "admissible monomorphisms as a morphism property"]
def admissibleMonomorphisms (A : CochainDGAlgebra.{u, v} R) :
    MorphismProperty (DifferentialGradedModule.{u, w} A) :=
  fun _ _ f ↦ IsAdmissibleMono f

/-- The morphism property of DG-module maps which are split epic after forgetting only the
differential. -/
@[stacks 09JT "admissible epimorphisms as a morphism property"]
def admissibleEpimorphisms (A : CochainDGAlgebra.{u, v} R) :
    MorphismProperty (DifferentialGradedModule.{u, w} A) :=
  fun _ _ f ↦ IsAdmissibleEpi f

/-- Admissible monomorphisms contain identities and are closed under composition. -/
instance admissibleMonomorphisms.isMultiplicative
    (A : CochainDGAlgebra.{u, v} R) :
    (admissibleMonomorphisms A :
      MorphismProperty (DifferentialGradedModule.{u, w} A)).IsMultiplicative where
  id_mem X := by
    change IsSplitMono ((forgetToGraded A).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  comp_mem f g hf hg := by
    letI : IsSplitMono ((forgetToGraded A).map f) := hf
    letI : IsSplitMono ((forgetToGraded A).map g) := hg
    change IsSplitMono ((forgetToGraded A).map (f ≫ g))
    rw [Functor.map_comp]
    infer_instance

/-- Admissible monomorphisms are invariant under composition with isomorphisms. -/
instance admissibleMonomorphisms.respectsIso
    (A : CochainDGAlgebra.{u, v} R) :
    (admissibleMonomorphisms A :
      MorphismProperty (DifferentialGradedModule.{u, w} A)).RespectsIso := by
  apply MorphismProperty.respectsIso_of_isStableUnderComposition
  intro X Y f hf
  letI : IsIso f := hf
  change IsSplitMono ((forgetToGraded A).map f)
  infer_instance

/-- Admissible epimorphisms contain identities and are closed under composition. -/
instance admissibleEpimorphisms.isMultiplicative
    (A : CochainDGAlgebra.{u, v} R) :
    (admissibleEpimorphisms A :
      MorphismProperty (DifferentialGradedModule.{u, w} A)).IsMultiplicative where
  id_mem X := by
    change IsSplitEpi ((forgetToGraded A).map (𝟙 X))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  comp_mem f g hf hg := by
    letI : IsSplitEpi ((forgetToGraded A).map f) := hf
    letI : IsSplitEpi ((forgetToGraded A).map g) := hg
    change IsSplitEpi ((forgetToGraded A).map (f ≫ g))
    rw [Functor.map_comp]
    infer_instance

/-- Admissible epimorphisms are invariant under composition with isomorphisms. -/
instance admissibleEpimorphisms.respectsIso
    (A : CochainDGAlgebra.{u, v} R) :
    (admissibleEpimorphisms A :
      MorphismProperty (DifferentialGradedModule.{u, w} A)).RespectsIso := by
  apply MorphismProperty.respectsIso_of_isStableUnderComposition
  intro X Y f hf
  letI : IsIso f := hf
  change IsSplitEpi ((forgetToGraded A).map f)
  infer_instance

/-- Admissible monomorphisms are exactly the maps admitting a graded `A`-linear retraction. -/
theorem isAdmissibleMono_iff_exists_retraction
    {K L : DifferentialGradedModule.{u, w} A} (f : K ⟶ L) :
    IsAdmissibleMono f ↔
      ∃ r : Graded.Hom L.toGraded K.toGraded,
        (forgetToGraded A).map f ≫ r = 𝟙 K.toGraded := by
  constructor
  · rintro ⟨⟨r, hr⟩⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨⟨r, hr⟩⟩⟩

/-- Admissible epimorphisms are exactly the maps admitting a graded `A`-linear section. -/
theorem isAdmissibleEpi_iff_exists_section
    {L M : DifferentialGradedModule.{u, w} A} (g : L ⟶ M) :
    IsAdmissibleEpi g ↔
      ∃ s : Graded.Hom M.toGraded L.toGraded,
        s ≫ (forgetToGraded A).map g = 𝟙 M.toGraded := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨⟨⟨s, hs⟩⟩⟩

/-- Lemma 22.19.1 (09K2): a DG-module map is admissibly monic when its underlying graded
`A`-module map is monic and its source is injective among graded `A`-modules. -/
@[stacks 09K2]
theorem isAdmissibleMono_of_mono_of_injective
    {I M : DifferentialGradedModule.{u, w} A} (f : I ⟶ M)
    [Mono ((forgetToGraded A).map f)] [Injective I.toGraded] :
    IsAdmissibleMono f := by
  apply (isAdmissibleMono_iff_exists_retraction f).2
  exact @Injective.factors (Graded.{u, v, w} A) _ I.toGraded
    ‹Injective I.toGraded› I.toGraded M.toGraded
    (𝟙 I.toGraded) ((forgetToGraded A).map f) ‹Mono ((forgetToGraded A).map f)›

/-- Lemma 22.16.1 (09K0): a DG-module map is admissibly epic when its underlying graded
`A`-module map is epic and its target is projective among graded `A`-modules. -/
@[stacks 09K0]
theorem isAdmissibleEpi_of_epi_of_projective
    {M P : DifferentialGradedModule.{u, w} A} (f : M ⟶ P)
    [Epi ((forgetToGraded A).map f)] [Projective P.toGraded] :
    IsAdmissibleEpi f := by
  apply (isAdmissibleEpi_iff_exists_section f).2
  exact @Projective.factors (Graded.{u, v, w} A) _ P.toGraded
    ‹Projective P.toGraded› M.toGraded P.toGraded
    (𝟙 P.toGraded) ((forgetToGraded A).map f) ‹Epi ((forgetToGraded A).map f)›

namespace ShortComplex

/-- An explicit splitting of a DG-module short complex after forgetting only the differential.
Its retraction and section are therefore graded `A`-module maps. -/
@[stacks 09JT "graded splitting of a differential graded module short complex"]
abbrev GradedSplitting (S : ShortComplex (DifferentialGradedModule.{u, w} A)) :=
  (S.map (forgetToGraded A)).Splitting

/-- The degree-`n` component of the graded retraction in a chosen splitting. -/
def GradedSplitting.retractionApp
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : S.X₂.X n →ₗ[R] S.X₁.X n :=
  sigma.r.hom n

/-- The degree-`n` component of the graded section in a chosen splitting. -/
def GradedSplitting.sectionApp
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : S.X₃.X n →ₗ[R] S.X₂.X n :=
  sigma.s.hom n

/-- The graded retraction component is the corresponding component of `sigma.r`. -/
@[simp]
theorem GradedSplitting.retractionApp_eq
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : sigma.retractionApp n = sigma.r.hom n := rfl

/-- The graded section component is the corresponding component of `sigma.s`. -/
@[simp]
theorem GradedSplitting.sectionApp_eq
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : sigma.sectionApp n = sigma.s.hom n := rfl

/-- A graded `A`-module splitting gives a splitting of the underlying cochain short complex in
every degree, by forgetting the action from its retraction and section. -/
def GradedSplitting.toDegreewiseSplitting
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S) :
    CategoryTheory.ShortComplex.DegreewiseSplitting (S.map (forgetToComplex A)) :=
  fun n ↦
    { r := ModuleCat.ofHom (sigma.retractionApp n)
      s := ModuleCat.ofHom (sigma.sectionApp n)
      f_r := (Graded.eval A n).congr_map sigma.f_r
      s_g := (Graded.eval A n).congr_map sigma.s_g
      id := by
        apply ModuleCat.hom_ext
        exact congrArg (fun f : Graded.Hom S.X₂.toGraded S.X₂.toGraded ↦ f.hom n) sigma.id }

/-- The underlying degreewise retraction is the chosen graded retraction component. -/
@[simp]
theorem GradedSplitting.toDegreewiseSplitting_r
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) :
    (sigma.toDegreewiseSplitting n).r = ModuleCat.ofHom (sigma.retractionApp n) := rfl

/-- The underlying degreewise section is the chosen graded section component. -/
@[simp]
theorem GradedSplitting.toDegreewiseSplitting_s
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) :
    (sigma.toDegreewiseSplitting n).s = ModuleCat.ofHom (sigma.sectionApp n) := rfl

end ShortComplex

set_option backward.isDefEq.respectTransparency false in
/-- An admissible short exact sequence is equivalently a short exact sequence together with the
mere existence of a splitting by externally graded `A`-module maps. -/
theorem isAdmissibleShortExact_iff_nonempty_gradedSplitting
    (S : ShortComplex (DifferentialGradedModule.{u, w} A)) :
    IsAdmissibleShortExact S ↔
      S.ShortExact ∧ Nonempty (ShortComplex.GradedSplitting S) := by
  constructor
  · intro hS
    obtain ⟨s, hs⟩ := (isAdmissibleEpi_iff_exists_section S.g).1 hS.isAdmissibleEpi
    let T := S.map (forgetToGraded A)
    let s' : T.X₃ ⟶ T.X₂ := s
    have hs' : s' ≫ T.g = 𝟙 T.X₃ := hs
    haveI : Mono T.f := by
      change Mono ((forgetToGraded A).map S.f)
      haveI := hS.isAdmissibleMono
      exact inferInstance
    have hk : Limits.IsLimit (Limits.KernelFork.ofι T.f T.zero) :=
      Limits.KernelFork.mapIsLimit _ hS.shortExact.fIsKernel (forgetToGraded A)
    obtain ⟨r, hr⟩ := Limits.KernelFork.IsLimit.lift' hk (𝟙 T.X₂ - T.g ≫ s')
      (by simp [Category.assoc, hs'])
    let r' : T.X₂ ⟶ T.X₁ := r
    have hr' : r' ≫ T.f = 𝟙 T.X₂ - T.g ≫ s' := hr
    refine ⟨hS.shortExact, ⟨{ r := r', s := s', f_r := ?_, s_g := hs', id := ?_ }⟩⟩
    · apply (cancel_mono T.f).1
      rw [Category.assoc, hr']
      change T.f ≫ (𝟙 T.X₂ - T.g ≫ s') = 𝟙 T.X₁ ≫ T.f
      simp only [Preadditive.comp_sub, Category.comp_id, Category.id_comp,
        ← Category.assoc, T.zero, Limits.zero_comp, sub_zero]
    · rw [hr', sub_add_cancel]
  · rintro ⟨hS, ⟨sigma⟩⟩
    exact ⟨hS, sigma.isSplitMono_f, sigma.isSplitEpi_g⟩

/-- An explicit graded splitting and short exactness imply admissibility. -/
theorem isAdmissibleShortExact_of_gradedSplitting
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)}
    (hS : S.ShortExact) (sigma : ShortComplex.GradedSplitting S) :
    IsAdmissibleShortExact S :=
  ⟨hS, sigma.isSplitMono_f, sigma.isSplitEpi_g⟩

/-- Every admissible short exact sequence merely admits a graded `A`-module splitting. -/
theorem IsAdmissibleShortExact.nonempty_gradedSplitting
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)}
    (hS : IsAdmissibleShortExact S) :
    Nonempty (ShortComplex.GradedSplitting S) :=
  (isAdmissibleShortExact_iff_nonempty_gradedSplitting S).1 hS |>.2

namespace Graded.Hom

private theorem castLinearMap_apply'
    {M : ModuleCat.{w} R} {N N' : ModuleCat.{x} R} (h : N = N') (f : M →ₗ[R] N) (x : M) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{x} R ↦ (X : Type x)) h) (f x) := by
  subst N'
  rfl

private theorem castLinearMap_heq
    {M : ModuleCat.{w} R} {N N' : ModuleCat.{x} R} (h : N = N') (f : M →ₗ[R] N) (x : M) :
    HEq (ModuleCat.castLinearMap h f x) (f x) := by
  subst N'
  rfl

private theorem castLinearMap₂_heq
    {M : ModuleCat.{w} R} {B : ModuleCat.{v} R} {N N' : ModuleCat.{x} R}
    (h : N = N') (f : M →ₗ[R] (B →ₗ[R] N)) (x : M) (a : B) :
    HEq (ModuleCat.castLinearMap
      (congrArg (fun P : ModuleCat.{x} R ↦ ModuleCat.of R (B →ₗ[R] P)) h) f x a)
      (f x a) := by
  subst N'
  rfl

private theorem smul_heq (N : DifferentialGradedModule.{u, w} A)
    (p q i : ℤ) (h : p = q) {x : N.X p} {y : N.X q} (hx : HEq x y) (a : A.X i) :
    HEq (N.smul p i x a) (N.smul q i y a) := by
  subst q
  cases (eq_of_heq hx)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing a degree-preserving graded map gives a homogeneous map of degree zero between the
corresponding differential graded modules. -/
def toGradedHomZero {M N : DifferentialGradedModule.{u, w} A}
    (f : Graded.Hom M.toGraded N.toGraded) : GradedHom A M N 0 :=
  ⟨fun n ↦ ModuleCat.castLinearMap (congrArg N.X (add_zero n).symm) (f.hom n), by
    let f' : ∀ n, M.X n →ₗ[R] N.X n := f.hom
    change (fun n ↦ ModuleCat.castLinearMap (congrArg N.X (add_zero n).symm) (f' n)) ∈
      gradedHomSubmodule A M N 0
    intro n m x a
    have hf : f' (n + m) (M.smul n m x a) = N.smul n m (f' n x) a :=
      f.comm_smul n m x a
    have ht := smul_heq N (n + 0) n m (add_zero n)
      (castLinearMap_heq (congrArg N.X (add_zero n).symm) (f' n) x) a
    apply eq_of_heq
    exact (castLinearMap_heq _ _ _).trans
      ((heq_of_eq hf).trans ((cast_heq _ _).trans ht).symm)⟩

/-- The degree-`n` component of the degree-zero homogeneous map is the original graded component
with its canonical target reindexing. -/
@[simp]
theorem toGradedHomZero_apply {M N : DifferentialGradedModule.{u, w} A}
    (f : Graded.Hom M.toGraded N.toGraded) (n : ℤ) :
    f.toGradedHomZero n =
      ModuleCat.castLinearMap (congrArg N.X (add_zero n).symm) (f.hom n) := rfl

/-- The target of a degree `-1` homogeneous map into `N[1]` is canonically `N` in the original
degree. -/
theorem shiftHomotopyTargetEq (N : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    N.toGraded.X n = (N[1]).X (n + (-1)) := by
  change N.X n = N.X (n + (-1) + 1)
  congr 1
  omega

set_option backward.isDefEq.respectTransparency false in
/-- A degree-preserving graded map `M ⟶ N` is the same raw degree data as a degree `-1`
homogeneous map `M ⟶ N[1]`, the form used by homotopies between connecting morphisms. -/
def toShiftHomotopy {M N : DifferentialGradedModule.{u, w} A}
    (f : Graded.Hom M.toGraded N.toGraded) : GradedHom A M (N[1]) (-1) :=
  ⟨fun n ↦ ModuleCat.castLinearMap (shiftHomotopyTargetEq N n) (f.hom n), by
    let f' : ∀ n, M.X n →ₗ[R] N.X n := f.hom
    change (fun n ↦ ModuleCat.castLinearMap (shiftHomotopyTargetEq N n) (f' n)) ∈
      gradedHomSubmodule A M (N[1]) (-1)
    intro n m x a
    have hf : f' (n + m) (M.smul n m x a) = N.smul n m (f' n x) a :=
      f.comm_smul n m x a
    have ht : HEq
        ((N[1]).smul (n + (-1)) m
          (ModuleCat.castLinearMap (shiftHomotopyTargetEq N n) (f' n) x) a)
        (N.smul n m (f' n x) a) := by
      refine (castLinearMap₂_heq
        (congrArg N.X (shift_smul_index (n + (-1)) m 1)) _ _ a).trans ?_
      exact smul_heq N _ n m (by omega)
        (castLinearMap_heq (shiftHomotopyTargetEq N n) (f' n) x) a
    apply eq_of_heq
    exact (castLinearMap_heq _ _ _).trans
      ((heq_of_eq hf).trans ((cast_heq _ _).trans ht).symm)⟩

/-- The shifted homotopy bridge retains the original graded component, up to the canonical
degree reindexing. -/
@[simp]
theorem toShiftHomotopy_apply {M N : DifferentialGradedModule.{u, w} A}
    (f : Graded.Hom M.toGraded N.toGraded) (n : ℤ) :
    f.toShiftHomotopy n =
      ModuleCat.castLinearMap (shiftHomotopyTargetEq N n) (f.hom n) := rfl

end Graded.Hom

namespace ShortComplex

/-- The unshifted degree-`n` coordinate `pi ∘ d ∘ s` of the connecting morphism attached
to a chosen graded splitting. -/
def GradedSplitting.connectingCoordinate
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : S.X₃.X n →ₗ[R] S.X₁.X (n + 1) :=
  (sigma.retractionApp (n + 1)).comp ((S.X₂.d n).comp (sigma.sectionApp n))

/-- The connecting coordinate is section, differential, then retraction. -/
@[simp]
theorem GradedSplitting.connectingCoordinate_apply
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) (x : S.X₃.X n) :
    sigma.connectingCoordinate n x =
      sigma.retractionApp (n + 1) (S.X₂.d n (sigma.sectionApp n x)) := rfl

/-- Componentwise linear maps commute with reindexing a homogeneous element. -/
private theorem map_component_cast
    {M N : ℤ → ModuleCat.{w} R} (f : ∀ n, M n →ₗ[R] N n)
    {i j : ℤ} (h : i = j) (x : M i) :
    f j (cast (congrArg (fun n ↦ (M n : Type w)) h) x) =
      cast (congrArg (fun n ↦ (N n : Type w)) h) (f i x) := by
  subst j
  rfl

private theorem cast_component_zero {M : ℤ → ModuleCat.{w} R}
    {i j : ℤ} (h : i = j) :
    cast (congrArg (fun n ↦ (M n : Type w)) h) (0 : M i) = 0 := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one graded `A`-linear map whose coordinates are `pi ∘ d ∘ s`. -/
def GradedSplitting.connectingGradedHom
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S) :
    GradedHom A S.X₃ S.X₁ 1 :=
  ⟨sigma.connectingCoordinate, by
    let r : ∀ n, S.X₂.X n →ₗ[R] S.X₁.X n := sigma.r.hom
    let s : ∀ n, S.X₃.X n →ₗ[R] S.X₂.X n := sigma.s.hom
    have hrs (k : ℤ) (y : S.X₃.X k) : r k (s k y) = 0 :=
      congrArg (fun f : Graded.Hom S.X₃.toGraded S.X₁.toGraded ↦ f.hom k y) sigma.s_r
    intro n m x a
    change r (n + m + 1) (S.X₂.d (n + m) (s (n + m) (S.X₃.smul n m x a))) =
      cast (congrArg (fun k ↦ (S.X₁.X k : Type w)) (gradedHom_smul_index n m 1))
        (S.X₁.smul (n + 1) m (r (n + 1) (S.X₂.d n (s n x))) a)
    have hs : s (n + m) (S.X₃.smul n m x a) = S.X₂.smul n m (s n x) a :=
      sigma.s.comm_smul n m x a
    rw [hs, S.X₂.comm_d, map_add, map_smul]
    rw [show dLeftActionTarget (M := S.X₂.X) n m =
      congrArg (fun k ↦ (S.X₂.X k : Type w)) (show (n + 1) + m = n + m + 1 by omega)
        from Subsingleton.elim _ _,
      map_component_cast r (show (n + 1) + m = n + m + 1 by omega)]
    rw [show dRightActionTarget (M := S.X₂.X) n m =
      congrArg (fun k ↦ (S.X₂.X k : Type w)) (show n + (m + 1) = n + m + 1 by omega)
        from Subsingleton.elim _ _,
      map_component_cast r (show n + (m + 1) = n + m + 1 by omega)]
    have hr₁ (y : S.X₂.X (n + 1)) :
        r (n + 1 + m) (S.X₂.smul (n + 1) m y a) = S.X₁.smul (n + 1) m (r (n + 1) y) a :=
      sigma.r.comm_smul (n + 1) m y a
    have hr₂ (y : S.X₂.X n) :
        r (n + (m + 1)) (S.X₂.smul n (m + 1) y (A.d m a)) =
          S.X₁.smul n (m + 1) (r n y) (A.d m a) :=
      sigma.r.comm_smul n (m + 1) y (A.d m a)
    rw [hr₁, hr₂, hrs]
    simp only [map_zero, LinearMap.zero_apply]
    have hi₁ : (n + 1) + m = n + m + 1 := by omega
    have hi₂ : n + (m + 1) = n + m + 1 := by omega
    let y := S.X₁.smul (n + 1) m (r (n + 1) (S.X₂.d n (s n x))) a
    change cast (congrArg (fun k ↦ (S.X₁.X k : Type w)) hi₁) y +
        (n.negOnePow : R) •
          cast (congrArg (fun k ↦ (S.X₁.X k : Type w)) hi₂)
            (0 : S.X₁.X (n + (m + 1))) =
      cast (congrArg (fun k ↦ (S.X₁.X k : Type w)) hi₁) y
    exact (congrArg (fun z : S.X₁.X (n + m + 1) ↦
      cast (congrArg (fun k ↦ (S.X₁.X k : Type w)) hi₁) y + (n.negOnePow : R) • z)
        (cast_component_zero (M := S.X₁.X) hi₂)).trans (by rw [smul_zero, add_zero])⟩

/-- The homogeneous components of the connecting graded map are the explicit connecting
coordinates. -/
@[simp]
theorem GradedSplitting.connectingGradedHom_apply
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) : sigma.connectingGradedHom n = sigma.connectingCoordinate n := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one connecting graded map is closed. -/
theorem GradedSplitting.connectingGradedHom_closed
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S) :
    gradedHomDifferential 1 sigma.connectingGradedHom = 0 := by
  let r : ∀ n, S.X₂.X n →ₗ[R] S.X₁.X n := sigma.r.hom
  let s : ∀ n, S.X₃.X n →ₗ[R] S.X₂.X n := sigma.s.hom
  have hfr (k : ℤ) (y : S.X₁.X k) : r k (S.f.hom k y) = y :=
    congrArg (fun f : Graded.Hom S.X₁.toGraded S.X₁.toGraded ↦ f.hom k y) sigma.f_r
  have hsg (k : ℤ) (y : S.X₃.X k) : S.g.hom k (s k y) = y :=
    congrArg (fun f : Graded.Hom S.X₃.toGraded S.X₃.toGraded ↦ f.hom k y) sigma.s_g
  have hid (k : ℤ) (y : S.X₂.X k) :
      S.f.hom k (r k y) + s k (S.g.hom k y) = y :=
    congrArg (fun f : Graded.Hom S.X₂.toGraded S.X₂.toGraded ↦ f.hom k y) sigma.id
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  have hg : S.g.hom (n + 1) (S.X₂.d n (s n x)) = S.X₃.d n x := by
    rw [S.g.comm_d, hsg]
  have hd := congrArg (fun y ↦ r (n + 1 + 1) (S.X₂.d (n + 1) y))
    (hid (n + 1) (S.X₂.d n (s n x)))
  simp only [map_add] at hd
  rw [← S.f.comm_d, hfr, hg, S.X₂.d_sq, map_zero] at hd
  have e : n + 1 + 1 = n + (1 + 1) := by omega
  let t : S.X₁.X (n + 1 + 1) →ₗ[R] S.X₁.X (n + (1 + 1)) :=
    ModuleCat.castLinearMap (congrArg S.X₁.X e) LinearMap.id
  have hd' := congrArg t hd
  simp only [map_add, map_zero] at hd'
  change ModuleCat.castLinearMap (congrArg S.X₁.X e)
      ((S.X₁.d (n + 1)).comp ((r (n + 1)).comp ((S.X₂.d n).comp (s n)))) x -
    ((1 : ℤ).negOnePow : R) • ModuleCat.castLinearMap (congrArg S.X₁.X e)
      (((r (n + 1 + 1)).comp ((S.X₂.d (n + 1)).comp (s (n + 1)))).comp (S.X₃.d n)) x = 0
  simpa only [t, Graded.Hom.castLinearMap_apply', LinearMap.id_apply,
    LinearMap.comp_apply, Int.negOnePow_one, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add] using hd'

/-- The connecting DG-module morphism `S.X₃ ⟶ S.X₁[1]` determined by a chosen graded
splitting.  Its underlying coordinates are explicitly `pi ∘ d ∘ s`. -/
@[stacks 09JU "connecting morphism of an admissible DG-module short exact sequence"]
def GradedSplitting.connectingHom
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S) :
    S.X₃ ⟶ S.X₁[1] :=
  closedGradedHomEquivShiftHom A S.X₃ S.X₁ 1
    ⟨sigma.connectingGradedHom, sigma.connectingGradedHom_closed⟩

/-- The connecting DG-module morphism has the explicit shifted coordinate induced by
`pi ∘ d ∘ s`. -/
@[simp]
theorem GradedSplitting.connectingHom_hom
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (sigma : GradedSplitting S)
    (n : ℤ) :
    sigma.connectingHom.hom n =
      ModuleCat.castLinearMap (DifferentialGradedModule.shift_X S.X₁ 1 n).symm
        (sigma.connectingCoordinate n) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Short exactness of a DG-module short complex descends to its underlying cochain short
complex. -/
theorem shortExact_map_forgetToComplex
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)} (hS : S.ShortExact) :
    (S.map (forgetToComplex A)).ShortExact := by
  letI : Limits.PreservesFiniteLimits (forgetToComplex.{u, w} A) :=
    { preservesFiniteLimits := fun J _ _ ↦ forgetToComplexPreservesLimitsOfShape.{u, v, w, 0, 0} A J }
  letI : Limits.PreservesFiniteColimits (forgetToComplex.{u, w} A) :=
    { preservesFiniteColimits := fun J _ _ ↦ forgetToComplexPreservesColimitsOfShape.{u, v, w, 0, 0} A J }
  exact hS.map_of_exact (forgetToComplex A)

/-- Admissibility supplies short exactness of the underlying cochain short complex. -/
theorem admissibleShortExact_map_forgetToComplex
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)}
    (hS : DifferentialGradedModule.IsAdmissibleShortExact S) :
    (S.map (forgetToComplex A)).ShortExact :=
  shortExact_map_forgetToComplex hS.shortExact

/-- Lemma 22.7.2 (09JU): the cochain triangle built from the underlying degreewise splitting
has boundary map equal to the canonical boundary of the underlying short exact sequence.  Its
third map has the same explicit `pi ∘ d ∘ s` coordinates as `connectingHom`. -/
@[stacks 09JU]
theorem boundary_eq_connecting
    {S : ShortComplex (DifferentialGradedModule.{u, w} A)}
    (hS : DifferentialGradedModule.IsAdmissibleShortExact S)
    (sigma : GradedSplitting S) (i j : ℤ) (hij : i + 1 = j) :
    CochainComplex.homologyδOfTriangle
        (CochainComplex.triangleOfDegreewiseSplit
          (S.map (forgetToComplex A)) sigma.toDegreewiseSplitting) i j hij =
      (admissibleShortExact_map_forgetToComplex hS).δ i j hij := by
  subst j
  exact CategoryTheory.ShortComplex.ShortExact.DegreewiseSplit.Cochain.boundary_eq_δ
    (admissibleShortExact_map_forgetToComplex hS) sigma.toDegreewiseSplitting i

end ShortComplex

end DifferentialGradedModule
