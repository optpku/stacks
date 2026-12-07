module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.CategoryTheory.Abelian.RightDerived.AcyclicResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Cech.InjectiveCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import ReasLib.CategoryTheory.Sites.Cech.DeltaFunctor
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Surjectivity
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.Family.Covering
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal fixed-target Cech systems

This file packages the hypotheses of Lemma 21.10.9 without requiring finite products in every
slice category.  Each selected covering family carries exactly the iterated fibre-product
witnesses used by its own Cech nerve.  This is the fixed-index-universe (`w`) specialization:
cofinality below ranges over `FormalCoproduct.{w}` covering families.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe a z w v u

namespace CategoryTheory.Sheaf.Cech.FixedTarget

/-- A covering family together with the iterated fibre products needed for its fixed-target
Cech nerve. -/
@[stacks 03F9 "fixed-target Cech cover"]
structure Cover {C : Type u} [Category.{v} C] (U : C) where
  /-- The underlying indexed family over `U`. -/
  toFormalCoproduct : FormalCoproduct.{w} (Over U)
  /-- The selected family has all products used by its Cech nerve. -/
  [hasIteratedFiberProducts :
    HasIteratedFiberProducts toFormalCoproduct.obj]

attribute [instance] Cover.hasIteratedFiberProducts

/-- The indexed family underlying a fixed-target Cech cover. -/
@[stacks 03F9 "underlying family of a fixed-target Cech cover"]
abbrev Cover.family {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U) :
    cover.toFormalCoproduct.I → Over U :=
  cover.toFormalCoproduct.obj

/-- The degree-`n` indexing type of the intersections of a fixed-target Cech cover. -/
@[stacks 03F9 "intersection indices of a fixed-target Cech cover"]
abbrev Cover.index {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U)
    (n : ℕ) :=
  (familyPower cover.family n).I

/-- The underlying site object of one iterated intersection in a fixed-target Cech cover. -/
@[stacks 03F9 "intersection object of a fixed-target Cech cover"]
abbrev Cover.intersection {C : Type u} [Category.{v} C] {U : C} (cover : Cover.{w} U)
    (n : ℕ) (i : cover.index n) : C :=
  ((familyPower cover.family n).obj i).left

/-- A cofinal collection of fixed-target covers whose targets, original members, and iterated
intersections remain in a chosen family of site objects. Cofinality tests index types in `Type w`.
-/
@[stacks 03F9 "cofinal fixed-target Cech covering system"]
structure CofinalSystem
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (B : Set C) (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop where
  /-- Every selected family is a cover. -/
  coversTop : ∀ ⦃U : C⦄ {cover : Cover.{w} U},
    cover ∈ Cov U → (J.over U).CoversTop cover.family
  /-- The target of every selected cover belongs to `B`. -/
  target_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U → U ∈ B
  /-- Every original member of a selected cover belongs to `B`.

  This is separate from `intersections_mem`: the selected product used to represent a degree-zero
  intersection is only isomorphic to the original member in general. -/
  members_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U →
    ∀ i : cover.toFormalCoproduct.I, (cover.family i).left ∈ B
  /-- Every iterated intersection of a selected cover remains in `B`. -/
  intersections_mem : ∀ ⦃U : C⦄ {cover : Cover.{w} U},
    cover ∈ Cov U → ∀ n : ℕ, ∀ i : cover.index n, cover.intersection n i ∈ B
  /-- The selected covers are cofinal among all `w`-universe covering families of each object in
  `B`. This fixed-universe restriction is part of this specialization of the Stacks condition. -/
  cofinal : ∀ ⦃U : C⦄, U ∈ B → ∀ (family : FormalCoproduct.{w} (Over U)),
    (J.over U).CoversTop family.obj →
      ∃ cover : Cover.{w} U,
        cover ∈ Cov U ∧ Nonempty (cover.toFormalCoproduct ⟶ family)

namespace CofinalSystem

/-- A cover in a fixed-target cofinal system refines any given `w`-universe cover of the same
object. -/
theorem exists_refinement
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : CofinalSystem J B Cov) {U : C} (hU : U ∈ B)
    (family : FormalCoproduct.{w} (Over U)) (hfamily : (J.over U).CoversTop family.obj) :
    ∃ cover : Cover.{w} U,
      cover ∈ Cov U ∧ Nonempty (cover.toFormalCoproduct ⟶ family) :=
  hCov.cofinal hU family hfamily

end CofinalSystem

/-- A sheaf is Cech-acyclic on a fixed-target cofinal system when every selected cover has zero
positive-degree fixed-target Cech cohomology. -/
@[stacks 03F9 "acyclicity on a fixed-target cofinal Cech system"]
structure IsAcyclic
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    (F : Sheaf J AddCommGrpCat.{max u v}) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop
    extends CofinalSystem J B Cov where
  /-- Positive fixed-target Cech cohomology vanishes on every selected cover. -/
  isZero_cechCohomology : ∀ ⦃U : C⦄ {cover : Cover.{w} U},
    cover ∈ Cov U → ∀ {p : ℕ}, 0 < p →
      IsZero (CategoryTheory.Cech.FixedTarget.cohomology cover.family
        ((sheafToPresheaf J AddCommGrpCat.{max u v}).obj F) p)

namespace IsAcyclic

/-- Products of abelian groups in the covering-index universe already imply the
presheaf coproducts needed by the injective Čech model. Indeed, the coordinate
maps into a product of copies of the lifted integers embed any indexing type
into a Hom type in the coefficient universe. Thus the index is small there,
and ordinary small coproducts suffice. No relation between the site, coefficient,
and covering-index universes is required. -/
theorem hasCoproducts_presheaf_of_hasProducts
    {C : Type u} [Category.{v} C] [HasProducts.{w} AddCommGrpCat.{a}] :
    HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{a}) := by
  classical
  intro I
  haveI : Small.{a} I := by
    let Z : AddCommGrpCat.{a} := AddCommGrpCat.of (ULift.{a} ℤ)
    let e (i : I) : Z ⟶ ∏ᶜ (fun _ : I ↦ Z) :=
      Pi.lift (fun j ↦ if i = j then 𝟙 Z else 0)
    apply small_of_injective.{a, a, w} (f := e)
    intro i j hij
    by_contra hne
    have h := congrArg (fun f ↦ f ≫ Pi.π (fun _ : I ↦ Z) i) hij
    dsimp only [e] at h
    simp only [Pi.lift_π, if_neg (Ne.symm hne)] at h
    have hz := ConcreteCategory.congr_hom h (ULift.up (1 : ℤ))
    change (ULift.up (1 : ℤ) : ULift.{a} ℤ) = 0 at hz
    exact one_ne_zero (congrArg ULift.down hz)
  exact hasCoproductsOfShape_of_small (Cᵒᵖ ⥤ AddCommGrpCat.{a}) I

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a selected cofinal system, vanishing of the first Cech obstruction gives surjectivity
on sections over each controlled object. The universe comparison ensures that the local-lifting
cover is among the families tested by cofinality. -/
theorem surjective_right
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasSheafify J AddCommGrpCat.{max u v}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic S.X₁ B Cov) {U : C} [Small.{w} (Over U)] (hU : U ∈ B) :
    Function.Surjective (S.g.hom.app (op U)) := by
  letI := hS.epi_g
  letI : IsLocallySurjective S.g := Sheaf.Cech.isLocallySurjective_of_epi S.g
  intro s
  have hlocal : ∃ L : FormalCoproduct.{w} (Over U), (J.over U).CoversTop L.obj ∧
      ∀ i, ∃ t : S.X₂.obj.obj (op (L.obj i).left),
        S.g.hom.app _ t = S.X₃.obj.map (L.obj i).hom.op s :=
    Sheaf.Cech.exists_local_lifts S.g s
  obtain ⟨L, hL, hlifts⟩ := hlocal
  obtain ⟨cover, hcover, ⟨r⟩⟩ := hF.toCofinalSystem.exists_refinement hU L hL
  apply Sheaf.Cech.exists_lift_of_isZero_h1 cover.family S hS
    (hF.coversTop hcover) (hF.isZero_cechCohomology hcover (by decide)) s
  intro i
  obtain ⟨t, ht⟩ := hlifts (r.f i)
  refine ⟨S.X₂.obj.map (r.φ i).left.op t, ?_⟩
  calc
    _ = S.X₃.obj.map (r.φ i).left.op (S.g.hom.app _ t) :=
      NatTrans.naturality_apply S.g.hom (r.φ i).left.op t
    _ = S.X₃.obj.map (r.φ i).left.op
        (S.X₃.obj.map (L.obj (r.f i)).hom.op s) :=
      congrArg (fun x ↦ S.X₃.obj.map (r.φ i).left.op x) ht
    _ = S.X₃.obj.map ((r.φ i).left ≫ (L.obj (r.f i)).hom).op s :=
      (ConcreteCategory.congr_hom
        (S.X₃.obj.map_comp (L.obj (r.f i)).hom.op (r.φ i).left.op) s).symm
    _ = _ := congrArg (fun f ↦ S.X₃.obj.map f.op s) (Over.w (r.φ i))

/-- The controlled-intersection condition supplies the missing objectwise epimorphy, so that
an actual short exact sequence of sheaves gives a short exact sequence of Cech complexes. -/
theorem shortExact_cechComplex
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasSheafify J AddCommGrpCat.{max u v}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic S.X₁ B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} {cover : Cover.{w} U} (hcover : cover ∈ Cov U) :
    (S.map (sheafToPresheaf J AddCommGrpCat.{max u v} ⋙
      CategoryTheory.Cech.FixedTarget.cochainFunctor cover.family)).ShortExact := by
  apply CategoryTheory.Cech.FixedTarget.map_sheaf_shortExact cover.family hS
  intro n i
  letI := hsmall _ (hF.intersections_mem hcover n i)
  exact surjective_right hS hF (hF.intersections_mem hcover n i)

/-- Cech acyclicity is closed under the quotient of an embedding into an injective sheaf.
This uses the long exact sequence of the actual short exact sequence of Cech complexes. -/
theorem quotient
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasSheafify J AddCommGrpCat.{max u v}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})} (hS : S.ShortExact)
    [Injective S.X₂] {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic S.X₁ B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) : IsAcyclic S.X₃ B Cov where
  toCofinalSystem := hF.toCofinalSystem
  isZero_cechCohomology := by
    intro U cover hcover p hp
    have hI := CategoryTheory.Cech.FixedTarget.sheafCohomologyFunctor_isZero_of_pos_of_injective
      cover.family J S.X₂ p hp
    have hF' := hF.isZero_cechCohomology hcover (Nat.zero_lt_succ p)
    exact ((shortExact_cechComplex hS hF hsmall hcover).homology_exact₃ p (p + 1)
      (ComplexShape.up_mk p (p + 1) rfl)).isZero_X₂
        (hI.eq_of_src _ _) (hF'.eq_of_tgt _ _)

/-- The actual categorical cokernel of a monomorphism into an injective sheaf remains
acyclic on the selected system. -/
theorem cokernel_of_mono
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasSheafify J AddCommGrpCat.{max u v}]
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    {F I : Sheaf J AddCommGrpCat.{max u v}} (f : F ⟶ I) [Mono f] [Injective I]
    (hF : IsAcyclic F B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) : IsAcyclic (cokernel f) B Cov := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := by change Mono f; infer_instance
      epi_g := by change Epi (cokernel.π f); infer_instance }
  letI : Injective (ShortComplex.cokernelSequence f).X₂ := by
    change Injective I
    infer_instance
  exact quotient hS hF hsmall

/-- Dimension shifting for a cofinal system, assuming the coproducts used by the
injective Čech vanishing model. The Ext output universe remains independent. -/
theorem isZero_cohomology_of_hasCoproducts
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{max u v})]
    {F : Sheaf J AddCommGrpCat.{max u v}} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic F B Cov) (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} (hU : U ∈ B) {p : ℕ} (hp : 0 < p) :
    IsZero (Sheaf.cohomologyOverObject.{z, u, v, u} F U p) := by
  suffices h : ∀ n : ℕ, ∀ (G : Sheaf J AddCommGrpCat.{max u v}),
      IsAcyclic G B Cov → IsZero (Sheaf.cohomologyOverObject.{z, u, v, u} G U (n + 1)) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact h n F hF
  intro n
  induction n with
  | zero =>
    intro G hG
    let f := Injective.ι G
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := by change Injective (Injective.under G); infer_instance
    letI := hsmall U hU
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x
      (Abelian.Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
    let a := Abelian.Ext.addEquiv₀ y
    obtain ⟨t, ht⟩ := surjective_right hS hG hU
      (Sheaf.raisedRepresentableHomEquiv U S.X₃ a)
    let b := (Sheaf.raisedRepresentableHomEquiv U S.X₂).symm t
    have hb : b ≫ S.g = a := by
      apply (Sheaf.raisedRepresentableHomEquiv U S.X₃).injective
      rw [Sheaf.raisedRepresentableHomEquiv_comp]
      simpa [b] using ht
    have hy' : y = (Abelian.Ext.mk₀ b).comp (Abelian.Ext.mk₀ S.g) (add_zero 0) := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hb]
      exact (Abelian.Ext.mk₀_addEquiv₀_apply y).symm
    rw [← hy, hy']
    simp only [Abelian.Ext.comp_assoc_of_second_deg_zero,
      ShortComplex.ShortExact.comp_extClass, Abelian.Ext.comp_zero]
    rfl
  | succ n ih =>
    intro G hG
    let f := Injective.ι G
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := by change Injective (Injective.under G); infer_instance
    have hQ : IsAcyclic S.X₃ B Cov := quotient hS hG hsmall
    letI : Subsingleton (Abelian.Ext.{z}
        (J.freeAbelianSheaf (uliftYoneda.{u}.obj U)) S.X₃ (n + 1)) :=
      AddCommGrpCat.subsingleton_of_isZero (ih S.X₃ hQ)
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 ?_
    intro x
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x
      (Abelian.Ext.eq_zero_of_injective _) (rfl : (n + 1) + 1 = _)
    rw [← hy, Subsingleton.elim y 0, Abelian.Ext.zero_comp]
    rfl

/-- Lemma 21.10.9 (03F9): fixed-target Cech acyclicity on a cofinal covering system implies
positive-degree sheaf-cohomology vanishing. The Ext output universe is independent of
the coefficient and covering-index universes. -/
@[stacks 03F9 "cohomology vanishing from fixed-target cofinal Cech acyclicity"]
theorem isZero_cohomology
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{max u v})]
    {F : Sheaf J AddCommGrpCat.{max u v}} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic F B Cov) (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} (hU : U ∈ B) {p : ℕ} (hp : 0 < p) :
    IsZero (Sheaf.cohomologyOverObject.{z, u, v, u} F U p) := by
  letI : HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :=
    hasCoproducts_presheaf_of_hasProducts
  exact isZero_cohomology_of_hasCoproducts hF hsmall hU hp


end IsAcyclic

end CategoryTheory.Sheaf.Cech.FixedTarget

namespace SheafOfModules.CofinalCech

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{max u v})
variable [HasProducts.{w} AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

namespace InjectiveModel

open AlgebraicTopology

/-- Free module presheaves on the actual raised representables. -/
abbrev freeRepresentable : C ⥤ PresheafOfModules.{max u v} R.obj :=
  uliftYoneda.{u} ⋙ PresheafOfModules.free R.obj

/-- Free-module adjunction followed by Yoneda, before forgetting module structure. -/
def homEquiv (V : C) (M : PresheafOfModules.{max u v} R.obj) :
    ((freeRepresentable R).obj V ⟶ M) ≃ M.obj (op V) :=
  ((PresheafOfModules.freeAdjunction R.obj).homEquiv _ M).trans uliftYonedaEquiv

/-- The represented sections equivalence is additive. -/
def homAddEquiv (V : C) (M : PresheafOfModules.{max u v} R.obj) :
    ((freeRepresentable R).obj V ⟶ M) ≃+ M.obj (op V) where
  toEquiv := homEquiv R V M
  map_add' _ _ := rfl

/-- Naturality in the represented site object. -/
theorem homEquiv_naturality {V W : C} (f : V ⟶ W)
    (M : PresheafOfModules.{max u v} R.obj) (φ : (freeRepresentable R).obj W ⟶ M) :
    homEquiv R V M ((freeRepresentable R).map f ≫ φ) =
      M.map f.op (homEquiv R W M φ) := by
  have h := (PresheafOfModules.freeAdjunction R.obj).homEquiv_naturality_left
    (uliftYoneda.map f) φ
  exact (congrArg uliftYonedaEquiv h).trans
    (uliftYonedaEquiv_naturality _ f.op).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extension of a functor to formal coproducts commutes with a coproduct-preserving
postcomposition. The inverse is the specified coproduct comparison. -/
def formalPostcompIso {A : Type*} [Category A] {D : Type*} [Category D]
    [HasCoproducts.{w} A] [HasCoproducts.{w} D]
    (F : C ⥤ A) (G : A ⥤ D) [PreservesColimitsOfSize.{w, w} G] :
    (FormalCoproduct.eval.{w} C D).obj (F ⋙ G) ≅
      (FormalCoproduct.eval.{w} C A).obj F ⋙ G :=
  NatIso.ofComponents
    (fun X ↦ (PreservesCoproduct.iso G (fun i : X.I ↦ F.obj (X.obj i))).symm)
    (by
      intro X Y f
      apply Sigma.hom_ext
      intro i
      simp only [FormalCoproduct.eval_obj_map, Iso.symm_hom, PreservesCoproduct.inv_hom,
        Functor.comp_obj, Functor.comp_map, Category.assoc,
        Sigma.ι_desc_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
        ← Functor.map_comp, Sigma.ι_desc]
      rw [Functor.map_comp]
      congr 1
      exact ι_comp_sigmaComparison G (fun j : Y.I ↦ F.obj (Y.obj j)) (f.f i))

variable {U : C} {ι : Type w} (family : ι → Over U)
variable [HasIteratedFiberProducts family]

section SmallIndex

variable [UnivLE.{w, max u v}]

/-- The free module presheaf chain on the selected intersection objects. -/
abbrev coverComplex : ChainComplex (PresheafOfModules.{max u v} R.obj) ℕ :=
  (alternatingFaceMapComplex _).obj
    (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R))

/-- Evaluation of the free covering object is the fixed-ring free covering object
over `R(V)`. Both coproduct comparisons have their actual universal-property maps. -/
def evaluatedSimplicialIso (V : C) :
    (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R) ⋙ PresheafOfModules.evaluation R.obj (op V)) ≅
      CategoryTheory.Cech.ModuleCoefficients.FiberDecomposition.originalSimplicial
        (R.obj.obj (op V)) family V :=
  Functor.isoWhiskerLeft (familyCech family ⋙ FormalCoproduct.forgetOver U)
    ((formalPostcompIso (freeRepresentable R)
      (PresheafOfModules.evaluation R.obj (op V))).symm ≪≫
      formalPostcompIso
        (CategoryTheory.Cech.ModuleCoefficients.freeRepresentable (R.obj.obj (op V)))
        ((CategoryTheory.evaluation Cᵒᵖ (ModuleCat (R.obj.obj (op V)))).obj (op V)))

/-- Positive exactness is checked in module categories at each site object. -/
theorem coverComplex_exactAt_succ (n : ℕ) :
    (coverComplex R family).ExactAt (n + 1) := by
  let hE : JointlyReflectIsomorphisms (fun V : Cᵒᵖ ↦
      PresheafOfModules.evaluation R.obj V) :=
    { isIso f hf := by
        letI : ∀ V, IsIso (f.app V) := hf
        let e := PresheafOfModules.isoMk (fun V ↦ asIso (f.app V))
          (fun {X Y} g ↦ f.naturality g)
        have he : e.hom = f := by ext; rfl
        rw [← he]
        infer_instance }
  apply (hE.exactAt_iff _ _).2
  intro V
  change ((alternatingFaceMapComplex _ ⋙
    (PresheafOfModules.evaluation R.obj V).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj _).ExactAt (n + 1)
  rw [map_alternatingFaceMapComplex]
  exact (CategoryTheory.Cech.ModuleCoefficients.FiberDecomposition.original_exactAt_succ
    (R.obj.obj V) family V.unop n).of_iso
      ((alternatingFaceMapComplex _).mapIso (evaluatedSimplicialIso R family V.unop)).symm

section HomSections



/-- The values of the underlying additive sheaf on a formal family. -/
abbrev sectionFamily (ℱ : PresheafOfModules.{max u v} R.obj)
    (X : FormalCoproduct.{w} C) : X.I → AddCommGrpCat.{max u v} :=
  fun i ↦ ℱ.presheaf.obj (op (X.obj i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a module-sheaf Hom on one free summand. -/
def formalHomSectionsComponent (ℱ : PresheafOfModules.{max u v} R.obj)
    (X : FormalCoproduct.{w} C) (i : X.I) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R)).obj X ⟶ ℱ) ⟶ sectionFamily R ℱ X i :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦ homAddEquiv R (X.obj i) ℱ
        (Sigma.ι (fun i : X.I ↦ (freeRepresentable R).obj (X.obj i)) i ≫ φ)
      map_zero' := by simp
      map_add' := by intros; simp [Preadditive.comp_add] }

/-- The canonical Hom-to-sections map on a formal family. -/
def formalHomSections (ℱ : PresheafOfModules.{max u v} R.obj)
    (X : FormalCoproduct.{w} C) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R)).obj X ⟶ ℱ) ⟶ ∏ᶜ sectionFamily R ℱ X :=
  Pi.lift (formalHomSectionsComponent R ℱ X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse descends the Yoneda maps of the given sections through the coproduct. -/
def formalHomSectionsInverse (ℱ : PresheafOfModules.{max u v} R.obj)
    (X : FormalCoproduct.{w} C) :
    ∏ᶜ sectionFamily R ℱ X ⟶ AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R)).obj X ⟶ ℱ) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ Sigma.desc fun i ↦
        (homAddEquiv R (X.obj i) ℱ).symm (Pi.π (sectionFamily R ℱ X) i x)
      map_zero' := by
        apply Sigma.hom_ext
        intro i
        change Sigma.ι _ i ≫ Sigma.desc _ = Sigma.ι _ i ≫ 0
        rw [Sigma.ι_desc, comp_zero]
        change (homAddEquiv R (X.obj i) ℱ).symm
          ((Pi.π (sectionFamily R ℱ X) i).hom 0) = 0
        rw [(Pi.π (sectionFamily R ℱ X) i).hom.map_zero]
        exact (homAddEquiv R (X.obj i) ℱ).symm.map_zero
      map_add' := by
        intro x y
        apply Sigma.hom_ext
        intro i
        change Sigma.ι _ i ≫ Sigma.desc _ = Sigma.ι _ i ≫ (Sigma.desc _ + Sigma.desc _)
        rw [Sigma.ι_desc, Preadditive.comp_add, Sigma.ι_desc, Sigma.ι_desc]
        change (homAddEquiv R (X.obj i) ℱ).symm
          ((Pi.π (sectionFamily R ℱ X) i).hom (x + y)) = _
        rw [(Pi.π (sectionFamily R ℱ X) i).hom.map_add]
        exact (homAddEquiv R (X.obj i) ℱ).symm.map_add _ _ }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coproduct of free sheaves represents the product of sections on a formal family.
Both maps are explicit and do not use an invertibility assertion to obtain the inverse. -/
def formalHomSectionsIso (ℱ : PresheafOfModules.{max u v} R.obj)
    (X : FormalCoproduct.{w} C) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
        (freeRepresentable R)).obj X ⟶ ℱ) ≅ ∏ᶜ sectionFamily R ℱ X where
  hom := formalHomSections R ℱ X
  inv := formalHomSectionsInverse R ℱ X
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    ext φ : 1
    change Sigma.desc _ = φ
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    change (homAddEquiv R (X.obj i) ℱ).symm
      ((formalHomSections R ℱ X ≫ Pi.π (sectionFamily R ℱ X) i) φ) = _
    rw [formalHomSections, Pi.lift_π]
    exact (homAddEquiv R (X.obj i) ℱ).symm_apply_apply _
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc]
    change formalHomSectionsInverse R ℱ X ≫
      (Pi.lift _ ≫ Pi.π (sectionFamily R ℱ X) i) = _
    rw [Pi.lift_π]
    apply AddCommGrpCat.hom_ext
    ext x : 1
    change homAddEquiv R (X.obj i) ℱ (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ Sigma.desc _) = _
    rw [Sigma.ι_desc]
    exact (homAddEquiv R (X.obj i) ℱ).apply_symm_apply _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The section calculation commutes with every map of formal families. -/
theorem formalHomSectionsIso_naturality
    (ℱ : PresheafOfModules.{max u v} R.obj)
    {X Y : FormalCoproduct.{w} C} (f : X ⟶ Y) :
    (preadditiveYoneda.obj ℱ).map
        (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
          (freeRepresentable R)).map f).op ≫ (formalHomSectionsIso R ℱ X).hom =
      (formalHomSectionsIso R ℱ Y).hom ≫
        ((FormalCoproduct.evalOp.{w} C AddCommGrpCat).obj
          ℱ.presheaf).map f.op := by
  apply Pi.hom_ext
  intro i
  simp only [formalHomSectionsIso, formalHomSections, Category.assoc, Pi.lift_π,
    FormalCoproduct.evalOp_obj_map, Pi.lift_π_assoc]
  apply AddCommGrpCat.hom_ext
  ext φ : 1
  change homEquiv R (X.obj i) ℱ
    (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ (((FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
      (freeRepresentable R)).map f ≫ φ)) =
      ℱ.map (f.φ i).op (homEquiv R (Y.obj (f.f i)) ℱ
        (Sigma.ι (fun j : Y.I ↦ (freeRepresentable R).obj (Y.obj j)) (f.f i) ≫ φ))
  rw [← Category.assoc, FormalCoproduct.eval_obj_map, Sigma.ι_desc, Category.assoc,
    homEquiv_naturality]
  rfl

end HomSections

/-- Applying module-presheaf Hom degreewise to the simplicial covering object. -/
abbrev homCosimplicial (ℱ : PresheafOfModules.{max u v} R.obj) :
    CosimplicialObject AddCommGrpCat.{max u v} :=
  (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj
      (freeRepresentable R)).rightOp ⋙ preadditiveYoneda.obj ℱ

/-- The Hom/sections calculation is an isomorphism of cosimplicial objects,
so in particular respects every face map. -/
def homCosimplicialIso
    (ℱ : PresheafOfModules.{max u v} R.obj) :
    homCosimplicial R family ℱ ≅
      (FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
        ((restrictPresheafToOver U).obj ℱ.presheaf) :=
  NatIso.ofComponents
    (fun n ↦ formalHomSectionsIso R ℱ
      ((FormalCoproduct.forgetOver U).obj ((familyCech family).obj (op n))))
    (fun f ↦ formalHomSectionsIso_naturality R ℱ
      ((FormalCoproduct.forgetOver U).map ((familyCech family).map f.op)))

/-- The additive Hom complex formed inside the category of module presheaves. -/
abbrev homCochain (ℱ : PresheafOfModules.{max u v} R.obj) :
    CochainComplex AddCommGrpCat.{max u v} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (homCosimplicial R family ℱ)

/-- The actual Hom complex is the underlying additive Čech complex. Both directions
are assembled from the explicit coproduct/sections equivalences. -/
def homCochainIso
    (ℱ : PresheafOfModules.{max u v} R.obj) :
    homCochain R family ℱ ≅
      (CategoryTheory.Cech.FixedTarget.cochainFunctor family).obj ℱ.presheaf :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso (homCosimplicialIso R family ℱ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom differential is precomposition by the actual module covering boundary. -/
theorem homCochain_d (ℱ : PresheafOfModules.{max u v} R.obj) (n : ℕ) :
    (homCochain R family ℱ).d n (n + 1) =
      (preadditiveYoneda.obj ℱ).map ((coverComplex R family).d (n + 1) n).op := by
  let E := familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (PresheafOfModules.{max u v} R.obj)).obj (freeRepresentable R)
  calc
    _ = AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (homCosimplicial R family ℱ) n :=
      CochainComplex.of_d
        (fun k ↦ (homCosimplicial R family ℱ).obj (SimplexCategory.mk k))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD (homCosimplicial R family ℱ)) n
    _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (preadditiveYoneda.obj ℱ).map (SimplicialObject.δ E i).op := rfl
    _ = (preadditiveYoneda.obj ℱ).map
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • SimplicialObject.δ E i).op := by
      simp only [op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
    _ = _ := congrArg (fun d : E.obj (op (SimplexCategory.mk (n + 1))) ⟶
      E.obj (op (SimplexCategory.mk n)) ↦ (preadditiveYoneda.obj ℱ).map d.op)
      (AlgebraicTopology.alternatingFaceMapComplex_obj_d E n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An exact place in the covering chain stays exact after Hom into an actual
injective module sheaf. This uses injectivity before forgetting scalars. -/
theorem homCochain_exactAt_of_injective
    (ℐ : PresheafOfModules.{max u v} R.obj) [Injective ℐ] (p : ℕ) (hp : 0 < p)
    (hcomplex : (coverComplex R family).ExactAt p) :
    (homCochain R family ℐ).ExactAt p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let H := preadditiveYoneda.obj ℐ
  letI : PreservesFiniteColimits
      (forget₂ (ModuleCat.{max u v} (End ℐ)) AddCommGrpCat.{max u v}) := by
    constructor
    intro K _ _
    constructor
    intro D
    exact preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.HasColimit.isColimitColimitCocone D) (colimit.isColimit _)
  letI : H.PreservesHomology := by
    exact Functor.preservesHomologyOfExact
      (preadditiveYonedaObj ℐ ⋙
        forget₂ (ModuleCat.{max u v} (End ℐ)) AddCommGrpCat.{max u v})
  have he := ((HomologicalComplex.exactAt_iff'
    (coverComplex R family).op n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mp
      hcomplex.op).map H
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mpr
  apply ShortComplex.exact_of_iso _ he
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change (homCochain R family ℐ).d n (n + 1) = H.map _
    exact homCochain_d R family ℐ n
  · change (homCochain R family ℐ).d (n + 1) (n + 2) = H.map _
    exact homCochain_d R family ℐ (n + 1)

/-- Exactness of the free module covering chain gives Čech vanishing after applying module-Hom
into an injective module sheaf.  This is the Hom/sections calculation using
`homEquiv`, without requiring injectivity of the underlying additive presheaf. -/
theorem underlying_cechCohomology_isZero_of_exact_coverComplex
    (ℐ : PresheafOfModules.{max u v} R.obj) [Injective ℐ] (p : ℕ) (hp : 0 < p)
    (hcomplex : (coverComplex R family).ExactAt p) :
    IsZero (CategoryTheory.Cech.FixedTarget.cohomology family
      ℐ.presheaf p) := by
  exact ((homCochain_exactAt_of_injective R family ℐ p hp hcomplex).of_iso
    (homCochainIso R family ℐ)).isZero_homology


end SmallIndex

end InjectiveModel

/-- An injective module sheaf is Čech-acyclic. The adjunction used to retain
injectivity is module sheafification, and all Hom calculations use module morphisms. -/
theorem isZero_cechCohomology_of_injective
    {U : C} {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    (F : SheafOfModules.{max u v} R) [Injective F] (p : ℕ) (hp : 0 < p) :
    IsZero (CategoryTheory.Cech.FixedTarget.cohomology family
      ((toSheaf R).obj F).obj p) := by
  letI : UnivLE.{w, max u v} := univLE_of_hasProducts_addCommGrp
  letI : Injective F.val :=
    Injective.injective_of_adjoint
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)) F
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact InjectiveModel.underlying_cechCohomology_isZero_of_exact_coverComplex R family
    F.val (n + 1) (Nat.zero_lt_succ n)
    (InjectiveModel.coverComplex_exactAt_succ R family n)

/-- Acyclicity here concerns the actual underlying additive Cech complex;
it makes no assertion that an injective module has injective underlying sheaf. -/
abbrev IsAcyclic (F : SheafOfModules.{max u v} R) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop :=
  CategoryTheory.Sheaf.Cech.FixedTarget.IsAcyclic ((toSheaf R).obj F) B Cov

/-- Injective modules satisfy the existing acyclicity predicate on every cofinal system. -/
theorem isAcyclic_of_injective (F : SheafOfModules.{max u v} R) [Injective F]
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : CofinalSystem J B Cov) : IsAcyclic R F B Cov where
  toCofinalSystem := hCov
  isZero_cechCohomology := by
    intro U cover _ p hp
    exact isZero_cechCohomology_of_injective R cover.family F p hp

/-- Module short exact sequences are exact on every selected Cech complex
when the left term has vanishing Cech obstructions on the controlled objects.
In particular this applies to every cover in a finite cofinal system. -/
theorem shortExact_cechComplex
    {S : ShortComplex (SheafOfModules.{max u v} R)} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic R S.X₁ B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} {cover : Cover.{w} U} (hcover : cover ∈ Cov U) :
    ((S.map (toSheaf R)).map
      (sheafToPresheaf J AddCommGrpCat.{max u v} ⋙
        CategoryTheory.Cech.FixedTarget.cochainFunctor cover.family)).ShortExact := by
  letI : PreservesFiniteColimits (toSheaf.{max u v} R) :=
    SheafOfModules.toSheaf_preservesFiniteColimits R
  exact CategoryTheory.Sheaf.Cech.FixedTarget.IsAcyclic.shortExact_cechComplex
    (hS.map_of_exact (toSheaf R)) hF hsmall hcover

/-- Quotient closure uses acyclicity of the middle module itself. This avoids
the false requirement that forgetting module structure preserve injectives. -/
theorem quotient
    {S : ShortComplex (SheafOfModules.{max u v} R)} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic R S.X₁ B Cov) (hI : IsAcyclic R S.X₂ B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) : IsAcyclic R S.X₃ B Cov where
  toCofinalSystem := hF.toCofinalSystem
  isZero_cechCohomology := by
    intro U cover hcover p hp
    have hI' := hI.isZero_cechCohomology hcover hp
    have hF' := hF.isZero_cechCohomology hcover (Nat.zero_lt_succ p)
    exact ((shortExact_cechComplex R hS hF hsmall hcover).homology_exact₃ p (p + 1)
      (ComplexShape.up_mk p (p + 1) rfl)).isZero_X₂
        (hI'.eq_of_src _ _) (hF'.eq_of_tgt _ _)

/-- Closure for the actual categorical module cokernel, with no chosen quotient
or assumed compatibility isomorphism. The middle term need only be Cech-acyclic. -/
theorem cokernel_of_mono
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    {F I : SheafOfModules.{max u v} R} (f : F ⟶ I) [Mono f]
    (hF : IsAcyclic R F B Cov) (hI : IsAcyclic R I B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) :
    IsAcyclic R (cokernel f) B Cov := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := by change Mono f; infer_instance
      epi_g := by change Epi (cokernel.π f); infer_instance }
  exact quotient R hS hF hI hsmall

/-- The existing quotient theorem specializes to an injective middle term, without
requiring any extra Čech-acyclicity input for that term. -/
theorem quotient_of_injective
    {S : ShortComplex (SheafOfModules.{max u v} R)} (hS : S.ShortExact)
    [Injective S.X₂] {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hF : IsAcyclic R S.X₁ B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) : IsAcyclic R S.X₃ B Cov :=
  quotient R hS hF (isAcyclic_of_injective R S.X₂ hF.toCofinalSystem) hsmall

/-- The actual module cokernel of an embedding into an injective is again acyclic. -/
theorem cokernel_of_mono_of_injective
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{w} U)}
    {F I : SheafOfModules.{max u v} R} (f : F ⟶ I) [Mono f] [Injective I]
    (hF : IsAcyclic R F B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) : IsAcyclic R (cokernel f) B Cov :=
  cokernel_of_mono R f hF (isAcyclic_of_injective R I hF.toCofinalSystem) hsmall

section DimensionShift

variable [HasInjectiveResolutions (SheafOfModules.{max u v} R)]

open CategoryTheory.Functor.RightDerived.ResolutionConnecting

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary module-valued long exact sequence supplies dimension shifting.
At degree zero the hypothesis is epimorphy of the actual evaluation map. -/
theorem isZero_native_succ_of_shortExact
    {S : ShortComplex (SheafOfModules.{max u v} R)} (hS : S.ShortExact)
    [Injective S.X₂] (U : C) (n : ℕ)
    (hzero : Epi ((evaluation R (op U)).map S.g))
    (hprev : 0 < n → IsZero (cohomologyOverObject R S.X₃ U n)) :
    IsZero (cohomologyOverObject R S.X₁ U (n + 1)) := by
  let E := evaluation R (op U)
  let T := (sequence hS).map (E.mapHomologicalComplex (ComplexShape.up ℕ))
  have hT : T.ShortExact := mapped_shortExact hS E
  have hmid : IsZero (T.X₂.homology (n + 1)) :=
    (isZero_cohomologyOverObject_of_injective R S.X₂ U (n + 1)
      (Nat.zero_lt_succ n)).of_iso ((middleResolution hS).isoRightDerivedObj E (n + 1)).symm
  have hδ : hT.δ n (n + 1) rfl = 0 := by
    cases n with
    | zero =>
      let B := middleResolution hS
      let Q := rightResolution (S := S)
      have hBQ : B.ι.f 0 ≫ (projection hS).f 0 = S.g ≫ Q.ι.f 0 := by
        simpa [B, Q, middleResolution, augmentationMap, projection] using
          augmentation_right hS
      have hnat : E.map S.g ≫ (E.toRightDerivedZero.app S.X₃ ≫
          (Q.isoRightDerivedObj E 0).hom) =
          (E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom) ≫
            HomologicalComplex.homologyMap T.g 0 := by
        rw [← Category.assoc, E.toRightDerivedZero.naturality, Category.assoc,
          InjectiveResolution.isoRightDerivedObj_hom_naturality
            S.g B Q (projection hS) hBQ E 0]
        simp only [Category.assoc]
        rfl
      letI := hzero
      haveI : Epi ((E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom) ≫
          HomologicalComplex.homologyMap T.g 0) := by
        rw [← hnat]
        infer_instance
      haveI : Epi (HomologicalComplex.homologyMap T.g 0) :=
        epi_of_epi (E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom)
          (HomologicalComplex.homologyMap T.g 0)
      exact (cancel_epi (HomologicalComplex.homologyMap T.g 0)).1
        (by simpa using hT.comp_δ 0 1 rfl)
    | succ n =>
      exact ((hprev (Nat.zero_lt_succ n)).of_iso
        ((rightResolution (S := S)).isoRightDerivedObj E (n + 1)).symm).eq_of_src _ _
  exact ((hT.homology_exact₁ n (n + 1) rfl).isZero_X₂ hδ
    (hmid.eq_of_tgt _ _)).of_iso
      ((leftResolution (S := S)).isoRightDerivedObj E (n + 1))

/-- Cofinal Čech acyclicity implies vanishing of the ordinary right-derived
module evaluation functor. The resolution and the long exact sequence stay in
module sheaves throughout. -/
theorem isZero_cohomologyOverObject
    {F : SheafOfModules.{max u v} R} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)} (hF : IsAcyclic R F B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} (hU : U ∈ B) {p : ℕ} (hp : 0 < p) :
    IsZero (cohomologyOverObject R F U p) := by
  letI : PreservesFiniteColimits (toSheaf.{max u v} R) :=
    SheafOfModules.toSheaf_preservesFiniteColimits R
  suffices h : ∀ n : ℕ, ∀ G : SheafOfModules.{max u v} R,
      IsAcyclic R G B Cov → IsZero (cohomologyOverObject R G U (n + 1)) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact h n F hF
  intro n
  induction n with
  | zero =>
    intro G hG
    let f := (injectiveResolution G).ι.f 0
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := (injectiveResolution G).injective 0
    letI := hsmall U hU
    have hepi : Epi ((evaluation R (op U)).map S.g) :=
      (ModuleCat.epi_iff_surjective _).2
        (CategoryTheory.Sheaf.Cech.FixedTarget.IsAcyclic.surjective_right
          (hS.map_of_exact (toSheaf R)) hG hU)
    exact isZero_native_succ_of_shortExact R hS U 0 hepi
      (fun h ↦ (Nat.lt_irrefl 0 h).elim)
  | succ n ih =>
    intro G hG
    let f := (injectiveResolution G).ι.f 0
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := (injectiveResolution G).injective 0
    letI := hsmall U hU
    have hepi : Epi ((evaluation R (op U)).map S.g) :=
      (ModuleCat.epi_iff_surjective _).2
        (CategoryTheory.Sheaf.Cech.FixedTarget.IsAcyclic.surjective_right
          (hS.map_of_exact (toSheaf R)) hG hU)
    exact isZero_native_succ_of_shortExact R hS U (n + 1) hepi
      (fun _ ↦ ih S.X₃ (quotient_of_injective R hS hG hsmall))

end DimensionShift

end SheafOfModules.CofinalCech
