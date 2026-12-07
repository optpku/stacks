module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.Order.Induced
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Colimit

/-!
# Admissible finite supports on a base change

The small preorder of locally closed subsets of `|X_V|` whose reduced induced
scheme is finite over `V`, together with an ambient open in which the subset is
closed. This is the index category of `colim_Z H_Z(F)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]

/-- An admissible locally closed subset of `|X_V|`, together with an ambient open
in which it is closed, whose reduced induced scheme is finite over `V`. -/
structure AdmissiblePresentation (V : Y.Etale) where
  /-- The locally closed subset `Z ⊂ |X_V|`. -/
  subset : LocallyCloseds (baseChangeScheme f V)
  /-- An open of `X_V` containing `Z` as a closed subset. -/
  ambient : (baseChangeScheme f V).Opens
  /-- `Z` is contained in the ambient open. -/
  subset_le_ambient : (subset : Set (baseChangeScheme f V)) ⊆ ambient
  /-- `Z` is closed in the ambient open. -/
  isClosed_in_ambient :
    IsClosed (ambient.ι ⁻¹' (subset : Set (baseChangeScheme f V)))
  /-- The reduced induced scheme of `Z` is finite over `V`. -/
  [toBase_isFinite :
    IsFinite (LocallyClosedReduction.ι subset ≫ baseChangeToBase f V)]

/-- A finite reduced support presentation determines a canonical finite-support index. -/
def AdmissiblePresentation.toIndex {V : Y.Etale} (A : AdmissiblePresentation f V) :
    FiniteSupportColimit.Index f V :=
  ⟨(A.subset, OrderDual.toDual A.ambient),
    ⟨⟨LocallyClosedReduction.scheme A.subset, LocallyClosedReduction.ι A.subset,
      inferInstance, A.toBase_isFinite, LocallyClosedReduction.range_ι A.subset⟩,
      A.subset_le_ambient, A.isClosed_in_ambient⟩⟩

/-- Finite reduced support presentations ordered through their canonical support indices. -/
abbrev Admissible (V : Y.Etale) :=
  Order.Induced (AdmissiblePresentation.toIndex f (V := V))

set_option backward.isDefEq.respectTransparency false in
/-- The reduced induced support maps canonically into any immersion with that image.
It is the reduced closed subscheme of the given presentation, even if the latter
has nilpotents. -/
def reducedSupportToPresentation {W T : Scheme.{u}} (i : T ⟶ W) [IsImmersion i] :
    LocallyClosedReduction.scheme ⟨Set.range i, i.isLocallyClosed_range⟩ ⟶ T :=
  IsClosedImmersion.lift i.liftCoborder
    (LocallyClosedReduction.ιToAmbientOpen ⟨Set.range i, i.isLocallyClosed_range⟩) (by
      have h : i.liftCoborder.ker ≤
          LocallyClosedReduction.ideal ⟨Set.range i, i.isLocallyClosed_range⟩ := by
        apply IdealSheafData.le_support_iff_le_vanishingIdeal.mp
        intro x hx
        obtain ⟨t, ht⟩ := hx
        have heq : i.liftCoborder t = x := by
          apply i.coborderRange.ι.isEmbedding.injective
          exact (congrArg (fun k : T ⟶ W ↦ k t) i.liftCoborder_ι).trans ht
        rw [← heq]
        exact i.liftCoborder.range_subset_ker_support ⟨t, rfl⟩
      exact h.trans (IdealSheafData.ker_subschemeι _).ge)

set_option backward.isDefEq.respectTransparency false in
/-- The reduced closed support inclusion commutes with the immersion into the ambient scheme. -/
@[reassoc (attr := simp)]
theorem reducedSupportToPresentation_ι {W T : Scheme.{u}}
    (i : T ⟶ W) [IsImmersion i] :
    reducedSupportToPresentation i ≫ i =
      LocallyClosedReduction.ι ⟨Set.range i, i.isLocallyClosed_range⟩ := by
  calc
    reducedSupportToPresentation i ≫ i =
        reducedSupportToPresentation i ≫ (i.liftCoborder ≫ i.coborderRange.ι) :=
      congrArg (fun k : T ⟶ W ↦ reducedSupportToPresentation i ≫ k)
        i.liftCoborder_ι.symm
    _ = LocallyClosedReduction.ι ⟨Set.range i, i.isLocallyClosed_range⟩ := by
      rw [← Category.assoc, reducedSupportToPresentation, IsClosedImmersion.lift_fac]
      rfl

/-- Reduction preserves the points of an immersed support. -/
theorem reducedSupportToPresentation_surjective {W T : Scheme.{u}}
    (i : T ⟶ W) [IsImmersion i] :
    Function.Surjective (reducedSupportToPresentation i) := by
  intro t
  have ht : i t ∈ Set.range
      (LocallyClosedReduction.ι ⟨Set.range i, i.isLocallyClosed_range⟩) := by
    rw [LocallyClosedReduction.range_ι]
    exact ⟨t, rfl⟩
  obtain ⟨z, hz⟩ := ht
  refine ⟨z, i.isEmbedding.injective ?_⟩
  simpa only [← Scheme.Hom.comp_apply, reducedSupportToPresentation_ι] using hz

/-- Passing from an immersed scheme to its reduced induced support is a closed immersion. -/
theorem reducedSupportToPresentation_isClosedImmersion {W T : Scheme.{u}}
    (i : T ⟶ W) [IsImmersion i] :
    IsClosedImmersion (reducedSupportToPresentation i) := by
  have : IsImmersion (reducedSupportToPresentation i ≫ i) := by
    rw [reducedSupportToPresentation_ι]
    infer_instance
  have : IsImmersion (reducedSupportToPresentation i) := .of_comp _ i
  apply IsClosedImmersion.of_isPreimmersion
  rw [Set.range_eq_univ.mpr (reducedSupportToPresentation_surjective i)]
  exact isClosed_univ

/-- Eligibility of a locally closed support is equivalent to finiteness of its reduced
induced scheme over the base. -/
theorem eligible_iff_isFinite (V : Y.Etale)
    (Z : LocallyCloseds (baseChangeScheme f V)) :
    FiniteSupportColimit.Eligible f V Z ↔
      IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V) := by
  constructor
  · rintro ⟨T, i, hi, hfin, hZ⟩
    letI := hi
    letI := hfin
    have heq : Z = ⟨Set.range i, i.isLocallyClosed_range⟩ := by
      apply Subtype.ext
      exact hZ.symm
    subst Z
    letI := reducedSupportToPresentation_isClosedImmersion i
    rw [← reducedSupportToPresentation_ι, Category.assoc]
    infer_instance
  · intro h
    exact ⟨_, LocallyClosedReduction.ι Z, inferInstance, h,
      LocallyClosedReduction.range_ι Z⟩

/-- Recover the reduced support presentation from a canonical finite-support index. -/
def Admissible.ofIndex {V : Y.Etale} (A : FiniteSupportColimit.Index f V) :
    Admissible f V where
  subset := A.subset
  ambient := A.ambient
  subset_le_ambient := A.subset_le_ambient
  isClosed_in_ambient := A.isClosed_in_ambient
  toBase_isFinite := (eligible_iff_isFinite f V A.subset).mp A.spec.1

/-- Reduced support presentations and canonical finite-support indices have the same data. -/
def Admissible.toIndexEquiv (V : Y.Etale) :
    Admissible f V ≃ FiniteSupportColimit.Index f V where
  toFun := AdmissiblePresentation.toIndex f
  invFun := Admissible.ofIndex f
  left_inv A := by cases A; rfl
  right_inv A := by cases A; rfl

/-- The functor sending a reduced support presentation to its canonical index. -/
def Admissible.toIndexFunctor (V : Y.Etale) :
    Admissible f V ⥤ FiniteSupportColimit.Index f V where
  obj := AdmissiblePresentation.toIndex f
  map h := CategoryTheory.homOfLE (leOfHom h)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Build an admissible support from a locally closed subset finite over `V` and
an ambient open in which it is closed. -/
def Admissible.of {V : Y.Etale} (Z : LocallyCloseds (baseChangeScheme f V))
    (U : (baseChangeScheme f V).Opens)
    (h_subset : (Z : Set (baseChangeScheme f V)) ⊆ U)
    (h_closed : IsClosed (U.ι ⁻¹' (Z : Set (baseChangeScheme f V))))
    [IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V)] :
    Admissible f V where
  subset := Z
  ambient := U
  subset_le_ambient := h_subset
  isClosed_in_ambient := h_closed
  toBase_isFinite := inferInstance

/-- The smart constructor records the given locally closed subset and ambient
open. -/
theorem Admissible.of_subset {V : Y.Etale} (Z : LocallyCloseds (baseChangeScheme f V))
    (U : (baseChangeScheme f V).Opens)
    (h_subset : (Z : Set (baseChangeScheme f V)) ⊆ U)
    (h_closed : IsClosed (U.ι ⁻¹' (Z : Set (baseChangeScheme f V))))
    [IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V)] :
    (Admissible.of f Z U h_subset h_closed).subset = Z ∧
      (Admissible.of f Z U h_subset h_closed).ambient = U :=
  ⟨rfl, rfl⟩

/-- An admissible support records a locally closed subset of `|X_V|` finite over
`V` and closed in the chosen ambient open. -/
theorem Admissible.spec {V : Y.Etale} (A : Admissible f V) :
    (A.subset : Set (baseChangeScheme f V)) ⊆ A.ambient ∧
      IsClosed (A.ambient.ι ⁻¹' (A.subset : Set (baseChangeScheme f V))) ∧
      IsFinite (LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V) :=
  ⟨A.subset_le_ambient, A.isClosed_in_ambient, A.toBase_isFinite⟩

/-- A locally closed subset is contained in its coborder ambient open. -/
theorem subset_le_ambientOpen {W : Scheme.{u}} (Z : LocallyCloseds W) :
    (Z : Set W) ⊆ LocallyClosedReduction.ambientOpen Z :=
  subset_coborder

/-- A locally closed subset is closed in its coborder ambient open. -/
theorem isClosed_in_ambientOpen {W : Scheme.{u}} (Z : LocallyCloseds W) :
    IsClosed ((LocallyClosedReduction.ambientOpen Z).ι ⁻¹' (Z : Set W)) :=
  isClosed_preimage_val_coborder

/-- The admissible support with coborder ambient open. -/
def Admissible.ofSubset {V : Y.Etale} (Z : LocallyCloseds (baseChangeScheme f V))
    [IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V)] :
    Admissible f V :=
  Admissible.of f Z (LocallyClosedReduction.ambientOpen Z)
    (subset_le_ambientOpen Z) (isClosed_in_ambientOpen Z)

/-- The coborder presentation uses the given locally closed subset and its
ambient open. -/
theorem Admissible.ofSubset_spec {V : Y.Etale}
    (Z : LocallyCloseds (baseChangeScheme f V))
    [IsFinite (LocallyClosedReduction.ι Z ≫ baseChangeToBase f V)] :
    (Admissible.ofSubset f Z).subset = Z ∧
      (Admissible.ofSubset f Z).ambient = LocallyClosedReduction.ambientOpen Z :=
  ⟨rfl, rfl⟩

/-- The admissible support associated to a finite-support pair `(Z, s)`. -/
def Admissible.ofTerm {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {V : Y.Etale} (t : FiniteSupportTerm f F V) : Admissible f V :=
  Admissible.ofIndex f (FiniteSupportColimit.Index.ofTerm t)

/-- The admissible support of a finite-support pair records its locally closed
subset and ambient open. -/
theorem Admissible.ofTerm_subset {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {V : Y.Etale} (t : FiniteSupportTerm f F V) :
    (Admissible.ofTerm f t).subset = t.locallyClosedSubset ∧
      (Admissible.ofTerm f t).ambient = t.ambient :=
  ⟨rfl, rfl⟩

/-- The preorder on admissible supports is subset inclusion of supports and
reverse inclusion of ambient opens. -/
theorem Admissible.le_iff {V : Y.Etale} (A B : Admissible f V) :
    A ≤ B ↔
      (A.subset : Set (baseChangeScheme f V)) ⊆ B.subset ∧ B.ambient ≤ A.ambient :=
  Iff.rfl

/-- The scheme morphism `X_{V'} ⟶ X_V` induced by a morphism of étale
`Y`-schemes. -/
def baseChangeSchemeMap {V' V : Y.Etale} (g : V' ⟶ V) :
    baseChangeScheme f V' ⟶ baseChangeScheme f V :=
  ((smallEtalePullback f).map g).left

/-- Base change of étale `Y`-schemes acts on `X_V` by the underlying morphism of
`smallEtalePullback`. -/
theorem baseChangeSchemeMap_eq {V' V : Y.Etale} (g : V' ⟶ V) :
    baseChangeSchemeMap f g = ((smallEtalePullback f).map g).left :=
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [LocallyQuasiFinite f] in
/-- The maps of the ambient base changes form the expected Cartesian square. -/
theorem baseChangeSchemeMap_isPullback {V' V : Y.Etale} (g : V' ⟶ V) :
    IsPullback (baseChangeToBase f V') (baseChangeSchemeMap f g)
      g.left (baseChangeToBase f V) := by
  have hfst : baseChangeSchemeMap f g ≫ baseChangeToBase f V =
      baseChangeToBase f V' ≫ g.left := pullback.lift_fst _ _ _
  have hsnd : baseChangeSchemeMap f g ≫ baseChangeToSource f V =
      baseChangeToSource f V' := pullback.lift_snd _ _ _
  apply IsPullback.of_bot _ hfst.symm (IsPullback.of_hasPullback V.hom f)
  change IsPullback (baseChangeToBase f V')
    (baseChangeSchemeMap f g ≫ baseChangeToSource f V) (g.left ≫ V.hom) f
  rw [hsnd]
  have hg : g.left ≫ V.hom = V'.hom := g.w
  rw [hg]
  exact IsPullback.of_hasPullback V'.hom f

omit [LocallyQuasiFinite f] in
/-- Eligibility is preserved by inverse image in the étale base. The witness is
scheme-theoretic base change of the original immersion, before reduction. -/
theorem eligible_preimage {V' V : Y.Etale} (g : V' ⟶ V)
    (Z : LocallyCloseds (baseChangeScheme f V))
    (hZ : FiniteSupportColimit.Eligible f V Z) :
    FiniteSupportColimit.Eligible f V'
      ⟨baseChangeSchemeMap f g ⁻¹' Z,
        Z.property.preimage (baseChangeSchemeMap f g).continuous⟩ := by
  obtain ⟨T, i, hi, hfin, hrange⟩ := hZ
  letI := hi
  refine ⟨pullback i (baseChangeSchemeMap f g),
    pullback.snd i (baseChangeSchemeMap f g), inferInstance, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback i (baseChangeSchemeMap f g)).paste_vert
        (baseChangeSchemeMap_isPullback f g).flip) hfin
  · rw [Scheme.Pullback.range_snd, hrange]

/-- Inverse image of an admissible support along `X_{V'} ⟶ X_V`. -/
def Admissible.pullback {V' V : Y.Etale} (g : V' ⟶ V) (A : Admissible f V) :
    Admissible f V' where
  subset := ⟨baseChangeSchemeMap f g ⁻¹' A.subset,
    A.subset.property.preimage (baseChangeSchemeMap f g).continuous⟩
  ambient := baseChangeSchemeMap f g ⁻¹ᵁ A.ambient
  subset_le_ambient := fun _ hx ↦ A.subset_le_ambient hx
  isClosed_in_ambient := by
    exact A.isClosed_in_ambient.preimage
      (((baseChangeSchemeMap f g).continuous.comp continuous_subtype_val).subtype_mk
        (fun x ↦ x.property))
  toBase_isFinite :=
    (eligible_iff_isFinite f V' _).mp
      (eligible_preimage f g A.subset
        ((eligible_iff_isFinite f V _).mpr A.toBase_isFinite))

/-- The inverse-image support is exactly the image of the scheme-theoretic
base change of the original reduced support. Its reduced induced structure maps
into this base change by `reducedSupportToPresentation`, a closed immersion;
no claim that arbitrary base change preserves reducedness is needed. -/
theorem Admissible.pullback_subset_range {V' V : Y.Etale} (g : V' ⟶ V)
    (A : Admissible f V) :
    ((Admissible.pullback f g A).subset : Set (baseChangeScheme f V')) =
      Set.range (pullback.snd (LocallyClosedReduction.ι A.subset)
        (baseChangeSchemeMap f g)) := by
  rw [Scheme.Pullback.range_snd, LocallyClosedReduction.range_ι]
  rfl

/-- Pullback of admissible supports is monotone. -/
theorem Admissible.pullback_mono {V' V : Y.Etale} (g : V' ⟶ V)
    {A B : Admissible f V} (h : A ≤ B) :
    Admissible.pullback f g A ≤ Admissible.pullback f g B :=
  ⟨fun _ hx ↦ h.1 hx, fun _ hx ↦ h.2 hx⟩

/-- The functor on admissible supports induced by inverse image along
`X_{V'} ⟶ X_V`. -/
def Admissible.pullbackFunctor {V' V : Y.Etale} (g : V' ⟶ V) :
    Admissible f V ⥤ Admissible f V' where
  obj := Admissible.pullback f g
  map h := homOfLE (Admissible.pullback_mono f g (leOfHom h))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The pullback functor acts by inverse image of admissible supports. -/
theorem Admissible.pullbackFunctor_obj {V' V : Y.Etale} (g : V' ⟶ V)
    (A : Admissible f V) :
    (Admissible.pullbackFunctor f g).obj A = Admissible.pullback f g A :=
  rfl

end FiniteSupport
end AlgebraicGeometry.Scheme.Etale

end
