module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.DimensionOne
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.ClosedSubscheme
import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch
public import ReasLib.Topology.KrullDimension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
import ReasLib.FieldTheory.Separable.Generated.Properties

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k]

namespace RationalTail

/-- The ideal sheaf of a selected reduced irreducible component. -/
noncomputable def componentIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X.left.irreducibleComponentClosed Z)

/-- The scheme-theoretic closure ideal of the open complement of a component. -/
noncomputable def complementIdeal (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : X.left.IdealSheafData :=
  schemeTheoreticClosureIdeal (componentIdeal X Z).openComplement

/-- The scheme-theoretic intersection of a component and the closure of its complement. -/
noncomputable abbrev intersection (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : Scheme :=
  Scheme.schemeTheoreticIntersection (componentIdeal X Z) (complementIdeal X Z)

/-- The selected component, regarded as a scheme over the base field. -/
noncomputable abbrev componentOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk ((componentIdeal X Z).subschemeι ≫ X.hom)

/-- The closure of the open complement, regarded as a scheme over the base field. -/
noncomputable abbrev complementOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk ((complementIdeal X Z).subschemeι ≫ X.hom)

/-- The canonical map from the intersection into the selected component. -/
noncomputable abbrev toComponent (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    intersection X Z ⟶ (componentIdeal X Z).subscheme :=
  Scheme.IdealSheafData.inclusion (le_sup_left : componentIdeal X Z ≤
    componentIdeal X Z ⊔ complementIdeal X Z)

/-- The canonical map from the intersection into the complementary closure. -/
noncomputable abbrev toComplement (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) :
    intersection X Z ⟶ (complementIdeal X Z).subscheme :=
  Scheme.IdealSheafData.inclusion (le_sup_right : complementIdeal X Z ≤
    componentIdeal X Z ⊔ complementIdeal X Z)

/-- The scheme-theoretic intersection, regarded as a scheme over the base field. -/
noncomputable abbrev intersectionOver (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) : SchemeOverField k :=
  Over.mk (toComponent X Z ≫ (componentIdeal X Z).subschemeι ≫ X.hom)

/-- Evaluation of component global functions at a point of the intersection. -/
noncomputable def attachmentEvaluation (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z) :
    Γ((componentIdeal X Z).subscheme, ⊤) →+*
      (intersection X Z).residueField x :=
  ((toComponent X Z).residueFieldMap x).hom.comp
    ((componentIdeal X Z).subscheme.Γevaluation ((toComponent X Z) x)).hom

/-- The ring equivalence induced by bijective evaluation at an intersection point. -/
noncomputable def evaluationEquiv (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z)
    (h_eval : Function.Bijective (attachmentEvaluation X Z x)) :
    Γ((componentIdeal X Z).subscheme, ⊤) ≃+* (intersection X Z).residueField x :=
  RingEquiv.ofBijective (attachmentEvaluation X Z x) h_eval

/-- The underlying ring homomorphism of the evaluation equivalence is evaluation. -/
theorem evaluationEquiv_toRingHom (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z)
    (h_eval : Function.Bijective (attachmentEvaluation X Z x)) :
    (evaluationEquiv X Z x h_eval).toRingHom = attachmentEvaluation X Z x := rfl

/-- The canonical map from the selected component to the complementary closure. -/
noncomputable def canonicalCollapse (X : SchemeOverField k)
    (Z : irreducibleComponents X.left) (x : intersection X Z)
    (h_eval : Function.Bijective (attachmentEvaluation X Z x)) :
    (componentIdeal X Z).subscheme ⟶ (complementIdeal X Z).subscheme :=
  (componentIdeal X Z).subscheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (evaluationEquiv X Z x h_eval).symm.toRingHom) ≫
    (intersection X Z).fromSpecResidueField x ≫
    toComplement X Z

end RationalTail

open RationalTail

/-- The explicit data defining a rational tail on a scheme over a field. -/
structure RationalTail (X : SchemeOverField k) where
  /-- The selected irreducible component. -/
  component : irreducibleComponents X.left
  /-- The attachment point in the scheme-theoretic intersection. -/
  attachment : intersection X component
  /-- The attachment point is closed in the scheme-theoretic intersection. -/
  attachment_closed : attachment ∈ closedPoints (intersection X component)
  /-- The scheme-theoretic closure of the complement is nonempty. -/
  complement_nonempty : Nonempty (complementIdeal X component).subscheme
  /-- The attachment point is the unique point of the intersection. -/
  intersection_unique : ∀ y : intersection X component, y = attachment
  /-- The scheme-theoretic intersection is reduced. -/
  intersection_reduced : IsReduced (intersection X component)
  /-- Component global functions evaluate bijectively at the attachment. -/
  evaluation_bijective : Function.Bijective (attachmentEvaluation X component attachment)
  /-- The first cohomology of the component structure sheaf vanishes. -/
  genus_zero : Scheme.Hom.cohomologyFinrank (componentOver X component).hom
      (SheafOfModules.unit (componentOver X component).left.ringCatSheaf) 1 = 0

namespace RationalTail

/-- Build a rational tail from explicit component and attachment data. -/
noncomputable def ofComponent
    (X : SchemeOverField k) (Z : irreducibleComponents X.left)
    (x : intersection X Z)
    (h_closed : x ∈ closedPoints (intersection X Z))
    (h_nonempty : Nonempty (complementIdeal X Z).subscheme)
    (h_unique : ∀ y : intersection X Z, y = x)
    (h_reduced : IsReduced (intersection X Z))
    (h_eval : Function.Bijective (attachmentEvaluation X Z x))
    (h_genus : Scheme.Hom.cohomologyFinrank (componentOver X Z).hom
      (SheafOfModules.unit (componentOver X Z).left.ringCatSheaf) 1 = 0) :
    RationalTail X :=
  { component := Z
    attachment := x
    attachment_closed := h_closed
    complement_nonempty := h_nonempty
    intersection_unique := h_unique
    intersection_reduced := h_reduced
    evaluation_bijective := h_eval
    genus_zero := h_genus }

/-- The component collapse selected by a rational tail. -/
noncomputable def collapse {X : SchemeOverField k} (T : RationalTail X) :
    (componentIdeal X T.component).subscheme ⟶ (complementIdeal X T.component).subscheme :=
  canonicalCollapse X T.component T.attachment T.evaluation_bijective

/-- The attachment point, viewed as a point of the ambient scheme. -/
noncomputable def attachmentPoint {X : SchemeOverField k}
    (T : RationalTail X) : X.left :=
  (toComponent X T.component ≫ (componentIdeal X T.component).subschemeι) T.attachment

/-- The selected intersection point maps to a closed point of the ambient scheme. -/
theorem attachmentPoint_closed {X : SchemeOverField k} (T : RationalTail X) :
    T.attachmentPoint ∈ closedPoints X.left := by
  have h := (componentIdeal X T.component ⊔ complementIdeal X T.component).subschemeι.isClosedEmbedding
  have hx := T.attachment_closed
  rw [← h.preimage_closedPoints] at hx
  simpa [attachmentPoint, toComponent, Scheme.IdealSheafData.inclusion_subschemeι] using hx

/-- The canonical residue-field comparison from the ambient attachment point to the
intersection residue field. -/
noncomputable def attachmentResidueFieldMap {X : SchemeOverField k}
    (T : RationalTail X) :
    X.left.residueField T.attachmentPoint →+*
      (intersection X T.component).residueField T.attachment :=
  ((toComponent X T.component ≫ (componentIdeal X T.component).subschemeι).residueFieldMap
    T.attachment).hom

/-- The residue-field comparison is an isomorphism at the unique reduced attachment point. -/
theorem attachmentResidueFieldMap_bijective {X : SchemeOverField k}
    (T : RationalTail X) :
    Function.Bijective T.attachmentResidueFieldMap := by
  refine ⟨T.attachmentResidueFieldMap.injective, ?_⟩
  let f := toComponent X T.component ≫ (componentIdeal X T.component).subschemeι
  have hf : f = (componentIdeal X T.component ⊔ complementIdeal X T.component).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  haveI : SurjectiveOnStalks f := hf.symm ▸ inferInstance
  intro y
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := f.stalkMap_surjective T.attachment s
  refine ⟨IsLocalRing.residue _ r, ?_⟩
  change IsLocalRing.residue _ ((f.stalkMap T.attachment).hom r) = _
  rw [hr]

/-- The unique reduced attachment intersection satisfies its defining specification. -/
theorem intersection_spec {X : SchemeOverField k} (T : RationalTail X) :
    (∀ y : intersection X T.component, y = T.attachment) ∧
      IsReduced (intersection X T.component) :=
  ⟨T.intersection_unique, T.intersection_reduced⟩

/-- The component evaluation and genus-zero conditions satisfy their defining specification. -/
theorem cohomology_spec {X : SchemeOverField k} (T : RationalTail X) :
    Function.Bijective (attachmentEvaluation X T.component T.attachment) ∧
      Scheme.Hom.cohomologyFinrank (componentOver X T.component).hom
        (SheafOfModules.unit (componentOver X T.component).left.ringCatSheaf) 1 = 0 :=
  ⟨T.evaluation_bijective, T.genus_zero⟩

/-- A reduced scheme is the scheme-theoretic union of a rational tail and its complement. -/
theorem union_eq_bot {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    componentIdeal X T.component ⊓ complementIdeal X T.component = ⊥ := by
  apply Scheme.IdealSheafData.support_eq_top_iff.mp
  apply top_unique
  intro x _
  by_cases hx : x ∈ (componentIdeal X T.component).support
  · exact Scheme.IdealSheafData.support_antitone inf_le_left hx
  · apply Scheme.IdealSheafData.support_antitone inf_le_right
    exact ((componentIdeal X T.component).openComplement.ι).range_subset_ker_support ⟨⟨x, hx⟩, rfl⟩

/-- The component collapse agrees with the complementary inclusion on the intersection. -/
theorem collapse_compatibility {X : SchemeOverField k} (T : RationalTail X) :
    toComponent X T.component ≫ T.collapse = toComplement X T.component := by
  let S := intersection X T.component
  let g := S.fromSpecResidueField T.attachment
  haveI : IsReduced S := T.intersection_reduced
  haveI : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp T.attachment_closed
  haveI : Surjective g := ⟨by
    intro y
    refine ⟨IsLocalRing.closedPoint (S.residueField T.attachment), ?_⟩
    simpa [g] using (T.intersection_unique y).symm⟩
  haveI : IsIso g := isIso_of_isClosedImmersion_of_surjective g
  have h : (g ≫ toComponent X T.component) ≫
      (componentIdeal X T.component).subscheme.toSpecΓ =
      Spec.map (CommRingCat.ofHom
        (attachmentEvaluation X T.component T.attachment)) := by
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
    simp only [Scheme.fromSpecResidueField, Category.assoc,
      Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
    rfl
  apply (cancel_epi g).mp
  change g ≫ toComponent X T.component ≫
    ((componentIdeal X T.component).subscheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (evaluationEquiv X T.component T.attachment T.evaluation_bijective).symm.toRingHom) ≫
      g ≫ toComplement X T.component) = g ≫ toComplement X T.component
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h,
    ← Spec.map_comp]
  have he : CommRingCat.ofHom
      (evaluationEquiv X T.component T.attachment T.evaluation_bijective).symm.toRingHom ≫
      CommRingCat.ofHom (attachmentEvaluation X T.component T.attachment) = 𝟙 _ := by
    ext a
    exact (evaluationEquiv X T.component T.attachment T.evaluation_bijective).apply_symm_apply a
  rw (transparency := .default) [he, Spec.map_id, Category.id_comp]

/-- The canonical comparison from the ambient scheme to its scheme-theoretic union. -/
noncomputable def toUnion {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    X.left ⟶ Scheme.schemeTheoreticUnion (componentIdeal X T.component)
      (complementIdeal X T.component) :=
  (inv ((Scheme.IdealSheafData.subschemeι (⊥ : X.left.IdealSheafData)))) ≫
    eqToHom (congrArg Scheme.IdealSheafData.subscheme T.union_eq_bot).symm

private theorem subschemeι_eqToHom {S : Scheme.{u}} {I J : S.IdealSheafData}
    (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ J.subschemeι = I.subschemeι := by
  subst J
  simp

/-- The comparison to the union is inverse to its closed immersion. -/
theorem toUnion_subschemeι {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    T.toUnion ≫ (componentIdeal X T.component ⊓ complementIdeal X T.component).subschemeι =
      𝟙 X.left := by
  unfold toUnion
  rw [Category.assoc, subschemeι_eqToHom T.union_eq_bot.symm]
  simp

/-- Inclusions of closed subschemes into the union agree with the ambient inclusions. -/
theorem subschemeι_toUnion {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) {I : X.left.IdealSheafData}
    (h : componentIdeal X T.component ⊓ complementIdeal X T.component ≤ I) :
    I.subschemeι ≫ T.toUnion = Scheme.IdealSheafData.inclusion h := by
  apply (cancel_mono
    (componentIdeal X T.component ⊓ complementIdeal X T.component).subschemeι).mp
  simp only [Category.assoc, toUnion_subschemeι, Category.comp_id,
    Scheme.IdealSheafData.inclusion_subschemeι]

/-- The underlying scheme map of the rational-tail contraction. -/
noncomputable def contractionUnderlying {X : SchemeOverField k}
    [IsReduced X.left] (T : RationalTail X) :
    X.left ⟶ (complementIdeal X T.component).subscheme :=
  T.toUnion ≫
    (schemeTheoreticUnion_isPushout (componentIdeal X T.component)
      (complementIdeal X T.component)).desc T.collapse (𝟙 _) T.collapse_compatibility

/-- The contraction is the unique map with the identity and collapse restrictions. -/
theorem contraction_unique {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X)
    {f : X.left ⟶ (complementIdeal X T.component).subscheme}
    (h_complement : (complementIdeal X T.component).subschemeι ≫ f = 𝟙 _)
    (h_component : (componentIdeal X T.component).subschemeι ≫ f = T.collapse) :
    f = T.contractionUnderlying := by
  let U := componentIdeal X T.component ⊓ complementIdeal X T.component
  haveI : IsIso U.subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot U).mpr T.union_eq_bot
  have hU : U.subschemeι ≫ T.toUnion = 𝟙 _ := by
    apply (cancel_mono U.subschemeι).mp
    change U.subschemeι ≫ (T.toUnion ≫ U.subschemeι) = U.subschemeι
    rw [T.toUnion_subschemeι, Category.comp_id]
  apply (cancel_epi U.subschemeι).mp
  apply (schemeTheoreticUnion_isPushout
    (componentIdeal X T.component) (complementIdeal X T.component)).hom_ext
  · rw [contractionUnderlying, ← Category.assoc U.subschemeι T.toUnion, hU,
      Category.id_comp, ← Category.assoc,
      Scheme.IdealSheafData.inclusion_subschemeι, h_component]
    exact ((schemeTheoreticUnion_isPushout
      (componentIdeal X T.component) (complementIdeal X T.component)).inl_desc _ _ _).symm
  · rw [contractionUnderlying, ← Category.assoc U.subschemeι T.toUnion, hU,
      Category.id_comp, ← Category.assoc,
      Scheme.IdealSheafData.inclusion_subschemeι, h_complement]
    exact ((schemeTheoreticUnion_isPushout
      (componentIdeal X T.component) (complementIdeal X T.component)).inr_desc _ _ _).symm

private theorem component_hom_ext_toSpec {X : SchemeOverField k} (T : RationalTail X)
    {R : Type u} [CommRing R]
    {f g : (componentIdeal X T.component).subscheme ⟶ Spec (CommRingCat.of R)}
    (h : toComponent X T.component ≫ f = toComponent X T.component ≫ g) : f = g := by
  let e := CommRingCat.ofHom (attachmentEvaluation X T.component T.attachment)
  haveI : Mono e := ConcreteCategory.mono_of_injective e T.evaluation_bijective.1
  have he : e = (toComponent X T.component).appTop ≫
      (intersection X T.component).Γevaluation T.attachment :=
    Scheme.Γevaluation_naturality (toComponent X T.component) T.attachment
  apply ext_to_Spec
  apply (cancel_mono e).mp
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ e =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop ≫ e
  rw [he]
  simpa only [Scheme.Hom.comp_appTop, Category.assoc] using
    congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ a.appTop ≫
      (intersection X T.component).Γevaluation T.attachment) h

/-- The contraction is a morphism over the base field. -/
theorem contraction_overBase {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    T.contractionUnderlying ≫ (complementIdeal X T.component).subschemeι ≫ X.hom = X.hom := by
  have hc : T.collapse ≫ (complementIdeal X T.component).subschemeι ≫ X.hom =
      (componentIdeal X T.component).subschemeι ≫ X.hom := by
    apply component_hom_ext_toSpec T
    simp only [← Category.assoc, collapse_compatibility, toComponent, toComplement,
      Scheme.IdealSheafData.inclusion_subschemeι]
  have hd : (schemeTheoreticUnion_isPushout
        (componentIdeal X T.component) (complementIdeal X T.component)).desc
        T.collapse (𝟙 _) T.collapse_compatibility ≫
      (complementIdeal X T.component).subschemeι ≫ X.hom =
      (componentIdeal X T.component ⊓ complementIdeal X T.component).subschemeι ≫ X.hom := by
    apply (schemeTheoreticUnion_isPushout
      (componentIdeal X T.component) (complementIdeal X T.component)).hom_ext
    · simpa only [← Category.assoc, IsPushout.inl_desc,
        Scheme.IdealSheafData.inclusion_subschemeι] using hc
    · simp only [← Category.assoc, IsPushout.inr_desc, Category.id_comp,
        Scheme.IdealSheafData.inclusion_subschemeι]
  unfold contractionUnderlying
  rw [Category.assoc, hd, ← Category.assoc, T.toUnion_subschemeι, Category.id_comp]

/-- The canonical morphism over the base field contracts the selected component onto its
scheme-theoretic complementary closure. -/
noncomputable def contraction {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) : X ⟶ complementOver X T.component :=
  Over.homMk T.contractionUnderlying T.contraction_overBase

private theorem component_dimension
    (X : SchemeOverField k) [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (Z : irreducibleComponents X.left) :
    topologicalKrullDim (componentOver X Z).left = 1 := by
  letI : EquidimensionalSpace X.left :=
    equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective X h_dimension h_global
  letI : Nonempty (irreducibleComponents X.left) := ⟨Z⟩
  have h : topologicalKrullDim X.left = topologicalKrullDim (Z : Set X.left) := by
    rw [topologicalKrullDim_eq_iSup_irreducibleComponents]
    simp_rw [EquidimensionalSpace.topologicalKrullDim_eq (X := X.left) _ Z]
    simp
  change topologicalKrullDim ((componentIdeal X Z).support : Set X.left) = 1
  unfold componentIdeal
  rw [Scheme.IdealSheafData.support_vanishingIdeal]
  exact h.symm.trans h_dimension

/-- The attachment point is a node under the proper one-dimensional at-worst-nodal hypotheses. -/
theorem attachment_isNode
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    isNode X T.attachmentPoint := by
  letI : EquidimensionalSpace X.left :=
    equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective X h_dimension h_global
  letI : IsReduced (componentIdeal X T.component).subscheme := by
    unfold componentIdeal
    infer_instance
  letI : IrreducibleSpace (componentIdeal X T.component).subscheme :=
    inferInstanceAs (IrreducibleSpace (X.left.irreducibleComponentSubscheme T.component))
  have h := intersection_points_areNodes X h_dimension h_nodal
    (componentIdeal X T.component)
    (component_dimension X h_dimension h_global T.component) T.attachment
  unfold attachmentPoint toComponent
  rw [Scheme.IdealSheafData.inclusion_subschemeι]
  exact h

/-- The attachment residue field is finite over the base field. -/
theorem attachmentField_finite
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    FiniteDimensional k (X.left.residueField T.attachmentPoint) := by
  exact closedPointResidueFieldFiniteDimensional X ⟨T.attachmentPoint, T.attachmentPoint_closed⟩

/-- The attachment residue field is separable over the base field. -/
theorem attachmentField_separable
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    Algebra.IsSeparable k (X.left.residueField T.attachmentPoint) := by
  obtain ⟨Ash, h_ring, h_algebra, h_strict⟩ :=
    IsStrictHenselizationOf.exists_strict (stalkRing X T.attachmentPoint)
  letI := h_ring
  letI := h_algebra
  letI := h_strict
  have hsep := ((isNode_tfae X h_dimension T.attachmentPoint
    T.attachmentPoint_closed Ash).out 0 1).mp
      (attachment_isNode X h_dimension h_global h_nodal T)
  letI := attachmentField_finite X h_dimension h_global h_nodal T
  -- The local-algebra criterion uses the quotient action on the stalk residue field.
  -- Identify it with the action induced directly by the structure morphism.
  let m : CommRingCat.of k ⟶ stalkRing X T.attachmentPoint :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (X.left.fromSpecStalk T.attachmentPoint ≫ X.hom).appTop ≫
      (Scheme.ΓSpecIso (stalkRing X T.attachmentPoint)).hom
  have hm : Spec.map m = X.left.fromSpecStalk T.attachmentPoint ≫ X.hom := by
    dsimp only [m]
    rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom,
      ← Scheme.toSpecΓ_naturality]
    simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have he : CommRingCat.ofHom (algebraMap k (X.left.residueField T.attachmentPoint)) =
      m ≫ X.left.residue T.attachmentPoint := by
    rw [← Spec.map_inj, Scheme.Hom.ResidueField.specMap_mapOfSpec,
      Spec.map_comp, hm]
    simp only [Scheme.fromSpecResidueField, Category.assoc]
  haveI : Algebra.IsSeparableOver k (X.left.residueField T.attachmentPoint) := by
    convert hsep.1 using 1
    · rfl
    · rfl
    · apply heq_of_eq
      apply Algebra.algebra_ext
      intro a
      exact congrArg (fun f : CommRingCat.of k ⟶ X.left.residueField T.attachmentPoint =>
        f.hom a) he
  exact Algebra.IsSeparableOver.isSeparable

/-- The contraction restricts to the identity on the complementary closure. -/
theorem restricts_to_complement {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    (complementIdeal X T.component).subschemeι ≫ T.contraction.left = 𝟙 _ := by
  change (complementIdeal X T.component).subschemeι ≫ T.contractionUnderlying = 𝟙 _
  unfold contractionUnderlying
  rw [← Category.assoc, T.subschemeι_toUnion inf_le_right]
  exact (schemeTheoreticUnion_isPushout
    (componentIdeal X T.component) (complementIdeal X T.component)).inr_desc _ _ _

/-- The contraction restricts to the component collapse on the selected component. -/
theorem restricts_to_component {X : SchemeOverField k} [IsReduced X.left]
    (T : RationalTail X) :
    (componentIdeal X T.component).subschemeι ≫ T.contraction.left = T.collapse := by
  change (componentIdeal X T.component).subschemeι ≫ T.contractionUnderlying = T.collapse
  unfold contractionUnderlying
  rw [← Category.assoc, T.subschemeι_toUnion inf_le_left]
  exact (schemeTheoreticUnion_isPushout
    (componentIdeal X T.component) (complementIdeal X T.component)).inl_desc _ _ _

/-- The contraction induces an isomorphism on the structure-sheaf pushforward. -/
theorem pushforward_iso
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom] [IsReduced X.left]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    IsIso (commRingSheafPushforwardMap T.contraction.left.toShHom) := sorry

/-- The first higher direct image of the structure sheaf under the contraction vanishes. -/
theorem higherDirectImage_one_isZero
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom] [IsReduced X.left]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    IsZero (higherDirectImageModule T.contraction.left.toShHom
      (SheafOfModules.unit X.left.ringCatSheaf) 1) := sorry

/-- The complementary closure is proper over the base field. -/
theorem complement_proper
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    IsProper (complementOver X T.component).hom := by
  change IsProper ((complementIdeal X T.component).subschemeι ≫ X.hom)
  infer_instance

/-- The complementary closure is one-dimensional. -/
theorem complement_dimension
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    topologicalKrullDim (complementOver X T.component).left = 1 := by
  have hsupport : ((complementIdeal X T.component).support : Set X.left) =
      closure (T.component : Set X.left)ᶜ := by
    change (((componentIdeal X T.component).openComplement.ι).ker.support : Set X.left) = _
    rw [Scheme.Hom.support_ker, Scheme.Opens.range_ι]
    change closure ((componentIdeal X T.component).support : Set X.left)ᶜ = _
    unfold componentIdeal
    rw [Scheme.IdealSheafData.support_vanishingIdeal]
    rfl
  have hnonempty : ((T.component : Set X.left)ᶜ).Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    obtain ⟨p⟩ := T.complement_nonempty
    have hp : p.1 ∈ ((complementIdeal X T.component).support : Set X.left) := p.2
    simpa [hsupport, hempty] using hp
  obtain ⟨x, hx⟩ := hnonempty
  let W : irreducibleComponents X.left :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hW : (W : Set X.left) ⊆ (complementIdeal X T.component).support := by
    rw [hsupport]
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen W.2.1.2
      (isClosed_of_mem_irreducibleComponents _ T.component.2).isOpen_compl
      ⟨x, mem_irreducibleComponent, hx⟩).trans
        (closure_mono Set.inter_subset_right)
  have hWdim : topologicalKrullDim (W : Set X.left) = 1 := by
    have h := component_dimension X h_dimension h_global W
    change topologicalKrullDim ((componentIdeal X W).support : Set X.left) = 1 at h
    unfold componentIdeal at h
    rw [Scheme.IdealSheafData.support_vanishingIdeal] at h
    exact h
  apply le_antisymm
  · exact ((complementIdeal X T.component).subschemeι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le).trans_eq h_dimension
  · rw [← hWdim]
    exact (Topology.IsEmbedding.inclusion hW).isInducing.topologicalKrullDim_le

/-- The complementary closure has the same global functions as the base field. -/
theorem complement_globalSections
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    Function.Bijective (Scheme.Hom.globalSectionsMap (complementOver X T.component).hom) := by
  letI : EquidimensionalSpace X.left :=
    equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective X h_dimension h_global
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_dimension⟩
  letI : Fact (atWorstNodal X) := ⟨h_nodal⟩
  letI : IsNoetherianRing k := PrincipalIdealRing.isNoetherianRing
  letI : IsReduced X.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian X.hom
  let c := T.contraction.left
  let i := (complementIdeal X T.component).subschemeι
  have hleft : Function.LeftInverse i.appTop c.appTop := by
    intro a
    change (c.appTop ≫ i.appTop) a = a
    rw [← Scheme.Hom.comp_appTop]
    change (i ≫ T.contraction.left).appTop a = a
    rw [T.restricts_to_complement]
    rfl
  have hc : c ≫ (complementOver X T.component).hom = X.hom :=
    T.contraction_overBase
  have hmap : CommRingCat.ofHom (Scheme.Hom.globalSectionsMap X.hom) =
      CommRingCat.ofHom (Scheme.Hom.globalSectionsMap (complementOver X T.component).hom) ≫
        c.appTop := by
    simp only [Scheme.Hom.globalSectionsMap_eq_appTop]
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (complementOver X T.component).hom.appTop) ≫ c.appTop
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hc]
  have hcomp (a : k) : c.appTop
      (Scheme.Hom.globalSectionsMap (complementOver X T.component).hom a) =
      Scheme.Hom.globalSectionsMap X.hom a := by
    exact (congrArg (fun f : CommRingCat.of k ⟶ Γ(X.left, ⊤) => f a) hmap).symm
  constructor
  · intro a b hab
    apply h_global.1
    rw [← hcomp a, ← hcomp b, hab]
  · intro b
    obtain ⟨a, ha⟩ := h_global.2 (c.appTop b)
    refine ⟨a, hleft.injective ?_⟩
    rw [hcomp, ha]

/-- The complementary closure has at-worst-nodal singularities. -/
theorem complement_atWorstNodal
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    atWorstNodal (complementOver X T.component) := by
  letI : EquidimensionalSpace X.left :=
    equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective X h_dimension h_global
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_dimension⟩
  letI : Fact (atWorstNodal X) := ⟨h_nodal⟩
  letI : IsNoetherianRing k := PrincipalIdealRing.isNoetherianRing
  letI : IsReduced X.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian X.hom
  letI : IsProper (complementOver X T.component).hom :=
    complement_proper X h_dimension h_global h_nodal T
  letI : EquidimensionalSpace (complementIdeal X T.component).subscheme :=
    equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective
      (complementOver X T.component)
      (complement_dimension X h_dimension h_global h_nodal T)
      (complement_globalSections X h_dimension h_global h_nodal T)
  let U := (componentIdeal X T.component).openComplement
  letI : IsReduced (complementIdeal X T.component).subscheme := by
    apply (Scheme.IdealSheafData.subscheme_isReduced_iff_radical_eq _).mpr
    ext V a
    simp only [Scheme.IdealSheafData.radical_ideal, complementIdeal,
      schemeTheoreticClosureIdeal, Scheme.Hom.ker_apply]
    change a ∈ (RingHom.ker (U.ι.app V).hom).radical ↔
      a ∈ RingHom.ker (U.ι.app V).hom
    constructor
    · rintro ⟨n, hn⟩
      exact (show IsNilpotent ((U.ι.app V).hom a) from
        ⟨n, by simpa only [RingHom.mem_ker, map_pow] using hn⟩).eq_zero
    · intro ha
      exact Ideal.le_radical ha
  exact atWorstNodal_of_reducedClosedSubscheme X h_dimension h_nodal
    (complementIdeal X T.component)
    (complement_dimension X h_dimension h_global h_nodal T)

/-- Contraction preserves the cohomological genus. -/
theorem genus_eq
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X) :
    Scheme.Hom.cohomologyFinrank (complementOver X T.component).hom
        (SheafOfModules.unit (complementOver X T.component).left.ringCatSheaf) 1 =
      Scheme.Hom.cohomologyFinrank X.hom
        (SheafOfModules.unit X.left.ringCatSheaf) 1 := sorry

/-- The cohomological genus equality agrees with the canonical numerical genus. -/
theorem genus_eq_of_target
    (X : SchemeOverField k) [Algebraic X] [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (T : RationalTail X)
    [IsProper (complementOver X T.component).hom]
    (h_target_dimension : topologicalKrullDim (complementOver X T.component).left = 1)
    (h_target_global :
      Function.Bijective (Scheme.Hom.globalSectionsMap (complementOver X T.component).hom)) :
    SchemeOverField.genus (complementOver X T.component) h_target_dimension h_target_global =
      SchemeOverField.genus X h_dimension h_global := by
  exact genus_eq X h_dimension h_global h_nodal T

end RationalTail

/-- A reduced irreducible component of a proper scheme over a field is proper over that field. -/
def componentOver_isProper
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (Z : irreducibleComponents X.left) :
    IsProper (RationalTail.componentOver X Z).hom := by
  change IsProper ((RationalTail.componentIdeal X Z).subschemeι ≫ X.hom)
  infer_instance

/-- Every irreducible component of a proper one-dimensional scheme with constant global
sections is one-dimensional. -/
theorem componentOver_dimension_eq_one
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (Z : irreducibleComponents X.left) :
    topologicalKrullDim (RationalTail.componentOver X Z).left = 1 := by
  exact RationalTail.component_dimension X h_dimension h_global Z

/-- The pullback of the curve dualizing module to a nodal one-dimensional component is
invertible. -/
def dualizingRestriction_isInvertible
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    [EquidimensionalSpace X.left] [Fact (topologicalKrullDim X.left = 1)]
    [Fact (atWorstNodal X)] (Z : irreducibleComponents X.left) :
    Scheme.Modules.Invertible
      ((Scheme.Modules.pullback (RationalTail.componentIdeal X Z).subschemeι).obj
        (Scheme.DerivedQCoh.ProperDualizingComplex.curveDualizingModule X.hom)) := by
  apply Scheme.Modules.Invertible.pullback
  infer_instance

/-- For a proper one-dimensional at-worst-nodal scheme over a field with constant global
sections, the curve dualizing module has negative degree on every rational tail. -/
theorem dualizingRestrictionDegree_lt_zero_of_rationalTail
    {k : Type u} [Field k] (X : SchemeOverField k) [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (h_global : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) :
    let _ : EquidimensionalSpace X.left :=
      equidimensionalSpace_of_dim_one_of_globalSectionsMap_bijective X h_dimension h_global
    let _ : Fact (topologicalKrullDim X.left = 1) := ⟨h_dimension⟩
    let _ : Fact (atWorstNodal X) := ⟨h_nodal⟩
    ∀ (C : RationalTail X),
      @Scheme.Modules.curveDegreeOfInvertible k _ _
          (RationalTail.componentOver X C.component).hom
          (componentOver_isProper X C.component)
          (componentOver_dimension_eq_one X h_dimension h_global C.component).le
          ((Scheme.Modules.pullback
            (RationalTail.componentIdeal X C.component).subschemeι).obj
            (Scheme.DerivedQCoh.ProperDualizingComplex.curveDualizingModule X.hom))
          (dualizingRestriction_isInvertible X C.component) < 0 := sorry

end AlgebraicGeometry.SchemeOverField
