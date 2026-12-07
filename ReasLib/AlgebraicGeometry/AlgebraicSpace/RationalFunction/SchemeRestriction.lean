module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.ChartPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback

/-! # Restriction of rational functions to integral scheme charts -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

/-- Restriction of rational functions to the function field of an integral étale scheme chart. -/
def rationalFunctionToSchemeFunctionField (ι : ofOver U ⟶ X) [Etale ι]
    [AlgebraicGeometry.IsIntegral U.left] : RationalFunction X →+* U.left.functionField :=
  (U.left.rationalFunctionRing_equiv_functionField.toRingHom).comp
    (RationalFunctionChart.map U ι)

/-- Restriction to the function field is chart pullback followed by the canonical
scheme rational-function equivalence. -/
theorem rationalFunctionToSchemeFunctionField_apply (ι : ofOver U ⟶ X) [Etale ι]
    [AlgebraicGeometry.IsIntegral U.left] (f : RationalFunction X) :
    rationalFunctionToSchemeFunctionField ι f =
      U.left.rationalFunctionRing_equiv_functionField (RationalFunctionChart.map U ι f) :=
  rfl

/-- Restriction of rational units to the function field of an integral étale scheme chart. -/
def rationalUnitToSchemeFunctionField (ι : ofOver U ⟶ X) [Etale ι]
    [AlgebraicGeometry.IsIntegral U.left] : (RationalFunction X)ˣ →* U.left.functionFieldˣ :=
  Units.map (rationalFunctionToSchemeFunctionField ι).toMonoidHom

/-- The underlying function of a restricted rational unit is the restriction of
its underlying rational function. -/
theorem rationalUnitToSchemeFunctionField_coe (ι : ofOver U ⟶ X) [Etale ι]
    [AlgebraicGeometry.IsIntegral U.left] (f : (RationalFunction X)ˣ) :
    (rationalUnitToSchemeFunctionField ι f : U.left.functionField) =
      rationalFunctionToSchemeFunctionField ι (f : RationalFunction X) :=
  rfl

/-!
## Comparison on a supplied dense open scheme

The scheme `T` and its dense open immersion `ι` are inputs. In particular this
construction never chooses a scheme representing an `IsScheme` proposition.
The reverse map sends a section to its coordinate morphism on the same open,
and descends by the universal property of the section-ring direct limit.
-/
namespace SchemeRationalFunctionComparison

variable (T : Over S) (ι : ofOver T ⟶ X) [IsOpenImmersion ι]

/-- The given scheme open, with its given structure map to the base. -/
def openOver (W : Scheme.RationalFunction.DenseOpenIndex T.left) : Over S :=
  Over.mk (W.1.ι ≫ T.hom)

/-- The actual inclusion of this open into the supplied scheme. -/
def openInclusion (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    openOver T W ⟶ T :=
  Over.homMk W.1.ι rfl

/-- The inclusion of the same open in the algebraic space. -/
def openMap (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    ofOver (openOver T W) ⟶ X :=
  ofOverMap (openInclusion T W) ≫ ι

/-- A scheme open followed by the given open immersion is an open immersion. -/
theorem openMap_isOpenImmersion (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    IsOpenImmersion (openMap T ι W) := by
  letI : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion) :
        MorphismProperty (Over S)) :=
    ⟨fun f g hf hg ↦ MorphismProperty.comp_mem
      (@AlgebraicGeometry.IsOpenImmersion) f.left g.left hf hg⟩
  refine ⟨MorphismProperty.comp_mem
    (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)).presheaf
    (ofOverMap (openInclusion T W)) ι ?_ (IsOpenImmersion.presheaf (f := ι))⟩
  letI : (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)
      (X := S)).IsStableUnderBaseChange :=
    { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
        (P := @AlgebraicGeometry.IsOpenImmersion) (sq.map (Over.forget S)) h }
  apply MorphismProperty.relative_map
  change AlgebraicGeometry.IsOpenImmersion W.1.ι
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Density of the scheme open and of the given chart imply density in `X`. -/
theorem openMap_isDense (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left) : IsDense (openMap T ι W) := by
  intro V hV
  letI : IsOpenImmersion V.hom := V.prop
  obtain ⟨z⟩ := hι V hV
  let u := Points.map (domainInfFst ι V.hom) z
  let v := Points.map (domainInfSnd ι V.hom) z
  have huv : Points.map ι u = Points.map V.hom v :=
    Points.pullbackComparison_condition (AlgebraicSpace.isPullback ι V.hom) z
  let A : Set T.left := Points.mapOfOver ι ⁻¹' Set.range (Points.map V.hom)
  have hp : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf ι := by
    apply MorphismProperty.relative_monotone
      (P := MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion))
      ?_ _ (IsOpenImmersion.presheaf (f := ι))
    intro A B g hg
    letI : AlgebraicGeometry.IsOpenImmersion g.left := hg
    change AlgebraicGeometry.Etale g.left
    infer_instance
  have hA : IsOpen A :=
    (OpenSubspace.isOpen_pointsSet (OpenSubspace.ofι V.hom)).preimage
      (Points.continuous_mapOfOver ι hp)
  have hAne : A.Nonempty := by
    refine ⟨(ofOver.pointsEquiv T).symm u, v, ?_⟩
    change Points.map V.hom v =
      Points.map ι ((ofOver.pointsEquiv T) ((ofOver.pointsEquiv T).symm u))
    rw [Equiv.apply_symm_apply]
    exact huv.symm
  obtain ⟨x, hxA, hxW⟩ := W.2.inter_open_nonempty A hA hAne
  obtain ⟨v', hv'⟩ := hxA
  let w : (openOver T W).left := ⟨x, hxW⟩
  have hw : Points.map (openMap T ι W) (ofOver.pointsEquiv (openOver T W) w) =
      Points.map V.hom v' := by
    rw [openMap, Points.map_comp, ← ofOver.pointsEquiv_naturality]
    exact hv'.symm
  obtain ⟨p, _, _⟩ := Points.exists_of_map_eq
    (AlgebraicSpace.isPullback (openMap T ι W) V.hom)
    (ofOver.pointsEquiv (openOver T W) w) v' hw
  exact ⟨p⟩

/-- A section gives an actual partial map on the specified open, with no
choice of representative or inverse to a comparison map. -/
def sectionPartial (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) : PartialMap X (affineLine S) where
  domain := MorphismProperty.Over.mk ⊤ (openMap T ι W)
    (openMap_isOpenImmersion T ι W)
  dense_domain := openMap_isDense T ι hι W
  hom := ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv s))

/-- The coordinate morphism of the representative is classified by the given section. -/
theorem sectionPartial_hom (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) :
    (sectionPartial T ι hι W s).hom =
      ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv s)) := rfl

/-- Extracting the coordinate on the actual representative recovers the section. -/
theorem sectionPartial_coord (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) :
    W.1.topIso.hom (coordHom (homOfCoord (openOver T W) (W.1.topIso.inv s))) = s := by
  rw [coordHom_homOfCoord]
  exact W.1.topIso.inv_hom_id_apply s

/-- The residue point of a supplied scheme point lifts to every open containing it.
This uses the actual stalk map and the native lift into the open subscheme. -/
def residueOpenLift (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (t : T.left) (ht : t ∈ W.1) :
    Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ openOver T W :=
  Over.homMk (Spec.map (T.left.residue t) ≫ W.1.fromSpecStalkOfMem t ht) (by
    change (Spec.map (T.left.residue t) ≫ W.1.fromSpecStalkOfMem t ht) ≫
      (W.1.ι ≫ T.hom) = (Spec.map (T.left.residue t) ≫ T.left.fromSpecStalk t) ≫ T.hom
    simp only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι_assoc])

/-- The lift retains the specified residue-point morphism into the scheme. -/
theorem residueOpenLift_inclusion (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (t : T.left) (ht : t ∈ W.1) :
    residueOpenLift T W t ht ≫ openInclusion T W =
      Over.homMk (T.left.fromSpecResidueField t) (by rfl) := by
  apply Over.OverMorphism.ext
  change (Spec.map (T.left.residue t) ≫ W.1.fromSpecStalkOfMem t ht) ≫ W.1.ι =
    Spec.map (T.left.residue t) ≫ T.left.fromSpecStalk t
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a section to its actual residue-point spectrum evaluates its germ. -/
theorem residueOpenLift_section (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) (t : T.left) (ht : t ∈ W.1) :
    (Scheme.ΓSpecIso (T.left.residueField t)).hom
        ((residueOpenLift T W t ht).left.appTop (W.1.topIso.inv s)) =
      T.left.residue t (T.left.presheaf.germ W.1 t ht s) := by
  have h : (residueOpenLift T W t ht).left ≫ W.1.toSpecΓ =
      Spec.map (T.left.presheaf.germ W.1 t ht ≫ T.left.residue t) := by
    change (Spec.map (T.left.residue t) ≫ W.1.fromSpecStalkOfMem t ht) ≫ _ = _
    rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ, Spec.map_comp]
  have heq : W.1.topIso.inv ≫ (residueOpenLift T W t ht).left.appTop ≫
      (Scheme.ΓSpecIso (T.left.residueField t)).hom =
      T.left.presheaf.germ W.1 t ht ≫ T.left.residue t := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(T.left, W.1)).hom).mp
    calc
      _ = ((residueOpenLift T W t ht).left ≫ W.1.toSpecΓ).appTop ≫
          (Scheme.ΓSpecIso (T.left.residueField t)).hom := by
        simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc]
      _ = _ := by rw [h, Scheme.ΓSpecIso_naturality]
  exact congrArg (fun k : Γ(T.left, W.1) ⟶ T.left.residueField t ↦ k s) heq

/-- Insert the explicit partial map into the existing partial-map quotient. -/
def sectionValue (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) : RationalFunction X :=
  (sectionPartial T ι hι W s).toRationalMap

set_option backward.isDefEq.respectTransparency false in
/-- On a smaller dense open, restriction gives the same partial-map class.
The common domain is the smaller open `V`, mapped to `W` by its inclusion. -/
theorem sectionPartial_restriction_equiv (hι : IsDense ι)
    (W V : Scheme.RationalFunction.DenseOpenIndex T.left) (h : W ≤ V)
    (s : Scheme.RationalFunction.sections T.left W) :
    PartialMap.equiv
      (sectionPartial T ι hι V (Scheme.RationalFunction.restriction T.left W V h s))
      (sectionPartial T ι hι W s) := by
  let q : openOver T V ⟶ openOver T W :=
    Over.homMk (T.left.homOfLE h) (by
      change (T.left.homOfLE h ≫ W.1.ι) ≫ T.hom = V.1.ι ≫ T.hom
      rw [Scheme.homOfLE_ι])
  have hq : ofOverMap q ≫ openMap T ι W = openMap T ι V := by
    change yoneda.map q ≫ (yoneda.map (openInclusion T W) ≫ ι) = _
    rw [← Category.assoc, ← Functor.map_comp]
    have he : q ≫ openInclusion T W = openInclusion T V := by
      apply Over.OverMorphism.ext
      exact Scheme.homOfLE_ι T.left h
    rw [he]
    rfl
  refine ⟨(sectionPartial T ι hι V _).domain, openMap_isDense T ι hι V,
    𝟙 _, MorphismProperty.Over.homMk (ofOverMap q) hq, ?_⟩
  change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T V)
      (V.1.topIso.inv (Scheme.RationalFunction.restriction T.left W V h s))) =
    ofOverMap q ≫ ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv s))
  rw [Category.id_comp]
  change yoneda.map (homOfCoord (openOver T V)
    (V.1.topIso.inv (Scheme.RationalFunction.restriction T.left W V h s))) =
      yoneda.map q ≫ yoneda.map (homOfCoord (openOver T W) (W.1.topIso.inv s))
  rw [← Functor.map_comp]
  apply congrArg yoneda.map
  rw [comp_homOfCoord]
  apply congrArg (homOfCoord (openOver T V))
  change V.1.topIso.inv (T.left.presheaf.map (homOfLE h).op s) =
    (T.left.homOfLE h).appTop (W.1.topIso.inv s)
  have hn := NatTrans.naturality T.left.restrictFunctorΓ.inv
    (homOfLE (show V.1 ≤ W.1 from h)).op
  change T.left.presheaf.map (homOfLE h).op ≫ V.1.topIso.inv =
    W.1.topIso.inv ≫ (T.left.homOfLE h).appTop at hn
  exact congrArg (fun k : Γ(T.left, W.1) ⟶ Γ(V.1, ⊤) ↦ k s) hn

/-- The section-to-quotient map is compatible with transition maps. -/
theorem sectionValue_restriction (hι : IsDense ι)
    (W V : Scheme.RationalFunction.DenseOpenIndex T.left) (h : W ≤ V)
    (s : Scheme.RationalFunction.sections T.left W) :
    sectionValue T ι hι V (Scheme.RationalFunction.restriction T.left W V h s) =
      sectionValue T ι hι W s :=
  Quotient.sound (sectionPartial_restriction_equiv T ι hι W V h s)

set_option backward.isDefEq.respectTransparency false in
/-- The zero section gives the zero rational function. -/
theorem sectionValue_zero (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    sectionValue T ι hι W 0 = 0 := by
  apply Quotient.sound
  refine ⟨(sectionPartial T ι hι W 0).domain, openMap_isDense T ι hι W,
    𝟙 _, MorphismProperty.Over.homMk (openMap T ι W) (Category.comp_id _), ?_⟩
  change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv 0)) =
    openMap T ι W ≫ homZero X
  rw [Category.id_comp]
  apply yonedaEquiv.injective
  change (𝟙 (openOver T W)) ≫ homOfCoord (openOver T W) (W.1.topIso.inv 0) =
    homOfCoord (openOver T W) 0
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The unit section gives the unit rational function. -/
theorem sectionValue_one (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    sectionValue T ι hι W 1 = 1 := by
  apply Quotient.sound
  refine ⟨(sectionPartial T ι hι W 1).domain, openMap_isDense T ι hι W,
    𝟙 _, MorphismProperty.Over.homMk (openMap T ι W) (Category.comp_id _), ?_⟩
  change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv 1)) =
    openMap T ι W ≫ homOne X
  rw [Category.id_comp]
  apply yonedaEquiv.injective
  change (𝟙 (openOver T W)) ≫ homOfCoord (openOver T W) (W.1.topIso.inv 1) =
    homOfCoord (openOver T W) 1
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the sum on the common dense domain are the sum of coordinates. -/
theorem sectionValue_add (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s t : Scheme.RationalFunction.sections T.left W) :
    sectionValue T ι hι W (s + t) = sectionValue T ι hι W s + sectionValue T ι hι W t := by
  let a := sectionPartial T ι hι W s
  let b := sectionPartial T ι hι W t
  let d := openMap T ι W
  let δ := AlgebraicSpace.pullbackLift d d (𝟙 _) (𝟙 _) rfl
  have hδ₁ : δ ≫ domainInfFst d d = 𝟙 _ :=
    AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  have hδ₂ : δ ≫ domainInfSnd d d = 𝟙 _ :=
    AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  apply Quotient.sound
  refine ⟨a.domain, openMap_isDense T ι hι W, 𝟙 _,
    MorphismProperty.Over.homMk δ ?_, ?_⟩
  · change δ ≫ (domainInfFst d d ≫ d) = d
    rw [← Category.assoc, hδ₁, Category.id_comp]
  · change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv (s + t))) =
      δ ≫ homAdd (domainInfFst d d ≫ a.hom) (domainInfSnd d d ≫ b.hom)
    rw [Category.id_comp, comp_homAdd, ← Category.assoc, ← Category.assoc,
      hδ₁, hδ₂, Category.id_comp, Category.id_comp]
    apply yonedaEquiv.injective
    change (𝟙 (openOver T W)) ≫ homOfCoord (openOver T W) (W.1.topIso.inv (s + t)) =
      homOfCoord (openOver T W)
        (coordHom ((𝟙 _) ≫ homOfCoord (openOver T W) (W.1.topIso.inv s)) +
          coordHom ((𝟙 _) ≫ homOfCoord (openOver T W) (W.1.topIso.inv t)))
    simp [coordHom_homOfCoord]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the product on the common dense domain are the product of coordinates. -/
theorem sectionValue_mul (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s t : Scheme.RationalFunction.sections T.left W) :
    sectionValue T ι hι W (s * t) = sectionValue T ι hι W s * sectionValue T ι hι W t := by
  let a := sectionPartial T ι hι W s
  let b := sectionPartial T ι hι W t
  let d := openMap T ι W
  let δ := AlgebraicSpace.pullbackLift d d (𝟙 _) (𝟙 _) rfl
  have hδ₁ : δ ≫ domainInfFst d d = 𝟙 _ :=
    AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  have hδ₂ : δ ≫ domainInfSnd d d = 𝟙 _ :=
    AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  apply Quotient.sound
  refine ⟨a.domain, openMap_isDense T ι hι W, 𝟙 _,
    MorphismProperty.Over.homMk δ ?_, ?_⟩
  · change δ ≫ (domainInfFst d d ≫ d) = d
    rw [← Category.assoc, hδ₁, Category.id_comp]
  · change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T W) (W.1.topIso.inv (s * t))) =
      δ ≫ homMul (domainInfFst d d ≫ a.hom) (domainInfSnd d d ≫ b.hom)
    rw [Category.id_comp, comp_homMul, ← Category.assoc, ← Category.assoc,
      hδ₁, hδ₂, Category.id_comp, Category.id_comp]
    apply yonedaEquiv.injective
    change (𝟙 (openOver T W)) ≫ homOfCoord (openOver T W) (W.1.topIso.inv (s * t)) =
      homOfCoord (openOver T W)
        (coordHom ((𝟙 _) ≫ homOfCoord (openOver T W) (W.1.topIso.inv s)) *
          coordHom ((𝟙 _) ≫ homOfCoord (openOver T W) (W.1.topIso.inv t)))
    simp [coordHom_homOfCoord]

/-- The actual section map at each stage of the direct system. -/
def sectionMap (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left) :
    Scheme.RationalFunction.sections T.left W →+* RationalFunction X where
  toFun := sectionValue T ι hι W
  map_zero' := sectionValue_zero T ι hι W
  map_one' := sectionValue_one T ι hι W
  map_add' := sectionValue_add T ι hι W
  map_mul' := sectionValue_mul T ι hι W

/-- The reverse comparison is the direct-limit lift of the explicit coordinate maps. -/
def fromScheme (hι : IsDense ι) : Scheme.RationalFunction T.left →+* RationalFunction X :=
  Ring.DirectLimit.lift
    (fun W : Scheme.RationalFunction.DenseOpenIndex T.left ↦
      Scheme.RationalFunction.sections T.left W)
    (fun W V h ↦ (Scheme.RationalFunction.restriction T.left W V h :
      Scheme.RationalFunction.sections T.left W → Scheme.RationalFunction.sections T.left V))
    (RationalFunction X) (sectionMap T ι hι)
    (sectionValue_restriction T ι hι)

/-- The direct-limit lift computes on every supplied section representative. -/
@[simp]
theorem fromScheme_stage (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) :
    fromScheme T ι hι (Scheme.RationalFunction.stage T.left W s) =
      (sectionPartial T ι hι W s).toRationalMap := by
  exact Ring.DirectLimit.lift_of (RationalFunction X) (sectionMap T ι hι)
    (sectionValue_restriction T ι hι) W s

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the explicit section representative recovers its direct-limit stage. -/
theorem chart_sectionValue (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) :
    RationalFunctionChart.map T ι (sectionValue T ι hι W s) =
      Scheme.RationalFunction.stage T.left W s := by
  let f := sectionPartial T ι hι W s
  let D := RationalFunctionChart.domainOver f T ι
  let j := RationalFunctionChart.domainInclusion f T ι
  letI : AlgebraicGeometry.IsOpenImmersion j.left :=
    RationalFunctionChart.domainInclusion_isOpenImmersion f T ι
  let b : D ⟶ openOver T W := yonedaEquiv (f.domain.prop.presheaf.1.fst ι)
  have hb : yoneda.map b = f.domain.prop.presheaf.1.fst ι := by
    apply yonedaEquiv.injective
    exact yonedaEquiv_yoneda_map b
  haveI : @Mono ((Over S)ᵒᵖ ⥤ Type u) _
      (ofOver T).functorOfPoints X.functorOfPoints ι := by
    apply MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
    apply MorphismProperty.relative_monotone
      (P := MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion))
      ?_ _ (IsOpenImmersion.presheaf (f := ι))
    intro A B g hg
    haveI : AlgebraicGeometry.IsOpenImmersion g.left := hg
    exact Over.mono_of_mono_left g
  have hj : b ≫ openInclusion T W = j := by
    apply yoneda.map_injective
    apply (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) ι).mp
    calc
      yoneda.map (b ≫ openInclusion T W) ≫ ι = yoneda.map b ≫ f.domain.hom := by
        rw [Functor.map_comp, Category.assoc]
        rfl
      _ = yoneda.map j ≫ ι := by
        rw [hb]
        exact (RationalFunctionChart.domain_isPullback f T ι).w
  have hbj : b.left ≫ W.1.ι = j.left :=
    congrArg (fun k : D ⟶ T ↦ k.left) hj
  let O : Scheme.RationalFunction.DenseOpenIndex T.left :=
    ⟨RationalFunctionChart.domainOpen f T ι,
      RationalFunctionChart.domainOpen_dense f T ι⟩
  let e := j.left.isoOpensRange
  have hsub : O.1 ≤ W.1 := by
    rintro _ ⟨y, rfl⟩
    have hy := congrArg (fun k : D.left ⟶ T.left ↦ k y) hbj
    rw [← hy]
    exact (b.left y).property
  have he : e.inv ≫ b.left = T.left.homOfLE hsub := by
    apply (cancel_mono W.1.ι).mp
    rw [Category.assoc, hbj, Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι]
    rfl
  have hc : RationalFunctionChart.domainCoordinateMap f T ι =
      b ≫ homOfCoord (openOver T W) (W.1.topIso.inv s) := by
    change yonedaEquiv (f.domain.prop.presheaf.1.fst ι ≫
      yoneda.map (homOfCoord (openOver T W) (W.1.topIso.inv s))) = _
    rw [← hb, ← Functor.map_comp, yonedaEquiv_yoneda_map]
  have hs : RationalFunctionChart.openSection f T ι =
      Scheme.RationalFunction.restriction T.left W O hsub s := by
    change O.1.topIso.hom (e.inv.appTop (coordHom
      (RationalFunctionChart.domainCoordinateMap f T ι))) = _
    rw [hc, coordHom_comp, coordHom_homOfCoord]
    change O.1.topIso.hom ((e.inv ≫ b.left).appTop (W.1.topIso.inv s)) = _
    rw [he]
    have hn := NatTrans.naturality T.left.restrictFunctorΓ.hom (homOfLE hsub).op
    change (T.left.homOfLE hsub).appTop ≫ O.1.topIso.hom =
      W.1.topIso.hom ≫ T.left.presheaf.map (homOfLE hsub).op at hn
    have hn' := congrArg (fun k : Γ(W.1, ⊤) ⟶ Γ(T.left, O.1) ↦
      k (W.1.topIso.inv s)) hn
    change O.1.topIso.hom ((T.left.homOfLE hsub).appTop (W.1.topIso.inv s)) =
      T.left.presheaf.map (homOfLE hsub).op s
    simpa only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] using hn'
  change Scheme.RationalFunction.stage T.left O
    (RationalFunctionChart.openSection f T ι) = _
  rw [hs]
  exact Ring.DirectLimit.of_f (G := fun U : Scheme.RationalFunction.DenseOpenIndex T.left ↦
    Scheme.RationalFunction.sections T.left U) (f := fun U V h ↦
      (Scheme.RationalFunction.restriction T.left U V h :
        Scheme.RationalFunction.sections T.left U → Scheme.RationalFunction.sections T.left V))
    (i := W) (j := O) hsub s

set_option backward.isDefEq.respectTransparency false in
/-- Recovery on representatives: pull back to the chart, take the actual coordinate
section on its image open, and extend that partial map. The common dense open is
the image of the pullback of the original domain along `ι`. -/
theorem sectionPartial_chart_equiv (hι : IsDense ι)
    (f : PartialMap X (affineLine S)) :
    PartialMap.equiv
      (sectionPartial T ι hι
        ⟨RationalFunctionChart.domainOpen f T ι,
          RationalFunctionChart.domainOpen_dense f T ι⟩
        (RationalFunctionChart.openSection f T ι)) f := by
  let D := RationalFunctionChart.domainOver f T ι
  let j := RationalFunctionChart.domainInclusion f T ι
  letI : AlgebraicGeometry.IsOpenImmersion j.left :=
    RationalFunctionChart.domainInclusion_isOpenImmersion f T ι
  let O : Scheme.RationalFunction.DenseOpenIndex T.left :=
    ⟨RationalFunctionChart.domainOpen f T ι,
      RationalFunctionChart.domainOpen_dense f T ι⟩
  let e := j.left.isoOpensRange
  let q : openOver T O ⟶ D := Over.homMk e.inv (by
    change e.inv ≫ D.hom = O.1.ι ≫ T.hom
    rw [← Over.w j, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rfl)
  have hq : q ≫ j = openInclusion T O := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.isoOpensRange_inv_comp j.left
  let k := ofOverMap q ≫ f.domain.prop.presheaf.1.fst ι
  have hk : k ≫ f.domain.hom = openMap T ι O := by
    change (yoneda.map q ≫ f.domain.prop.presheaf.1.fst ι) ≫ f.domain.hom = _
    rw [Category.assoc, (RationalFunctionChart.domain_isPullback f T ι).w,
      ← Category.assoc, ← Functor.map_comp, hq]
    rfl
  refine ⟨(sectionPartial T ι hι O _).domain, openMap_isDense T ι hι O,
    𝟙 _, MorphismProperty.Over.homMk k hk, ?_⟩
  change (𝟙 _) ≫ ofOverMap (homOfCoord (openOver T O)
    (O.1.topIso.inv (RationalFunctionChart.openSection f T ι))) = k ≫ f.hom
  rw [Category.id_comp]
  apply yonedaEquiv.injective
  change (𝟙 (openOver T O)) ≫ homOfCoord (openOver T O)
      (O.1.topIso.inv (O.1.topIso.hom
        (e.inv.appTop (RationalFunctionChart.domainSection f T ι)))) =
    yonedaEquiv ((yoneda.map q ≫ f.domain.prop.presheaf.1.fst ι) ≫ f.hom)
  rw [Category.id_comp, Iso.hom_inv_id_apply, Category.assoc, ← yonedaEquiv_naturality]
  change homOfCoord (openOver T O) (q.left.appTop (coordHom
      (RationalFunctionChart.domainCoordinateMap f T ι))) =
    q ≫ RationalFunctionChart.domainCoordinateMap f T ι
  rw [← coordHom_comp, homOfCoord_coordHom]

/-- Extending a scheme rational function and restricting it recovers the input. -/
@[simp]
theorem chart_fromScheme (hι : IsDense ι) (f : Scheme.RationalFunction T.left) :
    RationalFunctionChart.map T ι (fromScheme T ι hι f) = f := by
  obtain ⟨W, s, rfl⟩ := Scheme.RationalFunction.exists_rep T.left f
  rw [fromScheme_stage]
  exact chart_sectionValue T ι hι W s

/-- Restricting an algebraic-space rational function and extending it recovers the input. -/
@[simp]
theorem fromScheme_chart (hι : IsDense ι) (f : RationalFunction X) :
    fromScheme T ι hι (RationalFunctionChart.map T ι f) = f := by
  refine Quotient.inductionOn f ?_
  intro f
  change fromScheme T ι hι (RationalFunctionChart.map T ι f.toRationalMap) =
    f.toRationalMap
  rw [RationalFunctionChart.map_toRationalMap_stage, fromScheme_stage]
  exact Quotient.sound (sectionPartial_chart_equiv T ι hι f)

/-- The explicit two-way comparison for a supplied dense open representing scheme.
Its two functions are the chart pullback and the direct-limit lift above. -/
def equiv (hι : IsDense ι) : RationalFunction X ≃+* Scheme.RationalFunction T.left where
  toFun := RationalFunctionChart.map T ι
  invFun := fromScheme T ι hι
  left_inv := fromScheme_chart T ι hι
  right_inv := chart_fromScheme T ι hι
  map_add' := (RationalFunctionChart.map T ι).map_add
  map_mul' := (RationalFunctionChart.map T ι).map_mul

/-- The forward comparison is exactly the existing chart pullback. -/
theorem equiv_apply (hι : IsDense ι) (f : RationalFunction X) :
    equiv T ι hι f = RationalFunctionChart.map T ι f := rfl

/-- On an existing partial-map representative, the comparison is exactly its
actual chart-domain section inserted into the scheme direct limit. -/
theorem equiv_toRationalMap_stage (hι : IsDense ι) (f : PartialMap X (affineLine S)) :
    equiv T ι hι f.toRationalMap =
      Scheme.RationalFunction.stage T.left
        ⟨RationalFunctionChart.domainOpen f T ι,
          RationalFunctionChart.domainOpen_dense f T ι⟩
        (RationalFunctionChart.openSection f T ι) := rfl

/-- The reverse comparison computes on every dense-open section, without selecting a stage. -/
theorem equiv_symm_stage (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) :
    (equiv T ι hι).symm (Scheme.RationalFunction.stage T.left W s) =
      (sectionPartial T ι hι W s).toRationalMap :=
  fromScheme_stage T ι hι W s

/-- On a section representative, component-generic evaluation is its actual germ. -/
theorem chart_sectionValue_germ [Finite (irreducibleComponents T.left)] (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) (η : genericPoints T.left)
    (hη : (η.1 : T.left) ∈ W.1) :
    T.left.rationalFunctionRingToPiStalk
        (RationalFunctionChart.map T ι (sectionValue T ι hι W s)) η =
      T.left.presheaf.germ W.1 η.1 hη s := by
  rw [chart_sectionValue]
  exact Scheme.rationalFunctionRingToPiStalk_stage_apply T.left W s η hη

/-- Component-generic residue evaluation is the residue of the representative's germ. -/
theorem chart_sectionValue_residue [Finite (irreducibleComponents T.left)] (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) (η : genericPoints T.left)
    (hη : (η.1 : T.left) ∈ W.1) :
    T.left.rationalFunctionRingToPiResidueField
        (RationalFunctionChart.map T ι (sectionValue T ι hι W s)) η =
      T.left.residue η.1 (T.left.presheaf.germ W.1 η.1 hη s) := by
  rw [Scheme.rationalFunctionRingToPiResidueField_apply, chart_sectionValue_germ T ι hι W s η hη]

/-- Chart refinement of the extended function is the existing direct-limit pullback. -/
theorem fromScheme_chart_refinement (hι : IsDense ι) {V : Over S} (q : V ⟶ T)
    [Etale (ofOverMap q ≫ ι)] (hq : IsOpenMap q.left)
    (f : Scheme.RationalFunction T.left) :
    RationalFunctionChart.map V (ofOverMap q ≫ ι) (fromScheme T ι hι f) =
      Scheme.RationalFunction.pullbackOfIsOpenMap q.left hq f := by
  rw [← RationalFunctionChart.map_naturality T ι q hq, chart_fromScheme]

/-- In particular, the partial-map quotient on a given scheme agrees with its
section-ring direct limit. No representation of an `IsScheme` proof is selected. -/
def schemeEquiv (T : Over S) :
    RationalFunction (ofOver T) ≃+* Scheme.RationalFunction T.left :=
  equiv T (𝟙 (ofOver T)) (isDense_id (ofOver T))

end SchemeRationalFunctionComparison

end AlgebraicGeometry.AlgebraicSpace
