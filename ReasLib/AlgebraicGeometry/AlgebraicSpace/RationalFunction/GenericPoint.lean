module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.SchemeRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus.Decent

/-!
# Rational functions at generic points of integral algebraic spaces

Evaluation of dense-open representatives identifies the rational-function ring
with the residue field and the henselian local ring at a generic point. These
comparisons give a commuting triangle of canonical ring equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

local instance (T : Over S) [AlgebraicGeometry.IsIntegral T.left] :
    Finite (irreducibleComponents T.left) := by
  have h : (irreducibleComponents T.left).Finite := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  exact h.to_subtype

namespace GenericPointComparison

/-- Topological density of an actual open subspace gives the density used by
partial maps; only the existence of a pullback point is used. -/
theorem isDense_of_dense_pointsSet {X : AlgebraicSpace S} (U : OpenSubspace X)
    (hU : Dense U.pointsSet) : IsDense U.ι := by
  intro V hV
  letI : IsOpenImmersion V.hom := V.prop
  obtain ⟨v⟩ := hV
  obtain ⟨x, hxV, hxU⟩ := hU.inter_open_nonempty
    (OpenSubspace.ofι V.hom).pointsSet
    (OpenSubspace.isOpen_pointsSet (OpenSubspace.ofι V.hom))
    ⟨Points.map V.hom v, v, rfl⟩
  obtain ⟨v', hv'⟩ := hxV
  obtain ⟨u, hu⟩ := hxU
  obtain ⟨p, _, _⟩ := Points.exists_of_map_eq
    (AlgebraicGeometry.AlgebraicSpace.isPullback U.ι V.hom) u v' (hu.trans hv'.symm)
  exact ⟨p⟩

/-- The actual schematic locus, viewed as an open domain of partial maps. -/
def schematicDomain (X : AlgebraicSpace S) : smallZariskiSite X :=
  MorphismProperty.Over.mk ⊤ (schematicLocus X).ι inferInstance

/-- Decency supplies density of this particular domain, without selecting an open. -/
theorem schematicDomain_dense (X : AlgebraicSpace S) [IsDecent X] :
    IsDense (schematicDomain X).hom :=
  isDense_of_dense_pointsSet (schematicLocus X) (dense_schematicLocus_of_isDecent X)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a representative to its intersection with the actual schematic locus.
Both its domain and its map are the specified pullback and projection. -/
def restrictToSchematicLocus {X : AlgebraicSpace S} [IsDecent X]
    (f : PartialMap X (affineLine S)) : PartialMap X (affineLine S) :=
  f.restrict (U := domainInfSite f.domain (schematicDomain X)) (MorphismProperty.Over.homMk
    (domainInfFst f.domain.hom (schematicDomain X).hom) rfl)
    (@isDense_domainInfHom S f.domain.left (schematicDomain X).left X
      f.domain.hom (schematicDomain X).hom f.domain.prop (schematicDomain X).prop
      f.dense_domain (schematicDomain_dense X))

/-- Restricting to the schematic locus preserves the rational-function quotient class. -/
theorem restrictToSchematicLocus_toRationalMap {X : AlgebraicSpace S} [IsDecent X]
    (f : PartialMap X (affineLine S)) :
    (restrictToSchematicLocus f).toRationalMap = f.toRationalMap :=
  f.restrict_toRationalMap _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the fixed residue spectrum maps to the point it represents. -/
theorem residuePoint_image {X : AlgebraicSpace S} [IsDecent X] (x : Points X)
    (z : Points (ofOver (residueSpecOver x))) :
    Points.map (X.fromSpecResidueField x) z = x := by
  let p := FieldValuedPoint.residuePoint x
  let q : FieldValuedPoint (ofOver (residueSpecOver x)) :=
    FieldValuedPoint.of p.K p.structureHom (𝟙 _)
  letI : Subsingleton (residueSpecOver x).left :=
    inferInstanceAs (Subsingleton (Spec (X.residueField x)))
  haveI : Subsingleton (Points (ofOver (residueSpecOver x))) :=
    (ofOver.pointsEquiv (residueSpecOver x)).symm.injective.subsingleton
  have hz : z = Points.mk q := Subsingleton.elim _ _
  rw [hz, Points.map_mk]
  exact FieldValuedPoint.mk_residuePoint x

/-- The residue-point spectrum at a generic point of an integral space lands
in every dense open. Reducedness is not used in this image assertion. -/
theorem genericResidue_range_subset_domain {X Y : AlgebraicSpace S}
    [IsIrreducible X] [IsDecent X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X Y) :
    Set.range (Points.map (X.fromSpecResidueField η)) ⊆
      Set.range (Points.map f.domain.hom) := by
  letI : IrreducibleSpace (Points X) := IsIrreducible.irreducibleSpace
    inferInstance (fun _ p hp hs ↦
      (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap)
  have hη' : IsGenericPoint η (Set.univ : Set (Points X)) := by
    change closure ({η} : Set (Points X)) = Set.univ
    have h : closure ({η} : Set (Points X)) ∈ irreducibleComponents (Points X) := hη
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using h
  letI : IsOpenImmersion f.domain.hom := f.domain.prop
  obtain ⟨z⟩ := (f.dense_domain (idObj X)
    (show Nonempty (Points X) from inferInstance)).map
    (Points.map (domainInfFst f.domain.hom (idObj X).hom))
  have hηmem : η ∈ Set.range (Points.map f.domain.hom) :=
    (hη'.mem_open_set_iff
      (OpenSubspace.isOpen_pointsSet (OpenSubspace.ofι f.domain.hom))).mpr
        ⟨Points.map f.domain.hom z, Set.mem_univ _, ⟨z, rfl⟩⟩
  rintro _ ⟨y, rfl⟩
  rw [residuePoint_image η y]
  exact hηmem

/-- Lift the actual generic-point morphism into the actual domain of a partial map,
using the open-immersion lift on scheme tests. -/
def domainLift {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    ofOver (residueSpecOver η) ⟶ f.domain.left :=
  letI : IsOpenImmersion f.domain.hom := f.domain.prop
  IsOpenImmersion.liftOfOver f.domain.hom (X.fromSpecResidueField η)
    (genericResidue_range_subset_domain hη f)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical domain lift factors the specified generic-point morphism. -/
theorem domainLift_over {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    domainLift hη f ≫ f.domain.hom = X.fromSpecResidueField η := by
  letI : IsOpenImmersion f.domain.hom := f.domain.prop
  exact @IsOpenImmersion.liftOfOver_fac S X f.domain.left f.domain.hom f.domain.prop
    (residueSpecOver η) (X.fromSpecResidueField η)
    (genericResidue_range_subset_domain hη f)

/-- The lift into the specified open domain is determined by its composite into `X`. -/
theorem domainLift_unique {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S))
    (g : ofOver (residueSpecOver η) ⟶ f.domain.left)
    (hg : g ≫ f.domain.hom = X.fromSpecResidueField η) :
    g = domainLift hη f := by
  letI : IsOpenImmersion f.domain.hom := f.domain.prop
  exact (cancel_mono f.domain.hom).mp (hg.trans (domainLift_over hη f).symm)

/-- Refining a dense domain preserves the actual generic-point lift. -/
theorem domainLift_refinement {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X)
    (f g : PartialMap X (affineLine S)) (a : g.domain ⟶ f.domain) :
    domainLift hη g ≫ a.left = domainLift hη f := by
  apply domainLift_unique hη f
  rw [Category.assoc, MorphismProperty.Over.w a]
  exact domainLift_over hη g

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates on the fixed residue spectrum form a ring homomorphism. -/
def residueCoordinate {X : AlgebraicSpace S} [IsDecent X] (η : Points X) :
    (ofOver (residueSpecOver η) ⟶ affineLine S) →+* X.residueField η where
  toFun g := (Scheme.ΓSpecIso (X.residueField η)).hom (coordHom (yonedaEquiv g))
  map_one' := by
    change (Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) 1)) = 1
    rw [coordHom_homOfCoord]
    exact map_one (Scheme.ΓSpecIso (X.residueField η)).hom.hom
  map_zero' := by
    change (Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) 0)) = 0
    rw [coordHom_homOfCoord]
    exact map_zero (Scheme.ΓSpecIso (X.residueField η)).hom.hom
  map_add' f g := by
    change (Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) (coordHom (yonedaEquiv f) + coordHom (yonedaEquiv g)))) = _
    rw [coordHom_homOfCoord]
    exact map_add (Scheme.ΓSpecIso (X.residueField η)).hom.hom _ _
  map_mul' f g := by
    change (Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) (coordHom (yonedaEquiv f) * coordHom (yonedaEquiv g)))) = _
    rw [coordHom_homOfCoord]
    exact map_mul (Scheme.ΓSpecIso (X.residueField η)).hom.hom _ _

set_option backward.isDefEq.respectTransparency false in
/-- The lift to an intersection projects to the lift to the first domain. -/
theorem domainLift_add_fst {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f g : PartialMap X (affineLine S)) :
    domainLift hη (f.add g) ≫ domainInfFst f.domain.hom g.domain.hom =
      domainLift hη f := by
  apply domainLift_unique hη f
  rw [Category.assoc]
  exact domainLift_over hη (f.add g)

set_option backward.isDefEq.respectTransparency false in
/-- The lift to an intersection projects to the lift to the second domain. -/
theorem domainLift_add_snd {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f g : PartialMap X (affineLine S)) :
    domainLift hη (f.add g) ≫ domainInfSnd f.domain.hom g.domain.hom =
      domainLift hη g := by
  apply domainLift_unique hη g
  rw [Category.assoc, ← domainInf_condition]
  exact domainLift_over hη (f.add g)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical identification of the preimage of a dense open with the
generic-point spectrum. Its inverse is the pullback lift of the identity and
the specified open-immersion lift. -/
def domainProjectionIso {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    domainInf (X.fromSpecResidueField η) f.domain.hom ≅ ofOver (residueSpecOver η) := by
  letI : IsOpenImmersion f.domain.hom := f.domain.prop
  let p := domainInfFst (X.fromSpecResidueField η) f.domain.hom
  let s := AlgebraicGeometry.AlgebraicSpace.pullbackLift (X.fromSpecResidueField η) f.domain.hom
    (𝟙 _) (domainLift hη f) (by
      rw [Category.id_comp]; exact (domainLift_over hη f).symm)
  have hs : s ≫ p = 𝟙 _ := AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  letI : Mono p := (AlgebraicGeometry.AlgebraicSpace.isPullback
    (X.fromSpecResidueField η) f.domain.hom).mono_fst_of_mono
  exact
    { hom := p
      inv := s
      hom_inv_id := (cancel_mono p).mp
        ((Category.assoc p s p).trans
          ((congrArg (fun t ↦ p ≫ t) hs).trans
            ((Category.comp_id p).trans (Category.id_comp p).symm)))
      inv_hom_id := hs }

/-- A generic point lies in every dense open, so this particular base-changed open
immersion is an isomorphism. This statement is not valid for arbitrary points. -/
theorem domainProjection_isIso {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    IsIso (domainInfFst (X.fromSpecResidueField η) f.domain.hom) :=
  (domainProjectionIso hη f).isIso_hom

set_option backward.isDefEq.respectTransparency false in
/-- A supplied factorization into a monomorphic field point induces an invertible
coordinate map. The comparison with the chosen ambient residue field is the
specified `Hom.residueFieldMap`, by its factorization specification. -/
theorem factorization_appTop_isIso {X Y : AlgebraicSpace S}
    [IsDecent X] [IsDecent Y] (i : Y ⟶ X) [Mono i]
    (p : FieldValuedPoint Y) [Mono p.hom] {η : Points X}
    (hη : Points.map i (Points.mk p) = η)
    (φ : (FieldValuedPoint.residuePoint η).Factorization (p.map i)) :
    IsIso φ.schemeHom.appTop := by
  subst η
  obtain ⟨τ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (inferInstanceAs (Mono p.hom)) (FieldValuedPoint.mk_residuePoint (Points.mk p))).1
  obtain ⟨χ⟩ := exists_residuePointFactor i (Points.mk p)
  let a := Over.homMk χ.schemeHom χ.fac_structure
  let b := Over.homMk φ.schemeHom φ.fac_structure
  let d := Over.homMk τ.schemeHom τ.fac_structure
  have hab : a ≫ b = d := by
    apply yoneda.map_injective
    change ofOverMap (a ≫ b) = ofOverMap d
    apply (cancel_mono (p.hom ≫ i)).mp
    have hmap : ofOverMap (a ≫ b) = ofOverMap a ≫ ofOverMap b := yoneda.map_comp a b
    have hb : ofOverMap b ≫ (p.hom ≫ i) =
        (FieldValuedPoint.residuePoint (Points.map i (Points.mk p))).hom := φ.fac_hom
    have ha : ofOverMap a ≫
        (FieldValuedPoint.residuePoint (Points.map i (Points.mk p))).hom =
        (FieldValuedPoint.residuePoint (Points.mk p)).hom ≫ i := χ.fac_hom
    have hd : ofOverMap d ≫ p.hom =
        (FieldValuedPoint.residuePoint (Points.mk p)).hom := τ.fac_hom
    rw [hmap, Category.assoc, hb, ha, ← Category.assoc, hd]
  have heq : χ.schemeHom ≫ φ.schemeHom = τ.schemeHom :=
    congrArg (fun k ↦ k.left) hab
  have hχ : IsIso
      ((Scheme.ΓSpecIso (X.residueField (Points.map i (Points.mk p)))).inv ≫
        χ.schemeHom.appTop ≫ (Scheme.ΓSpecIso (Y.residueField (Points.mk p))).hom) := by
    rw [← Hom.residueFieldMap_spec i (Points.mk p) χ]
    infer_instance
  haveI : IsIso χ.schemeHom.appTop :=
    (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp hχ)
  haveI : IsIso τ.schemeHom := FieldValuedPoint.Factorization.isIso_schemeHom_of_mono τ
  haveI : IsIso (φ.schemeHom.appTop ≫ χ.schemeHom.appTop) := by
    rw [← Scheme.Hom.comp_appTop, heq]
    infer_instance
  exact IsIso.of_isIso_comp_right φ.schemeHom.appTop χ.schemeHom.appTop

/-- A dense open scheme in an integral algebraic space is integral. -/
theorem integral_of_denseOpenScheme {X : AlgebraicSpace S} [IsIntegral X]
    (T : Over S) (ι : ofOver T ⟶ X) [IsOpenImmersion ι]
    (hd : DenseRange (Points.mapOfOver ι)) : AlgebraicGeometry.IsIntegral T.left := by
  letI : IrreducibleSpace (Points X) := IsIrreducible.irreducibleSpace
    inferInstance (fun _ p hp hs ↦
      (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap)
  have he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf ι := by
    apply MorphismProperty.relative_monotone
      (P := MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)) ?_ _
      (IsOpenImmersion.presheaf (f := ι))
    intro A B f hf
    letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
    change AlgebraicGeometry.Etale f.left
    infer_instance
  letI : Nonempty T.left := hd.nonempty
  have hi : Topology.IsOpenEmbedding (Points.mapOfOver ι) :=
    .of_continuous_injective_isOpenMap (Points.continuous_mapOfOver ι he)
      ((Points.map_injective_of_mono ι).comp (ofOver.pointsEquiv T).injective)
      (Points.isOpenMap_mapOfOver ι he)
  letI : IrreducibleSpace T.left := hi.irreducibleSpace
  letI : AlgebraicGeometry.IsReduced T.left :=
    (isReduced_iff_forallEtale X).mp inferInstance T ι he
  exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced T.left

/-- The generic point of a supplied integral dense open scheme maps to the specified
ambient generic point. -/
theorem map_genericPoint_of_denseOpenScheme {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X)
    (T : Over S) [AlgebraicGeometry.IsIntegral T.left]
    (ι : ofOver T ⟶ X) [IsOpenImmersion ι]
    (hd : DenseRange (Points.mapOfOver ι)) :
    Points.mapOfOver ι (genericPoint T.left) = η := by
  letI : IrreducibleSpace (Points X) := IsIrreducible.irreducibleSpace
    inferInstance (fun _ p hp hs ↦
      (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap)
  have he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf ι := by
    apply MorphismProperty.relative_monotone
      (P := MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)) ?_ _
      (IsOpenImmersion.presheaf (f := ι))
    intro A B f hf
    letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
    change AlgebraicGeometry.Etale f.left
    infer_instance
  have hg : IsGenericPoint (Points.mapOfOver ι (genericPoint T.left))
      (Set.univ : Set (Points X)) := by
    simpa only [Set.image_univ, hd.closure_range] using
      (genericPoint_spec T.left).image (Points.continuous_mapOfOver ι he)
  apply eq_of_mem_genericPoints (hy := hη)
  change closure ({Points.mapOfOver ι (genericPoint T.left)} : Set (Points X)) ∈
    irreducibleComponents (Points X)
  rw [hg.def, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

end GenericPointComparison

/-- Evaluate a partial function by lifting the generic point into its domain,
then extracting the actual affine-line coordinate and applying ΓSpecIso. -/
def PartialMap.evaluateGeneric {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    X.residueField η :=
  (Scheme.ΓSpecIso (X.residueField η)).hom
    (coordHom (yonedaEquiv (GenericPointComparison.domainLift hη f ≫ f.hom)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a section representative can be computed on any supplied lift
of the fixed residue-point morphism to that representative's actual domain. -/
theorem SchemeRationalFunctionComparison.sectionPartial_evaluate_of_lift
    {X : AlgebraicSpace S} [IsIntegral X] {η : Points X}
    (hη : η ∈ genericPoints X) (T : Over S) (ι : ofOver T ⟶ X)
    [IsOpenImmersion ι] (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W)
    (q : residueSpecOver η ⟶ SchemeRationalFunctionComparison.openOver T W)
    (hq : ofOverMap q ≫ SchemeRationalFunctionComparison.openMap T ι W =
      X.fromSpecResidueField η) :
    (SchemeRationalFunctionComparison.sectionPartial T ι hι W s).evaluateGeneric hη =
      (Scheme.ΓSpecIso (X.residueField η)).hom
        (q.left.appTop (W.1.topIso.inv s)) := by
  have hlift : ofOverMap q = GenericPointComparison.domainLift hη
      (SchemeRationalFunctionComparison.sectionPartial T ι hι W s) :=
    GenericPointComparison.domainLift_unique hη
      (SchemeRationalFunctionComparison.sectionPartial T ι hι W s) (ofOverMap q) hq
  unfold PartialMap.evaluateGeneric
  rw [← hlift]
  change (Scheme.ΓSpecIso (X.residueField η)).hom
    (coordHom (yonedaEquiv (yoneda.map q ≫ yoneda.map
      (homOfCoord (SchemeRationalFunctionComparison.openOver T W) (W.1.topIso.inv s))))) = _
  rw [← Functor.map_comp, yonedaEquiv_yoneda_map, coordHom_comp, coordHom_homOfCoord]

set_option backward.isDefEq.respectTransparency false in
/-- The section-to-quotient bridge commutes with residue evaluation along a supplied
factorization of the fixed ambient residue point through the scheme residue point. -/
theorem SchemeRationalFunctionComparison.sectionPartial_evaluate_residue
    {X : AlgebraicSpace S} [IsIntegral X] {η : Points X}
    (hη : η ∈ genericPoints X) (T : Over S) (ι : ofOver T ⟶ X)
    [IsOpenImmersion ι] (hι : IsDense ι)
    (W : Scheme.RationalFunction.DenseOpenIndex T.left)
    (s : Scheme.RationalFunction.sections T.left W) (t : T.left) (ht : t ∈ W.1)
    (φ : (FieldValuedPoint.residuePoint η).Factorization
      ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint t)).map ι)) :
    (SchemeRationalFunctionComparison.sectionPartial T ι hι W s).evaluateGeneric hη =
      (Scheme.ΓSpecIso (X.residueField η)).hom
        (φ.schemeHom.appTop ((Scheme.ΓSpecIso (T.left.residueField t)).inv
          (T.left.residue t (T.left.presheaf.germ W.1 t ht s)))) := by
  let a : residueSpecOver η ⟶
      Over.mk (T.left.fromSpecResidueField t ≫ T.hom) :=
    Over.homMk φ.schemeHom φ.fac_structure
  let q := a ≫ SchemeRationalFunctionComparison.residueOpenLift T W t ht
  have hq : ofOverMap q ≫ SchemeRationalFunctionComparison.openMap T ι W =
      X.fromSpecResidueField η := by
    change yoneda.map (a ≫ SchemeRationalFunctionComparison.residueOpenLift T W t ht) ≫
      (yoneda.map (SchemeRationalFunctionComparison.openInclusion T W) ≫ ι) = _
    rw [Functor.map_comp, Category.assoc, ← Category.assoc
      (yoneda.map (SchemeRationalFunctionComparison.residueOpenLift T W t ht)),
      ← Functor.map_comp, SchemeRationalFunctionComparison.residueOpenLift_inclusion]
    exact φ.fac_hom
  rw [SchemeRationalFunctionComparison.sectionPartial_evaluate_of_lift hη T ι hι W s q hq]
  change (Scheme.ΓSpecIso (X.residueField η)).hom
    (φ.schemeHom.appTop ((SchemeRationalFunctionComparison.residueOpenLift T W t ht).left.appTop
      (W.1.topIso.inv s))) = _
  congr 2
  exact (Scheme.ΓSpecIso (T.left.residueField t)).commRingCatIsoToRingEquiv.injective
    ((SchemeRationalFunctionComparison.residueOpenLift_section T W s t ht).trans
      ((Scheme.ΓSpecIso (T.left.residueField t)).inv_hom_id_apply _).symm)

/-- Agreement on a further dense open gives equal evaluations at the generic point. -/
theorem PartialMap.evaluateGeneric_equiv {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) {f g : PartialMap X (affineLine S)}
    (h : f.equiv g) : f.evaluateGeneric hη = g.evaluateGeneric hη := by
  obtain ⟨W, hW, a, b, hab⟩ := h
  let k : PartialMap X (affineLine S) := ⟨W, hW, a.left ≫ f.hom⟩
  have ha := GenericPointComparison.domainLift_refinement hη f k a
  have hb := GenericPointComparison.domainLift_refinement hη g k b
  have heq : GenericPointComparison.domainLift hη f ≫ f.hom =
      GenericPointComparison.domainLift hη g ≫ g.hom := by
    rw [← ha, ← hb, Category.assoc, Category.assoc]
    exact congrArg (fun t ↦ GenericPointComparison.domainLift hη k ≫ t) hab
  exact congrArg (fun t ↦ (Scheme.ΓSpecIso (X.residueField η)).hom
    (coordHom (yonedaEquiv t))) heq

/-- Evaluation can be computed on the actual dense schematic locus. -/
theorem PartialMap.evaluateGeneric_restrictToSchematicLocus {X : AlgebraicSpace S}
    [IsIntegral X] {η : Points X} (hη : η ∈ genericPoints X)
    (f : PartialMap X (affineLine S)) :
    (GenericPointComparison.restrictToSchematicLocus f).evaluateGeneric hη =
      f.evaluateGeneric hη :=
  PartialMap.evaluateGeneric_equiv hη (PartialMap.toRationalMap_eq_iff.mp
    (GenericPointComparison.restrictToSchematicLocus_toRationalMap f))

set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation respects the sum on the actual intersection of domains. -/
theorem PartialMap.evaluateGeneric_add {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f g : PartialMap X (affineLine S)) :
    (f.add g).evaluateGeneric hη = f.evaluateGeneric hη + g.evaluateGeneric hη := by
  change GenericPointComparison.residueCoordinate η
    (GenericPointComparison.domainLift hη (f.add g) ≫
      homAdd (domainInfFst f.domain.hom g.domain.hom ≫ f.hom)
        (domainInfSnd f.domain.hom g.domain.hom ≫ g.hom)) = _
  rw [comp_homAdd, ← Category.assoc, ← Category.assoc,
    GenericPointComparison.domainLift_add_fst, GenericPointComparison.domainLift_add_snd]
  exact map_add (GenericPointComparison.residueCoordinate η) _ _

set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation respects multiplication on the actual intersection of domains. -/
theorem PartialMap.evaluateGeneric_mul {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f g : PartialMap X (affineLine S)) :
    (f.mul g).evaluateGeneric hη = f.evaluateGeneric hη * g.evaluateGeneric hη := by
  have hfst : GenericPointComparison.domainLift hη (f.mul g) ≫
      domainInfFst f.domain.hom g.domain.hom = GenericPointComparison.domainLift hη f := by
    apply GenericPointComparison.domainLift_unique hη f
    rw [Category.assoc]
    exact GenericPointComparison.domainLift_over hη (f.mul g)
  have hsnd : GenericPointComparison.domainLift hη (f.mul g) ≫
      domainInfSnd f.domain.hom g.domain.hom = GenericPointComparison.domainLift hη g := by
    apply GenericPointComparison.domainLift_unique hη g
    rw [Category.assoc, ← domainInf_condition]
    exact GenericPointComparison.domainLift_over hη (f.mul g)
  change GenericPointComparison.residueCoordinate η
    (GenericPointComparison.domainLift hη (f.mul g) ≫
      homMul (domainInfFst f.domain.hom g.domain.hom ≫ f.hom)
        (domainInfSnd f.domain.hom g.domain.hom ≫ g.hom)) = _
  rw [comp_homMul, ← Category.assoc, ← Category.assoc, hfst, hsnd]
  exact map_mul (GenericPointComparison.residueCoordinate η) _ _

set_option backward.isDefEq.respectTransparency false in
/-- The rational-function evaluation homomorphism is quotient descent of actual partial evaluation. -/
def rationalFunctionRingToResidueField {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) :
    RationalFunction X →+* ULift.{u + 1} (X.residueField η) where
  toFun := Quotient.lift (fun f ↦ ULift.up (f.evaluateGeneric hη))
    (fun _ _ h ↦ congrArg ULift.up (PartialMap.evaluateGeneric_equiv hη h))
  map_one' := by
    change ULift.up (GenericPointComparison.residueCoordinate η
      (GenericPointComparison.domainLift hη (PartialMap.ofHom (homOne X)) ≫ homOne X)) = 1
    change ULift.up ((Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) 1))) = 1
    rw [coordHom_homOfCoord, map_one]
    rfl
  map_mul' := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g
    change ULift.up ((f.mul g).evaluateGeneric hη) =
      ULift.up (f.evaluateGeneric hη) * ULift.up (g.evaluateGeneric hη)
    rw [PartialMap.evaluateGeneric_mul]
    rfl
  map_zero' := by
    change ULift.up (GenericPointComparison.residueCoordinate η
      (GenericPointComparison.domainLift hη (PartialMap.ofHom (homZero X)) ≫ homZero X)) = 0
    change ULift.up ((Scheme.ΓSpecIso (X.residueField η)).hom
      (coordHom (homOfCoord (residueSpecOver η) 0))) = 0
    rw [coordHom_homOfCoord, map_zero]
    rfl
  map_add' := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g
    change ULift.up ((f.add g).evaluateGeneric hη) =
      ULift.up (f.evaluateGeneric hη) + ULift.up (g.evaluateGeneric hη)
    rw [PartialMap.evaluateGeneric_add]
    rfl

/-- Evaluation on a quotient representative is exactly its partial-map evaluation. -/
theorem rationalFunctionRingToResidueField_rep {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (f : PartialMap X (affineLine S)) :
    rationalFunctionRingToResidueField hη f.toRationalMap = ULift.up (f.evaluateGeneric hη) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On an integral dense open scheme, the comparison is the actual generic germ
followed by residue, transported along the supplied residue-point factorization. -/
theorem SchemeRationalFunctionComparison.fromScheme_evaluate_residue
    {X : AlgebraicSpace S} [IsIntegral X] {η : Points X}
    (hη : η ∈ genericPoints X) (T : Over S) [AlgebraicGeometry.IsIntegral T.left]
    (ι : ofOver T ⟶ X) [IsOpenImmersion ι] (hι : IsDense ι)
    (φ : (FieldValuedPoint.residuePoint η).Factorization
      ((FieldValuedPoint.ofScheme
        (Scheme.FieldValuedPoint.residuePoint (genericPoint T.left))).map ι))
    (f : Scheme.RationalFunction T.left) :
    rationalFunctionRingToResidueField hη
      (SchemeRationalFunctionComparison.fromScheme T ι hι f) =
      ULift.up ((Scheme.ΓSpecIso (X.residueField η)).hom
        (φ.schemeHom.appTop ((Scheme.ΓSpecIso (T.left.residueField (genericPoint T.left))).inv
          (T.left.rationalFunctionRingToPiResidueField f
            ⟨genericPoint T.left, by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _⟩)))) := by
  obtain ⟨W, s, rfl⟩ := Scheme.RationalFunction.exists_rep T.left f
  have ht : genericPoint T.left ∈ W.1 :=
    ((genericPoint_spec T.left).mem_open_set_iff W.1.isOpen).mpr
      (by simpa only [Set.univ_inter] using W.2.nonempty)
  rw [SchemeRationalFunctionComparison.fromScheme_stage,
    rationalFunctionRingToResidueField_rep,
    SchemeRationalFunctionComparison.sectionPartial_evaluate_residue hη T ι hι W s
      (genericPoint T.left) ht φ,
    Scheme.rationalFunctionRingToPiResidueField_apply,
    Scheme.rationalFunctionRingToPiStalk_stage_apply T.left W s _ ht]

/-- The specified evaluation is invertible: on a schematic neighbourhood of the
generic point it is the usual rational-function/stalk-residue comparison. -/
theorem rationalFunctionRingToResidueField_isIso {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) :
    IsIso (CommRingCat.ofHom (rationalFunctionRingToResidueField hη)) := by
  -- Eliminate the schematic representation only inside this proposition proof.
  obtain ⟨T, ⟨e⟩⟩ := IsScheme.spec (schematicLocus X).X
  let ι : ofOver T ⟶ X := e.inv ≫ (schematicLocus X).ι
  let e' : (schematicLocus X).X.functorOfPoints ≅ (ofOver T).functorOfPoints :=
    { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  letI : IsOpenImmersion ι :=
    ⟨MorphismProperty.RespectsIso.precomp
      (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)).presheaf
      e'.inv (schematicLocus X).ι (schematicLocus X).isOpenImmersion.presheaf⟩
  have hrange : Set.range (Points.map ι) = (schematicLocus X).pointsSet := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Points.map e.inv t, (Points.map_comp e.inv (schematicLocus X).ι t).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨Points.map e.hom y, ?_⟩
      change Points.map (e.inv ≫ (schematicLocus X).ι) (Points.map e.hom y) = _
      rw [Points.map_comp, ← Points.map_comp e.hom e.inv, e.hom_inv_id, Points.map_id]
  have hd : DenseRange (Points.mapOfOver ι) := by
    change Dense (Set.range (Points.map ι ∘ ofOver.pointsEquiv T))
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hrange]
    exact dense_schematicLocus_of_isDecent X
  have hι : IsDense ι := GenericPointComparison.isDense_of_dense_pointsSet
    (OpenSubspace.ofι ι) (by
      change Dense (Set.range (Points.map ι))
      rw [hrange]
      exact dense_schematicLocus_of_isDecent X)
  letI : AlgebraicGeometry.IsIntegral T.left :=
    GenericPointComparison.integral_of_denseOpenScheme T ι hd
  have ht := GenericPointComparison.map_genericPoint_of_denseOpenScheme hη T ι hd
  let t := genericPoint T.left
  let p : FieldValuedPoint (ofOver T) :=
    FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint t)
  haveI : Mono p.hom := by
    let j : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
      Over.homMk (T.left.fromSpecResidueField t) rfl
    have hm : Mono (T.left.fromSpecResidueField t) := inferInstance
    haveI : Mono j.left := hm
    haveI : Mono j := Over.mono_of_mono_left j
    refine ⟨fun {Z} a b h ↦ ?_⟩
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro u
    apply (cancel_mono j).mp
    exact congrArg (fun k : Z ⟶ ofOver T ↦ k.app U u) h
  haveI : Mono (p.map ι).hom := inferInstanceAs (Mono (p.hom ≫ ι))
  have hp : Points.mk (FieldValuedPoint.residuePoint η) = Points.mk (p.map ι) := by
    rw [FieldValuedPoint.mk_residuePoint]
    change η = Points.map ι (Points.mk p)
    rw [← ofOver.pointsEquiv_apply T t]
    exact ht.symm
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (inferInstanceAs (Mono (p.map ι).hom)) hp).1
  let φΓ : Γ(Spec (T.left.residueField t), ⊤) ⟶ Γ(Spec (X.residueField η), ⊤) :=
    φ.schemeHom.appTop
  haveI : IsIso φΓ :=
    GenericPointComparison.factorization_appTop_isIso ι p
      (by
        rw [Points.map_mk]
        exact hp.symm.trans (FieldValuedPoint.mk_residuePoint η)) φ
  let c : T.left.residueField t ⟶ X.residueField η :=
    (Scheme.ΓSpecIso (T.left.residueField t)).inv ≫ φΓ ≫
      (Scheme.ΓSpecIso (X.residueField η)).hom
  haveI : IsIso c := by dsimp only [c]; infer_instance
  let r : T.left.residueField t ≃+* X.residueField η :=
    (asIso c).commRingCatIsoToRingEquiv
  let ξ : _root_.genericPoints T.left :=
    ⟨t, by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _⟩
  haveI : Subsingleton (_root_.genericPoints T.left) := by
    apply Set.Subsingleton.coe_sort
    rw [genericPoints_eq_singleton]
    exact Set.subsingleton_singleton
  have hb : Function.Bijective (fun a : Scheme.RationalFunction T.left ↦
      T.left.rationalFunctionRingToPiResidueField a ξ) := by
    classical
    have h := Scheme.rationalFunctionRingToPiResidueField_bijective T.left
    constructor
    · intro a b hab
      apply h.injective
      funext z
      have hz : z = ξ := Subsingleton.elim _ _
      subst z
      exact hab
    · intro a
      obtain ⟨b, hba⟩ := h.surjective (Function.update (fun _ ↦ 0) ξ a)
      exact ⟨b, by simpa only [Function.update_self] using congrFun hba ξ⟩
  let er := SchemeRationalFunctionComparison.equiv T ι hι
  have hc (a : RationalFunction X) : rationalFunctionRingToResidueField hη a =
      ULift.up (r (T.left.rationalFunctionRingToPiResidueField (er a) ξ)) := by
    have h := SchemeRationalFunctionComparison.fromScheme_evaluate_residue
      hη T ι hι φ (RationalFunctionChart.map T ι a)
    rw [SchemeRationalFunctionComparison.fromScheme_chart] at h
    exact h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hb' : Function.Bijective (fun a : RationalFunction X ↦
      ULift.up (r (T.left.rationalFunctionRingToPiResidueField (er a) ξ))) :=
    ULift.up_bijective.comp (r.bijective.comp (hb.comp er.bijective))
  convert hb' using 1
  funext a
  exact hc a

/-- Canonical rational-function/residue-field equivalence, with its forward map fixed by evaluation. -/
def rationalFunctionRingEquivResidueField {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) :
    RationalFunction X ≃+* ULift.{u + 1} (X.residueField η) :=
  (@asIso _ _ _ _ (CommRingCat.ofHom (rationalFunctionRingToResidueField hη))
    (rationalFunctionRingToResidueField_isIso hη)).commRingCatIsoToRingEquiv

/-- The rational-function equivalence retains the explicitly constructed evaluation. -/
theorem rationalFunctionRingEquivResidueField_apply {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (a : RationalFunction X) :
    rationalFunctionRingEquivResidueField hη a = rationalFunctionRingToResidueField hη a :=
  rfl

/-- The inverse of the specified comparison is a left inverse to quotient evaluation. -/
theorem rationalFunctionRingToResidueField_left_inv {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) (a : RationalFunction X) :
    (rationalFunctionRingEquivResidueField hη).symm
      (rationalFunctionRingToResidueField hη a) = a :=
  (rationalFunctionRingEquivResidueField hη).symm_apply_apply a

/-- Quotient evaluation is a right inverse to the inverse of the specified comparison. -/
theorem rationalFunctionRingToResidueField_right_inv {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X)
    (a : ULift.{u + 1} (X.residueField η)) :
    rationalFunctionRingToResidueField hη
      ((rationalFunctionRingEquivResidueField hη).symm a) = a :=
  (rationalFunctionRingEquivResidueField hη).apply_symm_apply a

/-- The canonical identification through the common residue-field comparison. -/
def rationalFunctionRingEquivHenselianLocalRing {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) :
    RationalFunction X ≃+* henselianLocalRing X η :=
  (rationalFunctionRingEquivResidueField hη).trans
    (henselianLocalRingEquivResidueField hη).symm

/-- These fixed comparisons form a commuting triangle. -/
theorem rationalFunctionRingEquivResidueField_trans {X : AlgebraicSpace S} [IsIntegral X]
    {η : Points X} (hη : η ∈ genericPoints X) :
    (rationalFunctionRingEquivHenselianLocalRing hη).trans
      (henselianLocalRingEquivResidueField hη) = rationalFunctionRingEquivResidueField hη := by
  apply RingEquiv.ext
  intro a
  exact (henselianLocalRingEquivResidueField hη).apply_symm_apply _

/-- The rational-function ring is nontrivial since an integral space is nonempty and reduced. -/
instance nontrivialRationalFunction {X : AlgebraicSpace S} [IsIntegral X] :
    Nontrivial (RationalFunction X) :=
  sorry

/-- A nonzero rational function on an integral space is a unit: invert it on its
dense open nonvanishing locus. This proposition does not select a generic point. -/
theorem rationalFunction_isUnit_of_ne_zero {X : AlgebraicSpace S} [IsIntegral X]
    (f : RationalFunction X) (hf : f ≠ 0) : IsUnit f :=
  sorry

/-- The canonical total ring inverse makes rational functions a field without choosing a point. -/
instance instField_rationalFunctionRing {X : AlgebraicSpace S} [IsIntegral X] :
    Field (RationalFunction X) where
  inv := Ring.inverse
  nnqsmul := _
  qsmul := _
  mul_inv_cancel f hf := Ring.mul_inverse_cancel f (rationalFunction_isUnit_of_ne_zero f hf)
  inv_zero := Ring.inverse_zero _
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩

end AlgebraicGeometry.AlgebraicSpace
