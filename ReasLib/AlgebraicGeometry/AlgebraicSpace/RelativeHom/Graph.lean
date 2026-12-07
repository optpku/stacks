module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.MorphismFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Graph
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.BaseChange

/-!
# Graph of a relative morphism as a Hilbert point

The graph of a morphism `f : Z_T ⟶ X_T` over `T` is the closed subspace
`Γ_f ⊂ (Z ×_B X)_T`. Under the standing hypotheses this yields a natural
transformation `Mor_B(Z, X) ⟶ Hilb_{Z ×_B X / B}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.Quot (fiber fiberMap)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Z B X : AlgebraicSpace S}

/-- The structure morphism `(Z ×_B X) ⟶ B`. -/
abbrev productHom (z : Z ⟶ B) (x : X ⟶ B) : pullback z x ⟶ B :=
  pullback.fst z x ≫ z

-- The private map is unfolded by the exposed product comparison.
set_option backward.privateInPublic true in
/-- The map between pullbacks over `Z` induced by swapping the factors of `T ×_B Z`. -/
private abbrev productFiberIso_symmetryMap (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    pullback (pullback.fst z x) (pullback.snd σ.hom z) ⟶
      pullback (pullback.fst z x) (pullback.fst z σ.hom) :=
  pullback.map (pullback.fst z x) (pullback.snd σ.hom z)
    (pullback.fst z x) (pullback.fst z σ.hom)
    (𝟙 (pullback z x)) (pullbackSymmetry σ.hom z).hom (𝟙 Z)
    ((Category.comp_id (pullback.fst z x)).trans (Category.id_comp (pullback.fst z x)).symm)
    ((Category.comp_id (pullback.snd σ.hom z)).trans
      (pullbackSymmetry_hom_comp_fst σ.hom z).symm)

-- The exposed comparison uses the private concrete pullback map in its definition.
set_option backward.privateInPublic true in
/-- The canonical identification `(Z_T ×_T X_T) ≅ (Z ×_B X)_T`. -/
def productFiberIso (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    pullback (pullback.fst σ.hom z) (pullback.fst σ.hom x) ≅
      fiber (productHom z x) σ :=
  pullbackRightPullbackFstIso σ.hom x (pullback.fst σ.hom z) ≪≫
    pullback.congrHom
      (pullback.condition :
        pullback.fst σ.hom z ≫ σ.hom = pullback.snd σ.hom z ≫ z)
      (rfl : x = x) ≪≫
    (pullbackRightPullbackFstIso z x (pullback.snd σ.hom z)).symm ≪≫
    pullbackSymmetry (pullback.snd σ.hom z) (pullback.fst z x) ≪≫
    asIso (productFiberIso_symmetryMap z x σ) ≪≫
    pullbackRightPullbackFstIso z σ.hom (pullback.fst z x)

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of `productFiberIso.hom` recovers the map to `Z`. -/
theorem productFiberIso_hom_fst (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    (productFiberIso z x σ).hom ≫ pullback.fst (productHom z x) σ.hom ≫ pullback.fst z x =
      pullback.fst (pullback.fst σ.hom z) (pullback.fst σ.hom x) ≫
        pullback.snd σ.hom z := by
  simp only [productHom, productFiberIso, productFiberIso_symmetryMap,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    pullbackRightPullbackFstIso_hom_fst, pullbackRightPullbackFstIso_hom_fst_assoc,
    pullbackRightPullbackFstIso_hom_snd, pullbackRightPullbackFstIso_hom_snd_assoc,
    pullbackRightPullbackFstIso_inv_fst, pullbackRightPullbackFstIso_inv_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_fst, pullbackRightPullbackFstIso_inv_snd_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc,
    Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of `productFiberIso.hom` recovers the map to `T`. -/
theorem productFiberIso_hom_snd (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    (productFiberIso z x σ).hom ≫ pullback.snd (productHom z x) σ.hom =
      pullback.fst (pullback.fst σ.hom z) (pullback.fst σ.hom x) ≫
        pullback.fst σ.hom z := by
  simp only [productHom, productFiberIso, productFiberIso_symmetryMap,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    pullbackRightPullbackFstIso_hom_fst, pullbackRightPullbackFstIso_hom_fst_assoc,
    pullbackRightPullbackFstIso_hom_snd, pullbackRightPullbackFstIso_hom_snd_assoc,
    pullbackRightPullbackFstIso_inv_fst, pullbackRightPullbackFstIso_inv_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_fst, pullbackRightPullbackFstIso_inv_snd_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc,
    Category.comp_id, Category.id_comp]

/-- The graph of a relative morphism, transported to `(Z ×_B X)_T`. -/
def graphImmersion (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    pullback σ.hom z ⟶ fiber (productHom z x) σ :=
  pullback.graph (pullback.fst σ.hom z) (pullback.fst σ.hom x) b.left (Over.w b) ≫
    (productFiberIso z x σ).hom

/-- The composite of the graph immersion with the projection to `T` is
`Z_T ⟶ T`. -/
theorem graphImmersion_fst (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    graphImmersion z x σ b ≫ pullback.snd (productHom z x) σ.hom =
      pullback.fst σ.hom z := by
  simp only [graphImmersion, Category.assoc, productFiberIso_hom_snd]
  simp only [pullback.graph, pullback.lift_fst_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The composite of the graph immersion with the projection to `X` recovers
the original morphism. -/
theorem graphImmersion_snd (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    graphImmersion z x σ b ≫ pullback.fst (productHom z x) σ.hom ≫ pullback.snd z x =
      b.left ≫ pullback.snd σ.hom x := by
  simp only [graphImmersion, pullback.graph, productHom, productFiberIso, productFiberIso_symmetryMap,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    pullbackRightPullbackFstIso_hom_fst, pullbackRightPullbackFstIso_hom_fst_assoc,
    pullbackRightPullbackFstIso_hom_snd, pullbackRightPullbackFstIso_hom_snd_assoc,
    pullbackRightPullbackFstIso_inv_fst, pullbackRightPullbackFstIso_inv_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_fst, pullbackRightPullbackFstIso_inv_snd_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullbackRightPullbackFstIso_inv_snd_snd_assoc,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc,
    Category.comp_id, Category.id_comp]

/-- The graph of a relative morphism is a closed immersion when `X ⟶ B` is
separated. -/
instance instIsClosedImmersion_graphImmersion (z : Z ⟶ B) (x : X ⟶ B)
    (σ : SchemeOver B) (b : BaseChangeMorphism z x σ.hom) [Separated x] :
    IsClosedImmersion (graphImmersion z x σ b) := by
  letI : Separated (pullback.fst σ.hom x) :=
    Separated.of_isPullback (IsPullback.of_hasPullback σ.hom x).flip inferInstance
  let e : (pullback (pullback.fst σ.hom z) (pullback.fst σ.hom x)).functorOfPoints ≅
      (fiber (productHom z x) σ).functorOfPoints :=
    { hom := (productFiberIso z x σ).hom
      inv := (productFiberIso z x σ).inv
      hom_inv_id := (productFiberIso z x σ).hom_inv_id
      inv_hom_id := (productFiberIso z x σ).inv_hom_id }
  letI : IsIso e.hom := e.isIso_hom
  constructor
  exact (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion :
      MorphismProperty Scheme.{u})).presheaf
    (pullback.graph (pullback.fst σ.hom z) (pullback.fst σ.hom x) b.left (Over.w b))
    e.hom).mpr (inferInstance : IsClosedImmersion
      (pullback.graph (pullback.fst σ.hom z) (pullback.fst σ.hom x)
        b.left (Over.w b))).presheaf

/-- A closed subspace of `(Z ×_B X)_T` whose structure morphism to `T` is of
finite presentation, flat, and proper. -/
abbrev FiberPoint (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :=
  Hilbert.Point (productHom z x) σ

/-- Two closed subspaces of a product fibre represent the same Hilbert point when
their ideal sheaves agree. -/
abbrev Rel {z : Z ⟶ B} {x : X ⟶ B} {σ : SchemeOver B}
    (p q : FiberPoint z x σ) : Prop := Hilbert.Rel p q

/-- The structure morphism of the graph is of finite presentation, flat, and proper. -/
theorem graphPoint_properties (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    [Separated x] [FinitePresentation z] [Flat z] [Proper z]
    (b : BaseChangeMorphism z x σ.hom) :
    FinitePresentation (graphImmersion z x σ b ≫ pullback.snd (productHom z x) σ.hom) ∧
      Flat (graphImmersion z x σ b ≫ pullback.snd (productHom z x) σ.hom) ∧
      Proper (graphImmersion z x σ b ≫ pullback.snd (productHom z x) σ.hom) := by
  rw [graphImmersion_fst]
  exact ⟨FinitePresentation.of_isPullback
      (IsPullback.of_hasPullback σ.hom z).flip inferInstance,
    Flat.of_isPullback (IsPullback.of_hasPullback σ.hom z).flip inferInstance,
    Proper.of_isPullback (IsPullback.of_hasPullback σ.hom z).flip inferInstance⟩

/-- The graph of a relative morphism, as a fibre point of `(Z ×_B X)_T`. -/
def graphPoint (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    [Separated x] [FinitePresentation z] [Flat z] [Proper z]
    (b : BaseChangeMorphism z x σ.hom) : FiberPoint z x σ where
  subspace := ClosedSubspace.ofι (graphImmersion z x σ b)
  isFinitePresentation := (graphPoint_properties z x σ b).1
  isFlat := (graphPoint_properties z x σ b).2.1
  isProper := (graphPoint_properties z x σ b).2.2

/-- The closed subspace of `graphPoint` is the graph immersion. -/
theorem graphPoint_subspace (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    [Separated x] [FinitePresentation z] [Flat z] [Proper z]
    (b : BaseChangeMorphism z x σ.hom) :
    (graphPoint z x σ b).subspace = ClosedSubspace.ofι (graphImmersion z x σ b) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The projection of the graph immersion to `Z` is the original projection. -/
theorem graphImmersion_toZ (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    graphImmersion z x σ b ≫ pullback.fst (productHom z x) σ.hom ≫
      pullback.fst z x = pullback.snd σ.hom z := by
  simp only [graphImmersion, Category.assoc, productFiberIso_hom_fst,
    pullback.graph, pullback.lift_fst_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction commutes with the graph immersion. -/
theorem graphImmersion_baseChange (z : Z ⟶ B) (x : X ⟶ B) {σ τ : SchemeOver B}
    (h : τ ⟶ σ) (b : BaseChangeMorphism z x σ.hom) :
    graphImmersion z x τ (restrict z x h b) ≫ fiberMap (productHom z x) h =
      baseChangeMap z h ≫ graphImmersion z x σ b := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc,
        Quot.fiberMap_fst, Category.assoc, graphImmersion_toZ, baseChangeMap_snd]
    · simp only [Category.assoc,
        Quot.fiberMap_fst, Category.assoc, graphImmersion_snd]
      change BaseChangeMorphism.toMap (restrict z x h b) =
        baseChangeMap z h ≫ BaseChangeMorphism.toMap b
      simp only [restrict, BaseChangeMorphism.toMap_ofMap]
  · simp only [Category.assoc, Quot.fiberMap_snd]
    rw [← Category.assoc, graphImmersion_fst, graphImmersion_fst, baseChangeMap_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The graph of a restriction is the base change of the original graph. -/
theorem graphImmersion_isPullback (z : Z ⟶ B) (x : X ⟶ B) {σ τ : SchemeOver B}
    (h : τ ⟶ σ) (b : BaseChangeMorphism z x σ.hom) :
    IsPullback (graphImmersion z x τ (restrict z x h b)) (baseChangeMap z h)
      (fiberMap (productHom z x) h) (graphImmersion z x σ b) := by
  have hz : IsPullback (pullback.fst τ.hom z) (baseChangeMap z h)
      ((ofOverFunctor S).map h.left) (pullback.fst σ.hom z) := by
    refine IsPullback.of_bot ?_ (baseChangeMap_fst z h).symm
      (IsPullback.of_hasPullback σ.hom z)
    simpa only [baseChangeMap_snd, CostructuredArrow.w h] using
      (IsPullback.of_hasPullback τ.hom z)
  have hp : IsPullback (pullback.snd (productHom z x) τ.hom)
      (fiberMap (productHom z x) h) ((ofOverFunctor S).map h.left)
      (pullback.snd (productHom z x) σ.hom) := by
    refine IsPullback.of_bot ?_ (Quot.fiberMap_snd _ h).symm
      (IsPullback.of_hasPullback (productHom z x) σ.hom).flip
    erw [Quot.fiberMap_fst, CostructuredArrow.w h]
    exact (IsPullback.of_hasPullback (productHom z x) τ.hom).flip
  refine IsPullback.of_right ?_ (graphImmersion_baseChange z x h b) hp
  simpa only [graphImmersion_fst] using hz

/-- Restriction of a graph along `T' ⟶ T` is the pullback of the graph point. -/
theorem graphPoint_pullback (z : Z ⟶ B) (x : X ⟶ B) {σ τ : SchemeOver B}
    [Separated x] [FinitePresentation z] [Flat z] [Proper z]
    (h : τ ⟶ σ) (b : BaseChangeMorphism z x σ.hom) :
    Rel (graphPoint z x τ (restrict z x h b)) ((graphPoint z x σ b).pullback h) := by
  apply (Hilbert.Rel_iff_overIso _ _).mpr
  rw [Hilbert.Point.pullback_subspace]
  exact ⟨Over.isoMk
    ((graphImmersion_isPullback z x h b).isoIsPullback _ _
      (inverseImage_isPullback (fiberMap (productHom z x) h)
        (graphImmersion z x σ b)))
    ((graphImmersion_isPullback z x h b).isoIsPullback_hom_fst _ _
      (inverseImage_isPullback (fiberMap (productHom z x) h)
        (graphImmersion z x σ b)))⟩

/-- The Hilbert functor of the relative product. -/
abbrev hilb (z : Z ⟶ B) (x : X ⟶ B) : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1) :=
  Hilbert.functor (productHom z x)

/-- The Hilbert functor of the relative product agrees with its finite-presentation
specialization whenever the product morphism is of finite presentation. -/
def hilbToHilbert {S : Scheme.{u}} {Z B X : AlgebraicSpace S}
    (z : Z ⟶ B) (x : X ⟶ B) [FinitePresentation (productHom z x)] :
    hilb z x ⟶ Hilbert.hilbert (productHom z x) := 𝟙 (hilb z x)

/-- The graph transformation `Mor_B(Z, X) ⟶ Hilb_{Z ×_B X / B}`. -/
def graph (z : Z ⟶ B) (x : X ⟶ B) [Separated x]
    [FinitePresentation z] [Flat z] [Proper z] :
    mor z x ⟶ hilb z x where
  app σ :=
    TypeCat.ofHom fun b ↦
      _root_.Quotient.mk (Hilbert.setoid (productHom z x) σ.unop) (graphPoint z x σ.unop b)
  naturality := by
    intro σ τ h
    apply ConcreteCategory.hom_ext
    intro b
    exact _root_.Quotient.sound (graphPoint_pullback z x h.unop b)

/-- The component of the graph transformation at a scheme over `B` sends a
morphism to the class of its graph. -/
theorem graph_app (z : Z ⟶ B) (x : X ⟶ B) [Separated x]
    [FinitePresentation z] [Flat z] [Proper z] (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    (graph z x).app (op σ) b =
      _root_.Quotient.mk (Hilbert.setoid (productHom z x) σ) (graphPoint z x σ b) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Taking graphs is injective on morphisms over every test scheme. -/
theorem graph_app_injective (z : Z ⟶ B) (x : X ⟶ B) [Separated x]
    [FinitePresentation z] [Flat z] [Proper z] (σ : SchemeOver B) :
    Function.Injective fun b ↦ (graph z x).app (op σ) b := by
  intro b c h
  change BaseChangeMorphism z x σ.hom at b c
  have hid : (graphPoint z x σ b).subspace.idealSheaf =
      (graphPoint z x σ c).subspace.idealSheaf :=
    _root_.Quotient.exact h
  obtain ⟨f, hf⟩ := (ClosedSubspace.idealSheaf_le_iff
    (graphPoint z x σ b).subspace (graphPoint z x σ c).subspace).mp
      (le_of_eq hid.symm)
  change pullback σ.hom z ⟶ pullback σ.hom z at f
  change f ≫ graphImmersion z x σ c = graphImmersion z x σ b at hf
  have hz (a : BaseChangeMorphism z x σ.hom) :
      graphImmersion z x σ a ≫ pullback.fst (productHom z x) σ.hom ≫
        pullback.fst z x = pullback.snd σ.hom z := by
    simp only [graphImmersion, Category.assoc, productFiberIso_hom_fst,
      pullback.graph, pullback.lift_fst_assoc, Category.id_comp]
  have fid : f = 𝟙 (pullback σ.hom z) := by
    apply pullback.hom_ext
    · have ht := congrArg (fun k ↦ k ≫ pullback.snd (productHom z x) σ.hom) hf
      simpa only [Category.assoc, graphImmersion_fst, Category.id_comp] using ht
    · have ht := congrArg (fun k ↦ k ≫ pullback.fst (productHom z x) σ.hom ≫
          pullback.fst z x) hf
      simpa only [Category.assoc, hz, Category.id_comp] using ht
  rw [fid, Category.id_comp] at hf
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (Over.w b).trans (Over.w c).symm
  · have ht := congrArg (fun k ↦ k ≫ pullback.fst (productHom z x) σ.hom ≫
        pullback.snd z x) hf
    simpa only [graphImmersion_snd] using ht.symm

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
