module

public import ReasLib.AlgebraicGeometry.FormalScheme.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PseudoDiscrete
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Schemes as formal schemes

The comparison keeps the original scheme space and structure-sheaf rings, equips sections
with pseudo-discrete topology, and keeps the original morphism components.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace

namespace AlgebraicGeometry

namespace FormalSpectrum

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Quotient transition on sections along an identity inclusion is the identity. -/
theorem transition_self (U : Opens (OpenPrime A)) (I : Ideal A)
    (hI : TopologicalRing.Ideal.IsIdealOfDefinition I) :
    transition U hI hI le_rfl = RingHom.id _ := by
  unfold transition
  have hfactor : Ideal.Quotient.factor (le_refl I) = RingHom.id (A ⧸ I) := by
    ext a
    rfl
  simp only [hfactor, StructureSheaf.comap_id']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Quotient transitions on sections compose along inclusions of ideals of definition. -/
theorem transition_trans (U : Opens (OpenPrime A)) {I J K : Ideal A}
    (hI : TopologicalRing.Ideal.IsIdealOfDefinition I)
    (hJ : TopologicalRing.Ideal.IsIdealOfDefinition J)
    (hK : TopologicalRing.Ideal.IsIdealOfDefinition K) (hIJ : I ≤ J) (hJK : J ≤ K) :
    (transition U hJ hK hJK).comp (transition U hI hJ hIJ) =
      transition U hI hK (hIJ.trans hJK) := by
  unfold transition
  rw [← StructureSheaf.comap_comp]
  have hfactor : (Ideal.Quotient.factor hJK).comp (Ideal.Quotient.factor hIJ) =
      Ideal.Quotient.factor (hIJ.trans hJK) := by
    ext a
    rfl
  simp only [hfactor]

/-- Quotient transitions are continuous for the pseudo-discrete component topologies. -/
theorem continuous_transition (U : Opens (OpenPrime A)) {I J : Ideal A}
    (hI : TopologicalRing.Ideal.IsIdealOfDefinition I)
    (hJ : TopologicalRing.Ideal.IsIdealOfDefinition J) (hIJ : I ≤ J) :
    Continuous (transition U hI hJ hIJ) := by
  let f := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hIJ))
  let hVU : pullbackOpens U J hJ ≤ f ⁻¹ᵁ pullbackOpens U I hI :=
    pullbackOpens_subset_comap_factor U hI hJ hIJ
  exact (continuous_pseudoDiscreteRestriction (X := Spec (CommRingCat.of (A ⧸ J))) hVU).comp
    (continuous_pseudoDiscreteApp f (pullbackOpens U I hI))

/-- If zero is an ideal of definition, evaluating an inverse-limit section at zero is an
isomorphism. The inverse sends a section to its images under all quotient transitions. -/
def sectionsEquivZeroComponent (U : Opens (OpenPrime A))
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) :
    Sections U ≃+* componentType U ⊥ h0 where
  toFun s := s.component ⊥ h0
  invFun s := ofCompatible U (fun I => transition U h0 I.property bot_le s) (by
    intro I J hI hJ hIJ
    exact congrArg (fun f => f s) (transition_trans U h0 hI hJ bot_le hIJ))
  left_inv s := by
    apply Subtype.ext
    funext I
    exact s.property h0 I.property bot_le
  right_inv s := by
    change transition U h0 h0 bot_le s = s
    rw [transition_self]
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of a compatible family at zero is its zero-ideal component. -/
@[simp] theorem sectionsEquivZeroComponent_apply (U : Opens (OpenPrime A))
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) (s : Sections U) :
    sectionsEquivZeroComponent U h0 s = s.component ⊥ h0 := rfl

/-- The inverse comparison uses the quotient maps, at every ideal of definition. -/
@[simp] theorem sectionsEquivZeroComponent_symm_component (U : Opens (OpenPrime A))
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A))
    (s : componentType U ⊥ h0) (I : Ideal A)
    (hI : TopologicalRing.Ideal.IsIdealOfDefinition I) :
    ((sectionsEquivZeroComponent U h0).symm s).component I hI =
      transition U h0 hI bot_le s := rfl

/-- The zero-component comparison commutes with restriction to an open subset. -/
theorem sectionsEquivZeroComponent_restriction {U V : Opens (OpenPrime A)} (hVU : V ≤ U)
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) (s : Sections U) :
    sectionsEquivZeroComponent V h0 (restriction hVU s) =
      componentRestrict hVU ⊥ h0 (sectionsEquivZeroComponent U h0 s) := rfl

/-- Evaluation at zero is continuous for the product-subspace topology on compatible families. -/
theorem continuous_sectionsEquivZeroComponent (U : Opens (OpenPrime A))
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) :
    Continuous (sectionsEquivZeroComponent U h0) := by
  have h : Continuous (fun s : ComponentFamily U => s ⟨⊥, h0⟩) := continuous_apply _
  exact h.comp continuous_subtype_val

/-- The explicitly constructed inverse comparison is continuous on every quotient component. -/
theorem continuous_sectionsEquivZeroComponent_symm (U : Opens (OpenPrime A))
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) :
    Continuous (sectionsEquivZeroComponent U h0).symm := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro I
  exact continuous_transition U h0 I.property bot_le

omit [IsTopologicalRing A] in
/-- In the discrete topology, zero is an ideal of definition. -/
theorem bot_isIdealOfDefinition_of_discrete [DiscreteTopology A] :
    TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A) := by
  refine ⟨isOpen_discrete _, ?_, inferInstance, inferInstance⟩
  intro U hU
  refine ⟨1, ?_⟩
  intro a ha
  change a ∈ (⊥ : Ideal A) ^ 1 at ha
  rw [pow_one] at ha
  have ha0 : a = 0 := Ideal.mem_bot.mp ha
  simpa only [ha0] using mem_of_mem_nhds hU

/-- When zero is an ideal of definition, the formal-spectrum presheaf is the pushforward
of the pseudo-discrete structure presheaf of the zero quotient. -/
def structurePresheafIsoZeroComponent
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) :
    structurePresheaf A ≅
      (TopCat.ofHom (OpenPrime.homeomorphQuotientInv ⊥ h0)) _*
        pseudoDiscretePresheaf (Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A)))) :=
  NatIso.ofComponents (fun U =>
    { hom := ⟨(sectionsEquivZeroComponent (unop U) h0).toRingHom,
        continuous_sectionsEquivZeroComponent (unop U) h0⟩
      inv := ⟨(sectionsEquivZeroComponent (unop U) h0).symm.toRingHom,
        continuous_sectionsEquivZeroComponent_symm (unop U) h0⟩
      hom_inv_id := by
        apply Subtype.ext
        apply RingHom.ext
        intro s
        exact (sectionsEquivZeroComponent (unop U) h0).symm_apply_apply s
      inv_hom_id := by
        apply Subtype.ext
        apply RingHom.ext
        intro s
        exact (sectionsEquivZeroComponent (unop U) h0).apply_symm_apply s }) (by
      intro U V f
      apply Subtype.ext
      apply RingHom.ext
      intro s
      rfl)

end FormalSpectrum

/-- Pseudo-discrete section topology commutes with restriction to an open subscheme. -/
theorem pseudoDiscreteSectionTopology_restrict (X : Scheme.{u}) (U : X.Opens) (V : Opens U) :
    pseudoDiscreteSectionTopology (X.restrict U.isOpenEmbedding) V =
      pseudoDiscreteSectionTopology X (U.isOpenEmbedding.functor.obj V) := by
  apply le_antisymm
  · apply le_iInf
    intro W
    apply le_iInf
    intro hW
    apply le_iInf
    intro hWV
    let W' := (Opens.map U.inclusion').obj W
    have hWU : W ≤ U := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hWV hx
      exact y.property
    have hback : U.isOpenEmbedding.functor.obj W' = W := by
      dsimp only [W']
      rw [Opens.functor_map_eq_inf, inf_eq_left.mpr hWU]
    have hW' : IsCompact W'.carrier := by
      apply U.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
      change IsCompact (U.isOpenEmbedding.functor.obj W' : Set X)
      rwa [hback]
    have hW'V : W' ≤ V := by
      dsimp only [W']
      rw [← Opens.map_functor_eq V]
      exact Opens.comap_mono U.inclusion'.hom hWV
    have hbound := (iInf_le_of_le W' (iInf_le_of_le hW' (iInf_le _ hW'V)) :
      pseudoDiscreteSectionTopology (X.restrict U.isOpenEmbedding) V ≤ _)
    change pseudoDiscreteSectionTopology (X.restrict U.isOpenEmbedding) V ≤
      TopologicalSpace.induced
        (X.presheaf.map (homOfLE (U.isOpenEmbedding.functor.map (homOfLE hW'V)).le).op).hom
        (⊥ : TopologicalSpace Γ(X, U.isOpenEmbedding.functor.obj W')) at hbound
    let t (W : {W : X.Opens // W ≤ U.isOpenEmbedding.functor.obj V}) :
        TopologicalSpace Γ(X, U.isOpenEmbedding.functor.obj V) :=
      TopologicalSpace.induced (X.presheaf.map (homOfLE W.property).op).hom ⊥
    have heq : (⟨U.isOpenEmbedding.functor.obj W',
        (U.isOpenEmbedding.functor.map (homOfLE hW'V)).le⟩ :
        {W : X.Opens // W ≤ U.isOpenEmbedding.functor.obj V}) = ⟨W, hWV⟩ :=
      Subtype.ext hback
    exact hbound.trans_eq (congrArg t heq)
  · apply le_iInf
    intro W
    apply le_iInf
    intro hW
    apply le_iInf
    intro hWV
    have hWimage : IsCompact (U.isOpenEmbedding.functor.obj W : Set X) :=
      hW.image U.isOpenEmbedding.continuous
    exact (iInf_le_of_le (U.isOpenEmbedding.functor.obj W)
      (iInf_le_of_le hWimage (iInf_le _ (U.isOpenEmbedding.functor.map (homOfLE hWV)).le)) :
      pseudoDiscreteSectionTopology X (U.isOpenEmbedding.functor.obj V) ≤ _)

/-- An isomorphism of sheafed spaces of topological rings is local on ring stalks. -/
def LocallyTopologicallyRingedSpaceCat.isoOfSheafedSpaceIso {X Y : LocallyTopologicallyRingedSpaceCat.{u}}
    (e : X.toSheafedSpace ≅ Y.toSheafedSpace) : X ≅ Y where
  hom := ⟨e.hom, by
    intro x
    change IsLocalHom (((forget₂ TopCommRingCat CommRingCat).mapPresheaf.map e.hom.hom).stalkMap x).hom
    infer_instance⟩
  inv := ⟨e.inv, by
    intro x
    change IsLocalHom (((forget₂ TopCommRingCat CommRingCat).mapPresheaf.map e.inv.hom).stalkMap x).hom
    infer_instance⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- Every discrete commutative ring is admissible. -/
theorem FormalSpectrum.isAdmissibleRing_of_discrete {A : Type u} [CommRing A] [TopologicalSpace A]
    [DiscreteTopology A] : TopologicalRing.IsAdmissibleRing A where
  exists_ideal_isIdealOfDefinition := ⟨⊥, FormalSpectrum.bot_isIdealOfDefinition_of_discrete⟩
  isT2 := inferInstance
  isComplete := by
    have hLC : WeaklyLocallyCompactSpace A :=
      ⟨fun a => ⟨{a}, isCompact_singleton, (isOpen_discrete _).mem_nhds (by simp)⟩⟩
    letI : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
    letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
    letI : WeaklyLocallyCompactSpace A := hLC
    exact IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace

/-- The zero-component comparison identifies the pseudo-discrete zero-quotient spectrum
with the formal spectrum, as sheafed spaces of topological rings. -/
def FormalSpectrum.pseudoDiscreteZeroQuotientIso {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (h0 : TopologicalRing.Ideal.IsIdealOfDefinition (⊥ : Ideal A)) :
    pseudoDiscreteSheafedSpace (Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A)))) ≅
      FormalSpectrum.sheafedSpace A :=
  SheafedSpace.isoMk (PresheafedSpace.isoOfComponents
    (TopCat.isoOfHomeo (FormalSpectrum.OpenPrime.homeomorphQuotient ⊥ h0).symm)
    (FormalSpectrum.structurePresheafIsoZeroComponent h0).symm)

/-- The pseudo-discrete construction on structure sheaves, with the original scheme maps. -/
def pseudoDiscreteSheafedSpaceFunctor : Scheme.{u} ⥤ SheafedSpace TopCommRingCat.{u} where
  obj := pseudoDiscreteSheafedSpace
  map f := ⟨{
    base := f.base
    c := {
      app := fun U => ⟨pseudoDiscreteApp f (unop U), continuous_pseudoDiscreteApp f (unop U)⟩
      naturality := by
        intro U V g
        apply Subtype.ext
        exact congrArg CommRingCat.Hom.hom (f.toPshHom.c.naturality g) } }⟩
  map_id X := by
    apply InducedCategory.hom_ext
    apply PresheafedSpace.ext _ _ rfl
    simp only [eqToHom_refl, Functor.whiskerRight_id']
    exact Category.comp_id _
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply PresheafedSpace.ext _ _ rfl
    simp only [eqToHom_refl, Functor.whiskerRight_id']
    exact Category.comp_id _

/-- The pseudo-discrete sheafed-space construction commutes with open restriction. -/
def pseudoDiscreteRestrictIso (X : Scheme.{u}) (U : X.Opens) :
    pseudoDiscreteSheafedSpace (X.restrict U.isOpenEmbedding) ≅
      (pseudoDiscreteSheafedSpace X).restrict U.isOpenEmbedding :=
  SheafedSpace.isoMk (PresheafedSpace.isoOfComponents (Iso.refl _)
    (NatIso.ofComponents (fun V =>
      { hom := ⟨RingHom.id _, by
          change Continuous[pseudoDiscreteSectionTopology (X.restrict U.isOpenEmbedding) (unop V),
            pseudoDiscreteSectionTopology X (U.isOpenEmbedding.functor.obj (unop V))] id
          rw [pseudoDiscreteSectionTopology_restrict]
          exact @continuous_id _ (pseudoDiscreteSectionTopology X
            (U.isOpenEmbedding.functor.obj (unop V)))⟩
        inv := ⟨RingHom.id _, by
          change Continuous[pseudoDiscreteSectionTopology X (U.isOpenEmbedding.functor.obj (unop V)),
            pseudoDiscreteSectionTopology (X.restrict U.isOpenEmbedding) (unop V)] id
          rw [pseudoDiscreteSectionTopology_restrict]
          exact @continuous_id _ (pseudoDiscreteSectionTopology X
            (U.isOpenEmbedding.functor.obj (unop V)))⟩
        hom_inv_id := by rfl
        inv_hom_id := by rfl }) (by intro V W f; rfl)))

namespace FormalScheme

/-- The underlying ring stalks of the pseudo-discrete structure sheaf are local rings. -/
theorem ofScheme_isLocalRing (X : Scheme.{u}) :
    ∀ x : X.carrier,
      IsLocalRing ((LocallyTopologicallyRingedSpaceCat.ringPresheaf
        (pseudoDiscreteSheafedSpace X)).stalk x) := by
  intro x
  change IsLocalRing (X.presheaf.stalk x)
  infer_instance

/-- Every point of a scheme with its pseudo-discrete sheaf has an admissible formal affine
neighbourhood. -/
theorem ofScheme_local_affine (X : Scheme.{u}) :
    ∀ x : X.carrier,
      ∃ (U : OpenNhds x) (A : TopCommRingCat.{u})
        (hA : TopologicalRing.IsAdmissibleRing A),
        Nonempty ((LocallyTopologicallyRingedSpaceCat.ofSheafedSpace
          (pseudoDiscreteSheafedSpace X) (ofScheme_isLocalRing X)).restrict
            U.isOpenEmbedding ≅ spf A hA) := by
  intro x
  obtain ⟨U, R, ⟨e⟩⟩ := X.local_affine x
  letI : TopologicalSpace R := ⊥
  letI : DiscreteTopology R := ⟨rfl⟩
  let A := TopCommRingCat.of R
  have hA : TopologicalRing.IsAdmissibleRing A := FormalSpectrum.isAdmissibleRing_of_discrete
  refine ⟨U, A, hA, ⟨?_⟩⟩
  apply LocallyTopologicallyRingedSpaceCat.isoOfSheafedSpaceIso
  let er : X.restrict U.isOpenEmbedding ≅ Spec R :=
    Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso e
  let eb : Spec R ≅ Spec (CommRingCat.of (R ⧸ (⊥ : Ideal R))) :=
    Scheme.Spec.mapIso (RingEquiv.quotientBot R).toCommRingCatIso.op
  exact (pseudoDiscreteRestrictIso X U.1).symm ≪≫
    pseudoDiscreteSheafedSpaceFunctor.mapIso er ≪≫
    pseudoDiscreteSheafedSpaceFunctor.mapIso eb ≪≫
    FormalSpectrum.pseudoDiscreteZeroQuotientIso FormalSpectrum.bot_isIdealOfDefinition_of_discrete

/-- The formal scheme with the original scheme space and pseudo-discrete structure sheaf. -/
def ofScheme (X : Scheme.{u}) : FormalScheme.{u} :=
  ofLocallyTopologicallyRingedSpace
    (LocallyTopologicallyRingedSpaceCat.ofSheafedSpace
      (pseudoDiscreteSheafedSpace X) (ofScheme_isLocalRing X)) (ofScheme_local_affine X)

/-- Forgetting topology in the formal scheme associated to a scheme recovers its section rings. -/
theorem ofScheme_forget (X : Scheme.{u}) (U : X.Opens) :
    (forget₂ TopCommRingCat CommRingCat).obj ((ofScheme X).presheaf.obj (op U)) =
      X.presheaf.obj (op U) := rfl

/-- The formal scheme associated to a scheme has the same underlying space. -/
theorem ofScheme_carrier (X : Scheme.{u}) : (ofScheme X).carrier = X.carrier := rfl

end FormalScheme

namespace Scheme

/-- The original scheme component maps are natural between pseudo-discrete structure presheaves. -/
theorem toFormalSchemeC_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {U V : (Opens Y)ᵒᵖ} (g : U ⟶ V),
      (pseudoDiscretePresheaf Y).map g ≫
        (⟨pseudoDiscreteApp f (unop V), continuous_pseudoDiscreteApp f (unop V)⟩ :
          (pseudoDiscretePresheaf Y).obj V ⟶ (f.base _* pseudoDiscretePresheaf X).obj V) =
      (⟨pseudoDiscreteApp f (unop U), continuous_pseudoDiscreteApp f (unop U)⟩ :
          (pseudoDiscretePresheaf Y).obj U ⟶ (f.base _* pseudoDiscretePresheaf X).obj U) ≫
        (f.base _* pseudoDiscretePresheaf X).map g := by
  intro U V g
  apply Subtype.ext
  exact congrArg CommRingCat.Hom.hom (f.toPshHom.c.naturality g)

/-- The sheaf map induced by the original component ring homomorphisms of a scheme morphism. -/
def toFormalSchemeC {X Y : Scheme.{u}} (f : X ⟶ Y) :
    pseudoDiscretePresheaf Y ⟶ f.base _* pseudoDiscretePresheaf X where
  app U := ⟨pseudoDiscreteApp f (unop U), continuous_pseudoDiscreteApp f (unop U)⟩
  naturality {sourceOpen targetOpen} restriction :=
    toFormalSchemeC_naturality f (U := sourceOpen) (V := targetOpen) restriction

/-- The comparison presheafed-space morphism uses the original base map and component maps. -/
def toFormalSchemeSheafedHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (pseudoDiscreteSheafedSpace X).toPresheafedSpace ⟶
      (pseudoDiscreteSheafedSpace Y).toPresheafedSpace where
  base := f.base
  c := toFormalSchemeC f

/-- The comparison morphism is local on underlying ring stalks. -/
theorem toFormalSchemeLTRSHom_isLocalHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ x : X.carrier, IsLocalHom (LocallyTopologicallyRingedSpaceCat.stalkRingHom
      (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage
        (X := pseudoDiscreteSheafedSpace X) (Y := pseudoDiscreteSheafedSpace Y)
        (toFormalSchemeSheafedHom f)) x) := by
  intro x
  change IsLocalHom (f.stalkMap x).hom
  infer_instance

/-- The local morphism induced by a scheme morphism with pseudo-discrete structure sheaves. -/
def toFormalSchemeLTRSHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    LocallyTopologicallyRingedSpaceCat.Hom
      (FormalScheme.ofScheme X).toLocallyTopologicallyRingedSpace
      (FormalScheme.ofScheme Y).toLocallyTopologicallyRingedSpace :=
  LocallyTopologicallyRingedSpaceCat.Hom.ofSheafedHom
    (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage (toFormalSchemeSheafedHom f))
    (toFormalSchemeLTRSHom_isLocalHom f)

/-- The comparison on morphisms preserves identities. -/
theorem toFormalScheme_map_id (X : Scheme.{u}) :
    (⟨toFormalSchemeLTRSHom (𝟙 X)⟩ :
      FormalScheme.Hom (FormalScheme.ofScheme X) (FormalScheme.ofScheme X)) =
      FormalScheme.id (FormalScheme.ofScheme X) := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  apply InducedCategory.hom_ext
  apply PresheafedSpace.ext _ _ rfl
  simp
  exact Category.comp_id _

/-- The comparison on morphisms preserves composition. -/
theorem toFormalScheme_map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (⟨toFormalSchemeLTRSHom (f ≫ g)⟩ :
      FormalScheme.Hom (FormalScheme.ofScheme X) (FormalScheme.ofScheme Z)) =
      FormalScheme.comp ⟨toFormalSchemeLTRSHom f⟩ ⟨toFormalSchemeLTRSHom g⟩ := by
  apply InducedCategory.hom_ext
  apply Subtype.ext
  apply InducedCategory.hom_ext
  apply PresheafedSpace.ext _ _ rfl
  simp
  exact Category.comp_id _

/-- The comparison functor from schemes to formal schemes with pseudo-discrete structure sheaves. -/
def toFormalScheme : Scheme.{u} ⥤ FormalScheme.{u} where
  obj := FormalScheme.ofScheme
  map f := ⟨toFormalSchemeLTRSHom f⟩
  map_id := toFormalScheme_map_id
  map_comp := toFormalScheme_map_comp

/-- The scheme-to-formal-scheme comparison functor is full. -/
instance instFullToFormalScheme : toFormalScheme.{u}.Full where
  map_surjective {X Y} f := by
    let p : X.toPresheafedSpace ⟶ Y.toPresheafedSpace :=
      (forget₂ TopCommRingCat CommRingCat).mapPresheaf.map
        f.toLTRSHom.toSheafedHom.hom
    let g : X ⟶ Y := ⟨{ toHom := p, prop := f.toLTRSHom.property }⟩
    refine ⟨g, ?_⟩
    apply InducedCategory.hom_ext
    apply Subtype.ext
    apply InducedCategory.hom_ext
    apply PresheafedSpace.ext _ _ rfl
    simp
    exact Category.comp_id _

/-- The scheme-to-formal-scheme comparison functor is faithful. -/
instance instFaithfulToFormalScheme : toFormalScheme.{u}.Faithful where
  map_injective {X Y} f g h := by
    have hp := congrArg (fun k : toFormalScheme.obj X ⟶ toFormalScheme.obj Y =>
      (forget₂ TopCommRingCat CommRingCat).mapPresheaf.map
        k.toLTRSHom.toSheafedHom.hom) h
    apply Scheme.Hom.ext'
    apply LocallyRingedSpace.Hom.ext'
    exact hp

/-- The comparison functor preserves underlying topological spaces. -/
theorem toFormalScheme_obj_carrier (X : Scheme.{u}) :
    (toFormalScheme.obj X).carrier = X.carrier := rfl

/-- The comparison functor preserves the original continuous base map of each scheme morphism. -/
theorem toFormalScheme_map_base {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (FormalScheme.Hom.toLTRSHom (toFormalScheme.map f)).toSheafedHom.hom.base = f.base := rfl

end Scheme

end AlgebraicGeometry
