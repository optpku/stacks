module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Covering
public import ReasLib.CategoryTheory.Sites.Topos.Retraction
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Change of universe for chosen small pro-étale sites

A scheme-compatible inclusion of chosen presentations induces a retraction of
small pro-étale topoi and canonical comparisons of abelian sheaf cohomology.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Functor
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite

variable {X Y : ChosenBigProetaleSite.{u, v}}

/-- Carrier postcomposition along a scheme-compatible functor preserves the
weakly étale object property of a chosen small pro-étale site. -/
theorem smallObjects_map_post (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme) (U : smallSite X S) :
    smallObjects Y (ι.obj S) ((smallInclusion X S ⋙ Over.post ι).obj U) := by
  change WeaklyEtale (Y.toScheme.map (ι.map U.obj.hom))
  exact (MorphismProperty.arrow_mk_iso_iff (@WeaklyEtale)
    (Arrow.isoMk (e.app U.obj.left) (e.app S)
      (e.hom.naturality U.obj.hom).symm)).mpr U.property

/-- The inclusion of nested chosen small pro-étale sites induced by a
scheme-compatible carrier functor. On objects it sends `U / S` in the smaller
presentation to the same structural morphism viewed in the larger
presentation. -/
def smallNestedInclusion (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    smallSite X S ⥤ smallSite Y (ι.obj S) :=
  (smallObjects Y (ι.obj S)).lift (smallInclusion X S ⋙ Over.post ι)
    (smallObjects_map_post S ι e)

/-- The nested small inclusion sits over carrier postcomposition via the
small-to-big inclusion of the larger presentation. -/
theorem smallNestedInclusion_obj (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme) (U : smallSite X S) :
    (smallInclusion Y (ι.obj S)).obj ((smallNestedInclusion S ι e).obj U) =
      (Over.post ι).obj U.obj := rfl

/-- The nested small inclusion triangle is the identity after including into
the larger chosen big slice. -/
def smallNestedInclusion_comp_smallInclusion (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    smallNestedInclusion S ι e ⋙ smallInclusion Y (ι.obj S) ≅
      smallInclusion X S ⋙ Over.post ι :=
  (smallObjects Y (ι.obj S)).liftCompιIso (smallInclusion X S ⋙ Over.post ι)
    (smallObjects_map_post S ι e)

/-- The nested small-inclusion triangle isomorphism is the identity on
objects of the larger chosen big slice. -/
theorem smallNestedInclusion_comp_smallInclusion_hom_app (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    (U : smallSite X S) :
    (smallNestedInclusion_comp_smallInclusion S ι e).hom.app U =
      𝟙 ((smallNestedInclusion S ι e ⋙ smallInclusion Y (ι.obj S)).obj U) := rfl

/-- The nested small inclusion sends `S / S` to the identity object of the
larger small site. -/
def smallNestedInclusion_obj_smallTerminalObject_iso (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    (smallNestedInclusion S ι e).obj (smallTerminalObject X S) ≅
      smallTerminalObject Y (ι.obj S) :=
  (smallObjects Y (ι.obj S)).isoMk (eqToIso (congrArg Over.mk (ι.map_id S)))

/-- The identity-object identification for the nested small inclusion is the
identity on the underlying source scheme of the larger presentation. -/
theorem smallNestedInclusion_obj_smallTerminalObject_iso_hom_left (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    ((smallInclusion Y (ι.obj S)).map
        (smallNestedInclusion_obj_smallTerminalObject_iso S ι e).hom).left =
      𝟙 (ι.obj S) := sorry

/-- The nested small inclusion sends the final object `S / S` of the smaller
site to a final object of the larger small site. -/
def smallNestedInclusion_obj_smallTerminalObject (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    IsTerminal ((smallNestedInclusion S ι e).obj (smallTerminalObject X S)) :=
  (smallTerminalObjectIsTerminal Y (ι.obj S)).ofIso
    (smallNestedInclusion_obj_smallTerminalObject_iso S ι e).symm

/-- The scheme-compatible nested small inclusion is full. -/
theorem smallNestedInclusion_full (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    (smallNestedInclusion S ι e).Full := by
  letI := X.fullyFaithful.full
  letI := X.fullyFaithful.faithful
  letI := Y.fullyFaithful.faithful
  letI : (smallInclusion X S).Full := (smallObjects X S).fullyFaithfulι.full
  letI : (smallInclusion Y (ι.obj S)).Faithful :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.faithful
  letI : ι.Full := Functor.Full.of_comp_faithful_iso e
  letI : ι.Faithful := Functor.Faithful.of_comp_iso e
  exact Functor.Full.of_comp_faithful_iso
    (smallNestedInclusion_comp_smallInclusion S ι e)

/-- The scheme-compatible nested small inclusion is faithful. -/
theorem smallNestedInclusion_faithful (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    (smallNestedInclusion S ι e).Faithful := by
  letI := X.fullyFaithful.faithful
  letI : (smallInclusion X S).Faithful := (smallObjects X S).fullyFaithfulι.faithful
  letI : ι.Faithful := Functor.Faithful.of_comp_iso e
  exact Functor.Faithful.of_comp_iso
    (smallNestedInclusion_comp_smallInclusion S ι e)

/-- The nested small inclusion preserves fibre products. -/
theorem smallNestedInclusion_preservesPullbacks (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    PreservesLimitsOfShape WalkingCospan (smallNestedInclusion S ι e) := by
  letI := X.hasPullbacks
  letI := Y.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI := Y.fullyFaithful.full
  letI := Y.fullyFaithful.faithful
  letI : PreservesLimitsOfShape WalkingCospan (ι ⋙ Y.toScheme) :=
    preservesLimitsOfShape_of_natIso e.symm
  letI : PreservesLimitsOfShape WalkingCospan ι :=
    preservesLimitsOfShape_of_reflects_of_preserves ι Y.toScheme
  letI : PreservesLimitsOfShape WalkingCospan
      (Over.post (X := S) ι ⋙ Over.forget (ι.obj S)) := by
    rw [Over.post_forget_eq_forget_comp]
    infer_instance
  letI : PreservesLimitsOfShape WalkingCospan (Over.post (X := S) ι) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget (ι.obj S))
  letI := smallInclusion_preservesFiniteLimits X S
  letI : PreservesLimitsOfShape WalkingCospan
      (smallNestedInclusion S ι e ⋙ smallInclusion Y (ι.obj S)) :=
    preservesLimitsOfShape_of_natIso (smallNestedInclusion_comp_smallInclusion S ι e).symm
  letI : (smallInclusion Y (ι.obj S)).Full :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.full
  letI : (smallInclusion Y (ι.obj S)).Faithful :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.faithful
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (smallNestedInclusion S ι e) (smallInclusion Y (ι.obj S))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The nested small inclusion is continuous for the chosen small pro-étale
topologies inherited from the scheme covering specifications. -/
theorem smallNestedInclusion_isContinuous (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    :
    (smallNestedInclusion S ι e).IsContinuous (smallTopology X S)
      (smallTopology Y (ι.obj S)) := by
  let F := smallNestedInclusion S ι e
  let G := toProEt Y (ι.obj S)
  letI := Y.fullyFaithful.full
  letI := Y.fullyFaithful.faithful
  letI : (smallInclusion Y (ι.obj S)).Full :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.full
  letI : (smallInclusion Y (ι.obj S)).Faithful :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.faithful
  let a : G ⋙ Scheme.ProEt.forget (Y.toScheme.obj (ι.obj S)) ≅
      smallInclusion Y (ι.obj S) ⋙ Over.post Y.toScheme :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : G.Full := Functor.Full.of_comp_faithful_iso a
  letI : G.Faithful := Functor.Faithful.of_comp_iso a
  have hmap {U : smallSite X S} (R : Presieve U)
      (hR : R ∈ smallPrecoverage X S U) :
      Sieve.generate (R.map F) ∈ smallTopology Y (ι.obj S) (F.obj U) := by
    obtain ⟨I, V, g, rfl⟩ := R.exists_eq_ofArrows
    have hc : Presieve.ofArrows (fun i ↦ X.toScheme.obj (V i).obj.left)
        (fun i ↦ X.toScheme.map (g i).hom.left) ∈
        Scheme.proetalePrecoverage (X.toScheme.obj U.obj.left) := by
      obtain ⟨𝒰, h𝒰⟩ := X.spec.covering_exists_cover hR
      simp only [Presieve.overEquiv_apply, Presieve.map_ofArrows,
        smallInclusion, ObjectProperty.ι_obj, ObjectProperty.ι_map,
        Over.forget_obj, Over.forget_map] at h𝒰
      rw [h𝒰]
      exact 𝒰.mem₀
    let E : Precoverage.ZeroHypercover Scheme.proetalePrecoverage
        (X.toScheme.obj U.obj.left) :=
      { I₀ := I
        X := fun i ↦ X.toScheme.obj (V i).obj.left
        f := fun i ↦ X.toScheme.map (g i).hom.left
        mem₀ := hc }
    let E' := E.pushforward (e.app U.obj.left).inv
      (Precoverage.mem_coverings_of_isIso (J := Scheme.proetalePrecoverage) _)
    let E'' : PreZeroHypercover (Y.toScheme.obj (ι.obj U.obj.left)) :=
      { I₀ := I
        X := fun i ↦ Y.toScheme.obj (ι.obj (V i).obj.left)
        f := fun i ↦ Y.toScheme.map (ι.map (g i).hom.left) }
    let a : E'' ≅ E'.toPreZeroHypercover :=
      PreZeroHypercover.isoMk (Equiv.refl I)
        (fun i ↦ e.app (V i).obj.left) (by
          intro i
          change e.hom.app _ ≫ X.toScheme.map (g i).hom.left ≫ e.inv.app _ =
            Y.toScheme.map (ι.map (g i).hom.left)
          simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app,
            Category.comp_id] using
            congrArg (fun h ↦ h ≫ e.inv.app U.obj.left)
              (e.hom.naturality (g i).hom.left).symm)
    have hc' : (Presieve.ofArrows V g).map (F ⋙ G) ∈
        Scheme.ProEt.precoverage (Y.toScheme.obj (ι.obj S)) (G.obj (F.obj U)) := by
      change ((Presieve.ofArrows V g).map (F ⋙ G)).map
        (Scheme.ProEt.forget _ ⋙ Over.forget _) ∈ Scheme.proetalePrecoverage _
      rw [Presieve.map_ofArrows, Presieve.map_ofArrows]
      change E''.presieve₀ ∈ Scheme.proetalePrecoverage _
      exact PreZeroHypercover.presieve₀_mem_of_iso a.symm E'.mem₀
    have hc'' : ((Presieve.ofArrows V g).map F).map G ∈
        Scheme.ProEt.precoverage (Y.toScheme.obj (ι.obj S)) (G.obj (F.obj U)) := by
      simpa only [Presieve.map_ofArrows, Functor.comp_obj, Functor.comp_map] using hc'
    have h := G.cover_lift (smallTopology Y (ι.obj S))
      (Scheme.ProEt.topology _) (Precoverage.generate_mem_toGrothendieck hc'')
    rw [Sieve.generate_map_eq_functorPushforward,
      Sieve.functorPullback_functorPushforward_eq G] at h
    exact h
  letI := smallSiteHasPullbacks X S
  letI : PreservesLimitsOfShape WalkingCospan F :=
    smallNestedInclusion_preservesPullbacks S ι e
  constructor
  intro H
  have hH := (isSheaf_iff_isSheaf_of_type _ _).mp H.property
  change Presieve.IsSheaf (smallPrecoverage X S).toGrothendieck (F.op ⋙ H.obj)
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro U V a R hR
  rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate,
    Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks]
  apply hH.isSheafFor
  obtain ⟨I, W, g, rfl⟩ := R.exists_eq_ofArrows
  rw [← Presieve.ofArrows_pullback, Presieve.map_ofArrows]
  exact Precoverage.mem_coverings_of_isPullback
    (J := (smallTopology Y (ι.obj S)).toPrecoverage)
    (fun i ↦ F.map (g i)) (by
      rw [GrothendieckTopology.mem_toPrecoverage_iff]
      simpa only [Presieve.map_ofArrows] using hmap (Presieve.ofArrows W g) hR)
    (F.map a) (fun i ↦ F.map (pullback.snd (g i) a))
    (fun i ↦ F.map (pullback.fst (g i) a))
    (fun i ↦ (IsPullback.of_hasPullback (g i) a).flip.map F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The nested small inclusion is cocontinuous for the chosen small pro-étale
 topologies. Ambient covers are refined in the smaller presentation. -/
theorem smallNestedInclusion_isCocontinuous (S : X.carrier)
    (ι : X.carrier ⥤ Y.carrier) (e : ι ⋙ Y.toScheme ≅ X.toScheme) :
    (smallNestedInclusion S ι e).IsCocontinuous (smallTopology X S)
      (smallTopology Y (ι.obj S)) := by
  let F := smallNestedInclusion S ι e
  let G := toProEt Y (ι.obj S)
  let H := toProEt X S
  let b : Functor.fromPUnit (Y.toScheme.obj (ι.obj S)) ≅
      Functor.fromPUnit (X.toScheme.obj S) :=
    NatIso.ofComponents (fun _ ↦ e.app S)
  let E : (Y.toScheme.obj (ι.obj S)).ProEt ≌ (X.toScheme.obj S).ProEt :=
    MorphismProperty.Comma.mapRightIso (P := @WeaklyEtale) (Q := ⊤) (W := ⊤)
      (𝟭 Scheme) b
  let B := E.functor
  letI : B.IsContinuous (Scheme.ProEt.topology (Y.toScheme.obj (ι.obj S)))
      (Scheme.ProEt.topology (X.toScheme.obj S)) := by
    have hmap {U : (Y.toScheme.obj (ι.obj S)).ProEt} (R : Presieve U)
        (hR : R ∈ Scheme.ProEt.precoverage _ U) :
        Sieve.generate (R.map B) ∈ Scheme.ProEt.topology _ (B.obj U) := by
      apply Precoverage.generate_mem_toGrothendieck
      change (R.map B).map (Scheme.ProEt.forget _ ⋙ Over.forget _) ∈
        Scheme.proetalePrecoverage _
      obtain ⟨I, V, g, rfl⟩ := R.exists_eq_ofArrows
      rw [Presieve.map_ofArrows, Presieve.map_ofArrows]
      change Presieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (g i).left) ∈
        Scheme.proetalePrecoverage _
      change (Presieve.ofArrows V g).map (Scheme.ProEt.forget _ ⋙ Over.forget _) ∈
        Scheme.proetalePrecoverage _ at hR
      rw [Presieve.map_ofArrows] at hR
      change Presieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (g i).left) ∈
        Scheme.proetalePrecoverage _ at hR
      exact hR
    constructor
    intro L
    have hL := (isSheaf_iff_isSheaf_of_type _ _).mp L.property
    change Presieve.IsSheaf (Scheme.ProEt.precoverage _).toGrothendieck (B.op ⋙ L.obj)
    rw [Precoverage.isSheaf_toGrothendieck_iff]
    intro U V c R hR
    rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate,
      Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks]
    apply hL.isSheafFor
    obtain ⟨I, W, g, rfl⟩ := R.exists_eq_ofArrows
    rw [← Presieve.ofArrows_pullback, Presieve.map_ofArrows]
    exact Precoverage.mem_coverings_of_isPullback
      (J := (Scheme.ProEt.topology (X.toScheme.obj S)).toPrecoverage)
      (fun i ↦ B.map (g i)) (by
        rw [GrothendieckTopology.mem_toPrecoverage_iff]
        simpa only [Presieve.map_ofArrows] using hmap (Presieve.ofArrows W g) hR)
      (B.map c) (fun i ↦ B.map (pullback.snd (g i) c))
      (fun i ↦ B.map (pullback.fst (g i) c))
      (fun i ↦ (IsPullback.of_hasPullback (g i) c).flip.map B)
  let a : F ⋙ (G ⋙ B) ≅ H :=
    NatIso.ofComponents (fun U ↦ MorphismProperty.Over.isoMk
      (e.app U.obj.left) (e.hom.naturality U.obj.hom).symm) (by
        intro U V f
        apply MorphismProperty.Over.Hom.ext
        exact e.hom.naturality f.hom.left)
  letI : (F ⋙ (G ⋙ B)).IsCocontinuous (smallTopology X S)
      (Scheme.ProEt.topology (X.toScheme.obj S)) :=
    Functor.IsCocontinuous.of_iso a.symm
  letI := Y.fullyFaithful.full
  letI := Y.fullyFaithful.faithful
  letI : (smallInclusion Y (ι.obj S)).Full :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.full
  letI : (smallInclusion Y (ι.obj S)).Faithful :=
    (smallObjects Y (ι.obj S)).fullyFaithfulι.faithful
  let c : G ⋙ Scheme.ProEt.forget (Y.toScheme.obj (ι.obj S)) ≅
      smallInclusion Y (ι.obj S) ⋙ Over.post Y.toScheme :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : G.Full := Functor.Full.of_comp_faithful_iso c
  letI : G.Faithful := Functor.Faithful.of_comp_iso c
  letI : (G ⋙ B).IsContinuous (smallTopology Y (ι.obj S))
      (Scheme.ProEt.topology (X.toScheme.obj S)) :=
    Functor.isContinuous_comp G B _ (Scheme.ProEt.topology _) _
  constructor
  intro U R hR
  have h := (F ⋙ (G ⋙ B)).cover_lift (smallTopology X S)
    (Scheme.ProEt.topology (X.toScheme.obj S))
    ((CoverPreserving.of_isContinuous (G ⋙ B) _ _).cover_preserve hR)
  change ((R.functorPushforward (G ⋙ B)).functorPullback (G ⋙ B)).functorPullback F ∈
    smallTopology X S U at h
  rw [Sieve.functorPullback_functorPushforward_eq (G ⋙ B)] at h
  exact h

/-- Continuous pullback of set-valued sheaves along the nested inclusion preserves finite limits. -/
theorem smallNestedInclusion_sheafPullback_preservesFiniteLimits (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    : PreservesFiniteLimits (@Functor.sheafPullback _ _ _ _ (smallNestedInclusion S ι e) (Type w) _
        (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
        (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e)
        (Type w) _ (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
        inferInstance inferInstance).isRightAdjoint) :=
  sorry

/-- The continuous morphism from the larger chosen small pro-étale topos to the smaller one. -/
def smallNestedInclusion_continuousMorphism (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    : MorphismOfTopoiIn.{max u v, max u v, u, u, w} (smallTopology X S) (smallTopology Y (ι.obj S)) :=
  (@Functor.morphismOfTopoiInOfContinuous _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
      (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e) inferInstance inferInstance
      (smallNestedInclusion_sheafPullback_preservesFiniteLimits S ι e))

/-- The cocontinuous morphism from the smaller chosen small pro-étale topos to the larger one. -/
def smallNestedInclusion_cocontinuousMorphism (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : MorphismOfTopoiIn.{max u v, max u v, u, u, w} (smallTopology Y (ι.obj S)) (smallTopology X S) :=
  (@Functor.morphismOfTopoiInOfCocontinuous _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
      (smallTopology Y (ι.obj S)) (smallNestedInclusion_isCocontinuous S ι e) inferInstance inferInstance)

/-- The continuous and cocontinuous topos morphisms form a retraction on inverse images. -/
def smallNestedInclusion_comp_inverseImageIso (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) (Type w)]
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : (MorphismOfTopoiIn.comp (smallNestedInclusion_continuousMorphism.{u, v, w} S ι e)
      (smallNestedInclusion_cocontinuousMorphism.{u, v, w} S ι e)).inverseImage ≅
      (MorphismOfTopoiIn.id (smallTopology X S)).inverseImage :=
  (@Retraction.compInverseImageIso _ _ _ _ (smallTopology X S) (smallTopology Y (ι.obj S))
      (smallNestedInclusion S ι e) (smallNestedInclusion_full S ι e) (smallNestedInclusion_faithful S ι e)
      (smallNestedInclusion_isContinuous S ι e) (smallNestedInclusion_isCocontinuous S ι e) inferInstance
      inferInstance inferInstance (smallNestedInclusion_sheafPullback_preservesFiniteLimits S ι e)
      inferInstance inferInstance)

/-- The forward retraction map is the canonical continuous-adjunction retraction map. -/
theorem smallNestedInclusion_comp_inverseImageIso_hom (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) (Type w)]
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : (smallNestedInclusion_comp_inverseImageIso S ι e).hom = (@Retraction.compInverseImageIso _ _ _ _
        (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion S ι e)
        (smallNestedInclusion_full S ι e) (smallNestedInclusion_faithful S ι e)
        (smallNestedInclusion_isContinuous S ι e) (smallNestedInclusion_isCocontinuous S ι e) inferInstance
        inferInstance inferInstance (smallNestedInclusion_sheafPullback_preservesFiniteLimits S ι e)
        inferInstance inferInstance).hom :=
  rfl

/-- Cocontinuous inverse image is canonically isomorphic to continuous direct image. -/
def smallNestedInclusion_pushforward_iso_inverseImage (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) (Type w)]
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : (smallNestedInclusion_cocontinuousMorphism.{u, v, w} S ι e)⁻¹ ≅
      (smallNestedInclusion_continuousMorphism.{u, v, w} S ι e)_* :=
  (@CocontinuousPullback.comparisonIso.{w} _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
      (smallTopology Y (ι.obj S)) inferInstance inferInstance (smallNestedInclusion_isContinuous S ι e)
      (smallNestedInclusion_isCocontinuous S ι e) inferInstance)

/-- The forward inverse-image comparison is the canonical sheafification comparison. -/
theorem smallNestedInclusion_pushforward_iso_inverseImage_hom (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) (Type w)]
    [HasWeakSheafify (smallTopology Y (ι.obj S)) (Type w)]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ (Type w),
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : (smallNestedInclusion_pushforward_iso_inverseImage S ι e).hom =
      (@CocontinuousPullback.comparison.{w} _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
          (smallTopology Y (ι.obj S)) inferInstance inferInstance (smallNestedInclusion_isContinuous S ι e)
          (smallNestedInclusion_isCocontinuous S ι e) inferInstance) :=
  rfl

/-- Restriction of abelian sheaves from the larger chosen small site to the smaller one. -/
def smallNestedInclusion_abelianRestriction (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    : Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w} ⥤ Sheaf (smallTopology X S) AddCommGrpCat.{w} :=
  (@Functor.sheafPushforwardContinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
      (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e))

/-- Cocontinuous direct image of abelian sheaves to the larger chosen small site. -/
def smallNestedInclusion_abelianPushforward (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    : Sheaf (smallTopology X S) AddCommGrpCat.{w} ⥤ Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w} :=
  (@Functor.sheafPushforwardCocontinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
      (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isCocontinuous S ι e)
      inferInstance)

/-- Continuous inverse image of abelian sheaves to the larger chosen small site. -/
def smallNestedInclusion_abelianPullback (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasWeakSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    : Sheaf (smallTopology X S) AddCommGrpCat.{w} ⥤ Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w} :=
  (@Functor.sheafPullback _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _ (smallTopology X S)
      (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
      (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e)
      AddCommGrpCat.{w} _ (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous
      S ι e) inferInstance inferInstance).isRightAdjoint)

/-- Continuous inverse image of abelian sheaves along the nested inclusion preserves finite limits. -/
theorem smallNestedInclusion_abelianPullback_preservesFiniteLimits (S : X.carrier) (ι : X.carrier ⥤
    Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    : PreservesFiniteLimits (smallNestedInclusion_abelianPullback.{u, v, w} S ι e) :=
  sorry

/-- Restriction along the nested inclusion preserves injective abelian sheaves by its left-exact left
    adjoint. -/
theorem smallNestedInclusion_abelianRestriction_preservesInjectiveObjects (S : X.carrier) (ι : X.carrier ⥤
    Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    : (smallNestedInclusion_abelianRestriction.{u, v, w} S ι e).PreservesInjectiveObjects :=
  (@Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms _ _ _ _
    (smallNestedInclusion_abelianPullback.{u, v, w} S ι e) (smallNestedInclusion_abelianRestriction.{u, v,
        w} S ι e) (@Functor.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w}
        _ (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
        (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e)
        AddCommGrpCat.{w} _ (smallTopology X S) (smallTopology Y (ι.obj S))
        (smallNestedInclusion_isContinuous S ι e) inferInstance inferInstance).isRightAdjoint)
        (@preservesMonomorphisms_of_preservesLimitsOfShape _ _ _ _ (smallNestedInclusion_abelianPullback.{u,
        v, w} S ι e)
      (@PreservesFiniteLimits.preservesFiniteLimits _ _ _ _ (smallNestedInclusion_abelianPullback.{u, v, w}
          S ι e)
        (smallNestedInclusion_abelianPullback_preservesFiniteLimits S ι e) WalkingCospan inferInstance
            inferInstance)))

/-- Derived global sections of a restricted abelian sheaf agree with those on the larger site. -/
def smallNestedInclusion_cohomology_restrict (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    (p : ℕ) (F' : Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})
    : ((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).obj
        ((smallNestedInclusion_abelianRestriction.{u, v, w} S ι e).obj F') ≅ ((Sheaf.Γ (smallTopology Y
        (ι.obj S)) AddCommGrpCat.{w}).rightDerived p).obj F' :=
  (@RightDerived.precompObjIso _ _ _ _ _ _ _ _ _ (smallNestedInclusion_abelianRestriction.{u, v, w} S ι e)
      (Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w})
      (@Functor.sheafPushforwardContinuous_additive _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
          (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)) inferInstance
          (smallNestedInclusion_abelianRestriction_preservesInjectiveObjects S ι e)
      (inferInstance : (@siteAbelianInverseImageExact _ _ _ _ (smallTopology X S) (smallTopology Y (ι.obj
          S)) (smallNestedInclusion S ι e) (smallNestedInclusion_isContinuous S ι e)
          (smallNestedInclusion_isCocontinuous S ι e) inferInstance inferInstance).obj.PreservesHomology)
          inferInstance inferInstance p F').symm ≪≫
    ((@SiteAbelianSectionsDerived.derivedGlobalSectionsIso _ _ _ _ (smallTopology X S) (smallTopology Y
        (ι.obj S)) (smallNestedInclusion S ι e)
      (smallNestedInclusion_isContinuous S ι e) (smallNestedInclusion_isCocontinuous S ι e) inferInstance
          inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance p (smallTerminalObject X S)
      (smallTerminalObjectIsTerminal X S)
      (smallNestedInclusion_obj_smallTerminalObject S ι e)).app F')

/-- The restriction comparison is derived precomposition followed by the terminal global-sections
    comparison. -/
theorem smallNestedInclusion_cohomology_restrict_eq (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    (p : ℕ) (F' : Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})
    : smallNestedInclusion_cohomology_restrict S ι e p F' =
      (@RightDerived.precompObjIso _ _ _ _ _ _ _ _ _ (smallNestedInclusion_abelianRestriction.{u, v, w} S ι
          e) (Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w})
      (@Functor.sheafPushforwardContinuous_additive _ _ _ _ (smallNestedInclusion S ι e) (smallTopology X S)
          (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)) inferInstance
          (smallNestedInclusion_abelianRestriction_preservesInjectiveObjects S ι e)
      (inferInstance : (@siteAbelianInverseImageExact _ _ _ _ (smallTopology X S) (smallTopology Y (ι.obj
          S)) (smallNestedInclusion S ι e) (smallNestedInclusion_isContinuous S ι e)
          (smallNestedInclusion_isCocontinuous S ι e) inferInstance inferInstance).obj.PreservesHomology)
          inferInstance inferInstance p F').symm ≪≫
    ((@SiteAbelianSectionsDerived.derivedGlobalSectionsIso _ _ _ _ (smallTopology X S) (smallTopology Y
        (ι.obj S)) (smallNestedInclusion S ι e)
      (smallNestedInclusion_isContinuous S ι e) (smallNestedInclusion_isCocontinuous S ι e) inferInstance
          inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance p (smallTerminalObject X S)
      (smallTerminalObjectIsTerminal X S)
      (smallNestedInclusion_obj_smallTerminalObject S ι e)).app F') :=
  rfl

/-- The restriction of the right Kan extension recovers the original sheaf.
The counit is the presheaf right Kan extension counit, which is invertible
because the nested inclusion is fully faithful. -/
theorem smallNestedInclusion_sheafAdjunctionCocontinuous_counit_app_isIso
    (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    {A : Type w} [Category A]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ A,
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    (F : Sheaf (smallTopology X S) A) :
    IsIso ((@Functor.sheafAdjunctionCocontinuous _ _ _ _
      (smallNestedInclusion S ι e) A _
      (smallTopology X S) (smallTopology Y (ι.obj S))
      (smallNestedInclusion_isCocontinuous S ι e) inferInstance
      (smallNestedInclusion_isContinuous S ι e)).counit.app F) := by
  letI := smallNestedInclusion_full S ι e
  letI := smallNestedInclusion_faithful S ι e
  letI := smallNestedInclusion_isContinuous S ι e
  letI := smallNestedInclusion_isCocontinuous S ι e
  letI : ∀ P : (smallSite X S)ᵒᵖ ⥤ A,
      (smallNestedInclusion S ι e).op.HasRightKanExtension P := fun P ↦ inferInstance
  letI : IsIso ((sheafToPresheaf (smallTopology X S) A).map
      (((smallNestedInclusion S ι e).sheafAdjunctionCocontinuous
        A (smallTopology X S) (smallTopology Y (ι.obj S))).counit.app F)) := by
    change IsIso (((smallNestedInclusion S ι e).sheafAdjunctionCocontinuous
      A (smallTopology X S) (smallTopology Y (ι.obj S))).counit.app F).hom
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom,
      Functor.ranAdjunction_counit]
    exact Functor.instIsIsoAppRanCounit_1 (L := (smallNestedInclusion S ι e).op) (F := F.obj)
  exact isIso_of_reflects_iso _ (sheafToPresheaf (smallTopology X S) A)

/-- Derived global sections agree with those of the canonical pushforward of an abelian sheaf. -/
def smallNestedInclusion_cohomology_pushforward (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    (p : ℕ) (F : Sheaf (smallTopology X S) AddCommGrpCat.{w})
    : ((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).obj F ≅ ((Sheaf.Γ (smallTopology Y
        (ι.obj S)) AddCommGrpCat.{w}).rightDerived p).obj ((smallNestedInclusion_abelianPushforward.{u, v,
        w} S ι e).obj F) :=
  ((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).mapIso (@asIso _ _ _ _
      ((@Functor.sheafAdjunctionCocontinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
      (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isCocontinuous S ι e)
      inferInstance (smallNestedInclusion_isContinuous S ι e)).counit.app F)
        (smallNestedInclusion_sheafAdjunctionCocontinuous_counit_app_isIso S ι e F)).symm ≪≫
    smallNestedInclusion_cohomology_restrict S ι e p ((smallNestedInclusion_abelianPushforward.{u, v, w} S ι
        e).obj F)

/-- The forward cohomology pushforward map is induced by the adjunction counit and the restriction
    comparison. -/
theorem smallNestedInclusion_cohomology_pushforward_hom (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    (p : ℕ) (F : Sheaf (smallTopology X S) AddCommGrpCat.{w})
    : (smallNestedInclusion_cohomology_pushforward S ι e p F).hom =
      (((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).mapIso (@asIso _ _ _ _
          ((@Functor.sheafAdjunctionCocontinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
          (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isCocontinuous S ι e)
          inferInstance (smallNestedInclusion_isContinuous S ι e)).counit.app F)
        (smallNestedInclusion_sheafAdjunctionCocontinuous_counit_app_isIso S ι e F)).symm ≪≫
    smallNestedInclusion_cohomology_restrict S ι e p ((smallNestedInclusion_abelianPushforward.{u, v, w} S ι
        e).obj F)).hom :=
  rfl

/-- The continuous sheaf adjunction has invertible unit: in the adjoint
triple, this is equivalent to invertibility of the right Kan extension counit. -/
theorem smallNestedInclusion_sheafAdjunctionContinuous_unit_isIso
    (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    {A : Type w} [Category A]
    [HasWeakSheafify (smallTopology Y (ι.obj S)) A]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ A,
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ A,
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P] :
    IsIso ((@Functor.sheafAdjunctionContinuous _ _ _ _
      (smallNestedInclusion S ι e) A _
      (smallTopology X S) (smallTopology Y (ι.obj S))
      (smallNestedInclusion_isContinuous S ι e)
      (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallNestedInclusion S ι e) A _
        (smallTopology X S) (smallTopology Y (ι.obj S))
        (smallNestedInclusion_isContinuous S ι e) inferInstance inferInstance).isRightAdjoint).unit) := by
  letI := smallNestedInclusion_isContinuous S ι e
  letI := smallNestedInclusion_isCocontinuous S ι e
  let t : Adjunction.Triple _ _ _ :=
    ⟨(smallNestedInclusion S ι e).sheafAdjunctionContinuous A
        (smallTopology X S) (smallTopology Y (ι.obj S)),
      (smallNestedInclusion S ι e).sheafAdjunctionCocontinuous A
        (smallTopology X S) (smallTopology Y (ι.obj S))⟩
  letI : ∀ F : Sheaf (smallTopology X S) A, IsIso (t.adj₂.counit.app F) :=
    fun F ↦ smallNestedInclusion_sheafAdjunctionCocontinuous_counit_app_isIso S ι e F
  exact t.isIso_unit_iff_isIso_counit.mpr (NatIso.isIso_of_isIso_app _)

/-- Derived global sections agree with those of the canonical pullback of an abelian sheaf. -/
def smallNestedInclusion_cohomology_pullback (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    (p : ℕ) (F : Sheaf (smallTopology X S) AddCommGrpCat.{w})
    : ((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).obj F ≅ ((Sheaf.Γ (smallTopology Y
        (ι.obj S)) AddCommGrpCat.{w}).rightDerived p).obj ((smallNestedInclusion_abelianPullback.{u, v, w} S
        ι e).obj F) :=
  ((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).mapIso (@asIso _ _ _ _
      ((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
      (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
      (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e)
      AddCommGrpCat.{w} _ (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous
      S ι e) inferInstance inferInstance).isRightAdjoint).unit.app F)
        (by
          letI := smallNestedInclusion_sheafAdjunctionContinuous_unit_isIso S ι e
            (A := AddCommGrpCat.{w})
          exact NatIso.isIso_app_of_isIso _ F)) ≪≫
    smallNestedInclusion_cohomology_restrict S ι e p ((smallNestedInclusion_abelianPullback.{u, v, w} S ι
        e).obj F)

/-- The forward cohomology pullback map is induced by the adjunction unit and the restriction comparison. -/
theorem smallNestedInclusion_cohomology_pullback_hom (S : X.carrier) (ι : X.carrier ⥤ Y.carrier)
    (e : ι ⋙ Y.toScheme ≅ X.toScheme)
    [HasSheafify (smallTopology X S) AddCommGrpCat.{w}]
    [HasSheafify (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology X S) AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor (smallTopology Y (ι.obj S)) AddCommGrpCat.{w}]
    [IsGrothendieckAbelian (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [IsGrothendieckAbelian (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology X S) AddCommGrpCat.{w})]
    [HasInjectiveResolutions (Sheaf (smallTopology Y (ι.obj S)) AddCommGrpCat.{w})]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseLeftKanExtension P]
    [∀ P : (smallSite X S)ᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallNestedInclusion S ι e).op.HasPointwiseRightKanExtension P]
    (p : ℕ) (F : Sheaf (smallTopology X S) AddCommGrpCat.{w})
    : (smallNestedInclusion_cohomology_pullback S ι e p F).hom =
      (((Sheaf.Γ (smallTopology X S) AddCommGrpCat.{w}).rightDerived p).mapIso (@asIso _ _ _ _
          ((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e) AddCommGrpCat.{w} _
          (smallTopology X S) (smallTopology Y (ι.obj S)) (smallNestedInclusion_isContinuous S ι e)
          (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _ (smallNestedInclusion S ι e)
          AddCommGrpCat.{w} _ (smallTopology X S) (smallTopology Y (ι.obj S))
          (smallNestedInclusion_isContinuous S ι e) inferInstance inferInstance).isRightAdjoint).unit.app F)
        (by
          letI := smallNestedInclusion_sheafAdjunctionContinuous_unit_isIso S ι e
            (A := AddCommGrpCat.{w})
          exact NatIso.isIso_app_of_isIso _ F)) ≪≫
    smallNestedInclusion_cohomology_restrict S ι e p ((smallNestedInclusion_abelianPullback.{u, v, w} S ι
        e).obj F)).hom :=
  rfl

end AlgebraicGeometry.ChosenBigProetaleSite
