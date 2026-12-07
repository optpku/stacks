module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation

/-!
# Pro-étale sites in a chosen big-site presentation

This module defines the chosen-slice big pro-étale site of a scheme and the
small full subcategory on weakly étale structural morphisms, with coverings
inherited from the big slice.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty

universe u v w

namespace AlgebraicGeometry

/-- An explicit small presentation of a big pro-étale site. -/
abbrev ChosenBigProetaleSite : Type (max (u + 1) (v + 1)) :=
  ChosenBigSite.{u, v} Scheme.proetalePrecoverage

end AlgebraicGeometry

namespace AlgebraicGeometry.ChosenBigProetaleSite

/-- The carrier of the big pro-étale site over an object in a chosen
presentation is its slice category. -/
abbrev bigSite (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :=
  Over S

/-- The big pro-étale topology over an object in a chosen presentation is the
slice topology induced by the chosen big-site topology. -/
def bigTopology (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    GrothendieckTopology (bigSite X S) :=
  (X.toGrothendieck).over S

/-- The chosen big pro-étale topology is the slice topology of the
chosen big-site topology. -/
theorem bigTopology_def (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    bigTopology X S = (X.toGrothendieck).over S := rfl

/-- The source-scheme functor from a chosen big pro-étale slice. -/
def bigToScheme (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    bigSite X S ⥤ Scheme.{u} :=
  Over.forget S ⋙ X.toScheme

/-- The object property selecting represented weakly étale structural morphisms
in a chosen big pro-étale slice. -/
def smallObjects (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    ObjectProperty (bigSite X S) :=
  fun U ↦ WeaklyEtale (X.toScheme.map U.hom)

/-- The carrier of the small pro-étale site is the full subcategory of a chosen
big slice on represented weakly étale structural morphisms. -/
abbrev smallSite (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :=
  ObjectProperty.FullSubcategory (smallObjects X S)

/-- The inclusion of the chosen small pro-étale site into its big slice. -/
def smallInclusion (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    smallSite X S ⥤ bigSite X S :=
  ObjectProperty.ι (smallObjects X S)

/-- The source-scheme functor from the chosen small pro-étale site. -/
def smallToScheme (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    smallSite X S ⥤ Scheme.{u} :=
  smallInclusion X S ⋙ bigToScheme X S

/-- The represented structural morphism of every object of the chosen small
pro-étale site is weakly étale. -/
theorem smallSite_obj_isWeaklyEtale (X : ChosenBigProetaleSite.{u, v})
    (S : X.carrier) (U : smallSite X S) :
    WeaklyEtale (X.toScheme.map U.obj.hom) := U.property

/-- The object map of the realization in the canonical small pro-étale site. -/
def toProEtObj (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    (U : smallSite X S) : (X.toScheme.obj S).ProEt := by
  letI : WeaklyEtale (X.toScheme.map U.obj.hom) :=
    smallSite_obj_isWeaklyEtale X S U
  exact Scheme.ProEt.mk (X.toScheme.map U.obj.hom)

/-- The arrow map of the realization in the canonical small pro-étale site. -/
def toProEtMap (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    {U V : smallSite X S} (a : U ⟶ V) :
    toProEtObj X S U ⟶ toProEtObj X S V :=
  MorphismProperty.Over.homMk (P := @WeaklyEtale) (Q := ⊤)
    (X.toScheme.map a.hom.left) (by
      change X.toScheme.map a.hom.left ≫ X.toScheme.map V.obj.hom =
        X.toScheme.map U.obj.hom
      simpa only [Functor.map_comp] using congrArg X.toScheme.map (Over.w a.hom)) trivial

/-- The realized arrow map preserves identities. -/
theorem toProEtMap_id (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    (U : smallSite X S) :
    toProEtMap X S (𝟙 U) = 𝟙 (toProEtObj X S U) := by
  apply MorphismProperty.Over.Hom.ext
  exact X.toScheme.map_id U.obj.left

/-- The realized arrow map preserves composition. -/
theorem toProEtMap_comp (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    {U V W : smallSite X S} (f : U ⟶ V) (g : V ⟶ W) :
    toProEtMap X S (f ≫ g) = toProEtMap X S f ≫ toProEtMap X S g := by
  apply MorphismProperty.Over.Hom.ext
  exact X.toScheme.map_comp f.hom.left g.hom.left

/-- Realize the chosen small pro-étale site in Mathlib's canonical small
pro-étale site of the represented scheme. -/
def toProEt (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    smallSite X S ⥤ (X.toScheme.obj S).ProEt where
  obj := toProEtObj X S
  map := toProEtMap X S
  map_id U := toProEtMap_id X S U
  map_comp f g := toProEtMap_comp X S f g

@[simp]
theorem toProEt_obj_hom (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    (U : smallSite X S) :
    ((toProEt X S).obj U).hom = X.toScheme.map U.obj.hom := by
  change (toProEtObj X S U).hom = X.toScheme.map U.obj.hom
  rfl

@[simp]
theorem toProEt_map_left (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier)
    {U V : smallSite X S} (a : U ⟶ V) :
    ((toProEt X S).map a).left = X.toScheme.map a.hom.left := by
  change (toProEtMap X S a).left = X.toScheme.map a.hom.left
  rfl

/-- The precoverage on the chosen small pro-étale site obtained by restricting
selected covering families from the chosen big slice. -/
def smallPrecoverage (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    Precoverage (smallSite X S) where
  coverings := fun U ↦ { R |
    Presieve.overEquiv U.obj (R.map (smallInclusion X S)) ∈ X.pretopology U.obj.left }

/-- A family covers in the chosen small-site precoverage exactly when its
image is a selected covering family in the chosen big slice. -/
theorem mem_smallPrecoverage_iff (X : ChosenBigProetaleSite.{u, v})
    (S : X.carrier) {U : smallSite X S} {R : Presieve U} :
    R ∈ smallPrecoverage X S U ↔
      Presieve.overEquiv U.obj (R.map (smallInclusion X S)) ∈
        X.pretopology U.obj.left := Iff.rfl

/-- The Grothendieck topology on the chosen small pro-étale carrier generated by
its inherited precoverage. -/
def smallTopology (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    GrothendieckTopology (smallSite X S) :=
  (smallPrecoverage X S).toGrothendieck

/-- The chosen small pro-étale topology is generated by its inherited
precoverage. -/
theorem smallTopology_def (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    smallTopology X S = (smallPrecoverage X S).toGrothendieck := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The realization preserves the inherited covering families and their
pullbacks, hence restricts canonical sheaves to chosen sheaves. -/
instance toProEt_isContinuous (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    (toProEt X S).IsContinuous (smallTopology X S)
      (Scheme.ProEt.topology (X.toScheme.obj S)) := by
  letI : ObjectProperty.IsClosedUnderLimitsOfShape
      (smallObjects X S) WalkingCospan := by
    letI := X.hasPullbacks
    letI := X.spec.toScheme_preservesPullbacks
    letI : PreservesLimitsOfShape WalkingCospan (bigToScheme X S) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget S ⋙ X.toScheme))
    refine ⟨?_⟩
    rintro U ⟨pres, hpres⟩
    have h : IsPullback
        (X.toScheme.map (pres.π.app .left).left)
        (X.toScheme.map (pres.π.app .right).left)
        (X.toScheme.map (pres.diag.map WalkingCospan.Hom.inl).left)
        (X.toScheme.map (pres.diag.map WalkingCospan.Hom.inr).left) :=
      IsPullback.of_isLimit_cone <| isLimitOfPreserves (bigToScheme X S) pres.isLimit
    change WeaklyEtale (X.toScheme.map U.hom)
    rw [show X.toScheme.map U.hom =
      X.toScheme.map (pres.π.app .left).left ≫
        X.toScheme.map (pres.diag.obj .left).hom by
          calc
            X.toScheme.map U.hom = X.toScheme.map
                ((pres.π.app .left).left ≫ (pres.diag.obj .left).hom) :=
              congrArg X.toScheme.map (Over.w (pres.π.app WalkingCospan.left)).symm
            _ = _ := X.toScheme.map_comp _ _]
    apply MorphismProperty.comp_mem (@WeaklyEtale) _ _
      (MorphismProperty.of_isPullback (P := @WeaklyEtale) h.flip ?_) (hpres .left)
    apply MorphismProperty.of_postcomp (@WeaklyEtale) _
      (X.toScheme.map (pres.diag.obj WalkingCospan.one).hom) (hpres .one)
    simpa only [← Functor.map_comp, Over.w, smallObjects] using hpres .right
  letI := X.hasPullbacks
  letI := X.spec.toScheme_preservesPullbacks
  letI : HasPullbacks (smallSite X S) := inferInstance
  let F := toProEt X S
  let a : F ⋙ (Scheme.ProEt.forget _ ⋙ Over.forget _) ≅ smallToScheme X S :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : PreservesLimitsOfShape WalkingCospan
      (smallToScheme X S) := inferInstanceAs
        (PreservesLimitsOfShape WalkingCospan
          ((smallObjects X S).ι ⋙ Over.forget S ⋙ X.toScheme))
  letI : PreservesLimitsOfShape WalkingCospan
      (F ⋙ (Scheme.ProEt.forget _ ⋙ Over.forget _)) :=
    preservesLimitsOfShape_of_natIso a.symm
  letI : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitsOfShape_of_reflects_of_preserves
      F (Scheme.ProEt.forget _ ⋙ Over.forget _)
  have hmap {U : smallSite X S} (R : Presieve U)
      (hR : R ∈ smallPrecoverage X S U) :
      Sieve.generate (R.map F) ∈ Scheme.ProEt.topology (X.toScheme.obj S) (F.obj U) := by
    apply Precoverage.generate_mem_toGrothendieck
    change (R.map F).map (Scheme.ProEt.forget _ ⋙ Over.forget _) ∈
      Scheme.proetalePrecoverage _
    obtain ⟨I, V, g, rfl⟩ := R.exists_eq_ofArrows
    rw [Presieve.map_ofArrows, Presieve.map_ofArrows]
    change Presieve.ofArrows (fun i ↦ X.toScheme.obj (V i).obj.left)
      (fun i ↦ X.toScheme.map (g i).hom.left) ∈ Scheme.proetalePrecoverage _
    obtain ⟨𝒰, h𝒰⟩ := X.spec.covering_exists_cover hR
    simp only [Presieve.overEquiv_apply, Presieve.map_ofArrows,
      smallInclusion, ObjectProperty.ι_obj, ObjectProperty.ι_map,
      Over.forget_obj, Over.forget_map] at h𝒰
    rw [h𝒰]
    exact 𝒰.mem₀
  constructor
  intro H
  have hH := (isSheaf_iff_isSheaf_of_type _ _).mp H.property
  change Presieve.IsSheaf (smallPrecoverage X S).toGrothendieck (F.op ⋙ H.obj)
  rw [Precoverage.isSheaf_toGrothendieck_iff]
  intro U V b R hR
  rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate,
    Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks]
  apply hH.isSheafFor
  obtain ⟨I, W, g, rfl⟩ := R.exists_eq_ofArrows
  rw [← Presieve.ofArrows_pullback, Presieve.map_ofArrows]
  exact Precoverage.mem_coverings_of_isPullback
    (J := (Scheme.ProEt.topology (X.toScheme.obj S)).toPrecoverage)
    (fun i ↦ F.map (g i)) (by
      rw [GrothendieckTopology.mem_toPrecoverage_iff]
      simpa only [Presieve.map_ofArrows] using hmap (Presieve.ofArrows W g) hR)
    (F.map b) (fun i ↦ F.map (pullback.snd (g i) b))
    (fun i ↦ F.map (pullback.fst (g i) b))
    (fun i ↦ (CategoryTheory.IsPullback.of_hasPullback (g i) b).flip.map F)

set_option backward.isDefEq.respectTransparency false in
/-- A big-slice cover of a weakly étale object already has weakly étale sources. -/
theorem smallInclusion_isCocontinuous (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    (smallInclusion X S).IsCocontinuous (smallTopology X S) (bigTopology X S) := by
  letI := X.hasPullbacks
  constructor
  intro U R hR
  change Sieve.overEquiv U.obj R ∈ X.pretopology.toGrothendieck U.obj.left at hR
  obtain ⟨Q, hQ, hQR⟩ := hR
  obtain ⟨ι, V, f, rfl⟩ := Q.exists_eq_ofArrows
  obtain ⟨𝒰, h𝒰⟩ := X.spec.covering_exists_cover hQ
  have hcover : (Presieve.ofArrows V f).map X.toScheme ∈
      Scheme.proetalePrecoverage (X.toScheme.obj U.obj.left) := by
    rw [h𝒰]
    exact 𝒰.mem₀
  have hweak (i : ι) : WeaklyEtale (X.toScheme.map (f i)) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ hcover
      (Presieve.map_map (Presieve.ofArrows.mk i))
  let W (i : ι) : smallSite X S :=
    ⟨Over.mk (f i ≫ U.obj.hom), by
      change WeaklyEtale (X.toScheme.map (f i ≫ U.obj.hom))
      rw [X.toScheme.map_comp]
      exact MorphismProperty.comp_mem (@WeaklyEtale) _ _ (hweak i) U.property⟩
  let g (i : ι) : W i ⟶ U := ObjectProperty.homMk (Over.homMk (f i) rfl)
  have hg : Presieve.ofArrows W g ∈ smallPrecoverage X S U := by
    change ((Presieve.ofArrows W g).map (smallInclusion X S)).map
      (Over.forget S) ∈ X.pretopology U.obj.left
    simpa [Presieve.map_ofArrows, smallInclusion, W, g, Over.mk] using hQ
  apply (smallTopology X S).superset_covering _
    (Precoverage.generate_mem_toGrothendieck hg)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact (Sieve.overEquiv_iff R (f i)).mp (hQR _ _ (Presieve.ofArrows.mk i))

set_option backward.isDefEq.respectTransparency false in
/-- Every canonical pro-étale covering admits a covering refinement in the
chosen presentation; hence the realization is cocontinuous. -/
instance toProEt_isCocontinuous (X : ChosenBigProetaleSite.{u, v}) (S : X.carrier) :
    (toProEt X S).IsCocontinuous (smallTopology X S)
      (Scheme.ProEt.topology (X.toScheme.obj S)) := by
  constructor
  intro U R hR
  change R ∈ (Scheme.proetalePrecoverage.comap
    (Scheme.ProEt.forget (X.toScheme.obj S) ⋙ Over.forget (X.toScheme.obj S))).toGrothendieck _ at hR
  obtain ⟨Q, hQ, hQR⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hR
  obtain ⟨ι, V, f, rfl⟩ := Q.exists_eq_ofArrows
  let E : Precoverage.ZeroHypercover
      (Scheme.proetalePrecoverage.comap
        (Scheme.ProEt.forget (X.toScheme.obj S) ⋙ Over.forget (X.toScheme.obj S)))
      ((toProEt X S).obj U) := ⟨⟨ι, V, f⟩, hQ⟩
  letI : Precoverage.Small.{u} Scheme.proetalePrecoverage :=
    inferInstanceAs (Precoverage.Small.{u} (Scheme.propQCPrecoverage (@WeaklyEtale)))
  obtain ⟨ι', r, hr⟩ := (show ∃ (ι' : Type u) (r : ι' → E.I₀),
      (E.restrictIndex r).presieve₀ ∈
        (Scheme.proetalePrecoverage.comap
          (Scheme.ProEt.forget (X.toScheme.obj S) ⋙ Over.forget (X.toScheme.obj S))) _ from
    Precoverage.ZeroHypercover.Small.exists_restrictIndex_mem E)
  let 𝒰 : Scheme.Cover.{u} Scheme.proetalePrecoverage (X.toScheme.obj U.obj.left) :=
    { I₀ := ι'
      X := fun i ↦ (V (r i)).left
      f := fun i ↦ (f (r i)).left
      mem₀ := by
        change (Presieve.ofArrows (fun i ↦ (V (r i)).left)
          (fun i ↦ (f (r i)).left)) ∈ Scheme.proetalePrecoverage _
        change (Presieve.ofArrows (fun i ↦ V (r i)) (fun i ↦ f (r i))).map
          (Scheme.ProEt.forget (X.toScheme.obj S) ⋙ Over.forget (X.toScheme.obj S)) ∈
            Scheme.proetalePrecoverage _ at hr
        rw [Presieve.map_ofArrows] at hr
        change Presieve.ofArrows (fun i ↦ (V (r i)).left)
          (fun i ↦ (f (r i)).left) ∈ Scheme.proetalePrecoverage _ at hr
        exact hr }
  obtain ⟨𝒱, h𝒱, ⟨φ⟩⟩ := X.spec.covering_exists_refinement 𝒰
  obtain ⟨𝒲, h𝒲⟩ := X.spec.covering_exists_cover h𝒱
  have hcover : 𝒱.toPresieve.map X.toScheme ∈
      Scheme.proetalePrecoverage (X.toScheme.obj U.obj.left) := by
    rw [h𝒲]
    exact 𝒲.mem₀
  have hweak (i : 𝒱.I) : WeaklyEtale (X.toScheme.map (𝒱.obj i).hom) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ hcover
      (Presieve.map_map (Presieve.ofArrows.mk i))
  let W (i : 𝒱.I) : smallSite X S :=
    ⟨Over.mk ((𝒱.obj i).hom ≫ U.obj.hom), by
      change WeaklyEtale (X.toScheme.map ((𝒱.obj i).hom ≫ U.obj.hom))
      rw [X.toScheme.map_comp]
      exact MorphismProperty.comp_mem (@WeaklyEtale) _ _ (hweak i) U.property⟩
  let g (i : 𝒱.I) : W i ⟶ U := ObjectProperty.homMk (Over.homMk (𝒱.obj i).hom rfl)
  have hg : Presieve.ofArrows W g ∈ smallPrecoverage X S U := by
    change ((Presieve.ofArrows W g).map (smallInclusion X S)).map
      (Over.forget S) ∈ X.pretopology U.obj.left
    simpa [Presieve.map_ofArrows, smallInclusion, W, g, Over.mk, Limits.FormalCoproduct.toPresieve] using h𝒱
  apply (smallTopology X S).superset_covering _
    (Precoverage.generate_mem_toGrothendieck hg)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  have hi : R (f (r (φ.f i))) := hQR _ _ (Presieve.ofArrows.mk (r (φ.f i)))
  let a : (toProEt X S).obj (W i) ⟶ V (r (φ.f i)) :=
    MorphismProperty.Over.homMk (P := @WeaklyEtale) (Q := ⊤)
      (φ.φ i).left (by
        have hw := Over.w (φ.φ i)
        change (φ.φ i).left ≫ (f (r (φ.f i))).left =
          X.toScheme.map (𝒱.obj i).hom at hw
        change (φ.φ i).left ≫ (V (r (φ.f i))).hom =
          X.toScheme.map ((𝒱.obj i).hom ≫ U.obj.hom)
        rw [X.toScheme.map_comp, ← hw, Category.assoc]
        have hf := (f (r (φ.f i))).w
        change (f (r (φ.f i))).left ≫ X.toScheme.map U.obj.hom =
          (V (r (φ.f i))).hom at hf
        rw [hf]) trivial
  have ha : a ≫ f (r (φ.f i)) = (toProEt X S).map (g i) := by
    apply MorphismProperty.Over.Hom.ext
    exact Over.w (φ.φ i)
  change R ((toProEt X S).map (g i))
  rw [← ha]
  exact R.downward_closed hi a

set_option backward.isDefEq.respectTransparency false in
/-- The chosen topology is exactly the topology induced from the canonical
small pro-étale topology along `toProEt`. -/
theorem smallTopology_eq_inducedTopology (X : ChosenBigProetaleSite.{u, v})
    (S : X.carrier) :
    smallTopology X S =
      (toProEt X S).inducedTopology (Scheme.ProEt.topology (X.toScheme.obj S)) := by
  let F := toProEt X S
  letI := X.fullyFaithful.full
  letI := X.fullyFaithful.faithful
  letI : (smallInclusion X S).Full := (smallObjects X S).fullyFaithfulι.full
  letI : (smallInclusion X S).Faithful := (smallObjects X S).fullyFaithfulι.faithful
  let a : F ⋙ Scheme.ProEt.forget (X.toScheme.obj S) ≅
      smallInclusion X S ⋙ Over.post X.toScheme :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : F.Full := Functor.Full.of_comp_faithful_iso a
  letI : F.Faithful := Functor.Faithful.of_comp_iso a
  apply le_antisymm
  · exact Functor.le_inducedTopology_iff.mpr inferInstance
  · apply le_trans Functor.inducedTopology_le_restrictedTopology
    change (Precoverage.comap F (Scheme.ProEt.topology _).toPrecoverage).toGrothendieck ≤ _
    rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro U R hR
    rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
      Sieve.generate_map_eq_functorPushforward] at hR
    have h := F.cover_lift (smallTopology X S) (Scheme.ProEt.topology _) hR
    rw [Sieve.functorPullback_functorPushforward_eq F] at h
    exact h

/-- The continuous sheaf pushforward induced by the canonical realization.
This is the restriction functor from sheaves on `Scheme.ProEt` to sheaves on
the chosen small site; it is the topos-level part of the bridge. -/
noncomputable def toProEt_sheafPushforward (X : ChosenBigProetaleSite.{u, v})
    (S : X.carrier) (A : Type w) [Category A]
    (h : (toProEt X S).IsContinuous (smallTopology X S)
      (Scheme.ProEt.topology (X.toScheme.obj S))) :
    Sheaf (Scheme.ProEt.topology (X.toScheme.obj S)) A ⥤
      Sheaf (smallTopology X S) A :=
  letI := h
  (toProEt X S).sheafPushforwardContinuous A (smallTopology X S)
    (Scheme.ProEt.topology (X.toScheme.obj S))

end AlgebraicGeometry.ChosenBigProetaleSite
