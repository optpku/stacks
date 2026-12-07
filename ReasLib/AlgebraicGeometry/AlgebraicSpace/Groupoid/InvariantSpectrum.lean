module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Basic
public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.Quotient
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OfScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Invariant spectra and quotient stacks

The atlas of a groupoid descends along an affine finite locally free equivalence-relation
quotient to a morphism from the invariant spectrum to the quotient stack.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.Functor.StackificationConstruction
open AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} (P G : GroupoidScheme S)
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (tSharp : A →+* B)
variable (eU : Spec (CommRingCat.of A) ≅ P.U.left)
variable (eR : Spec (CommRingCat.of B) ≅ P.R.left)
variable
  (h_source : eR.hom ≫ P.s.left =
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ eU.hom)
variable
  (h_target : eR.hom ≫ P.t.left =
    Spec.map (CommRingCat.ofHom tSharp) ≫ eU.hom)
variable [IsFiniteLocallyFree P.s.left] [IsFiniteLocallyFree P.t.left]
variable [IsEquivalenceRelation P.t P.s]
variable (hU : P.U = G.U)

/-- The invariant spectrum of an affine finite locally free equivalence relation, as a
scheme over `S`. -/
abbrev invariantSpectrum : Over S :=
  GroupoidScheme.invariantSpectrumOver P tSharp eU
    (GroupoidScheme.invariantSpectrumMap_effectiveEpi P tSharp eU eR h_source h_target)
    (GroupoidScheme.invariantSpectrumMap_respectsBase P tSharp eU eR h_source h_target)

/-- The atlas of `[U/R]`, pulled back along the slice comparison of the object
scheme of `G`. -/
def atlasFromSlice : GroupoidsOver.slice G.U ⟶ (SmallQuotient.quotientStack (ofScheme G)) :=
  (ofOverSliceEquiv G.U).inv ≫ (SmallQuotient.atlas (ofScheme G))

/-- The atlas of `[U/R]` transported along an identification of object schemes. -/
def atlasFromSlice_eqToHom :
    GroupoidsOver.slice P.U ⟶ (SmallQuotient.quotientStack (ofScheme G)) :=
  eqToHom (congrArg (fun W ↦ GroupoidsOver.slice W) hU) ≫ atlasFromSlice G

/-- The cleavage of `[U/R]` selected from its fibreing. -/
private def quotientCleavage : (SmallQuotient.quotientStack (ofScheme G)).p.Cleavage :=
  Functor.Cleavage.ofIsFibered (SmallQuotient.quotientStack (ofScheme G)).p

/-- The kernel-pair comparison of `U ⟶ Ū` is an isomorphism, so a pair of maps to `U`
over `Ū` determines an arrow of `P`. -/
private def relationLift (ι : GroupoidScheme.Hom P G) {Y : Over S} (f₁ f₂ : Y ⟶ P.U)
    (hf : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target =
      f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) :
    Y ⟶ G.R :=
  pullback.lift f₂ f₁ hf.symm ≫
    (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).inv ≫
    ι.arrow

/-- The original functor-of-points groupoids, before stackification. -/
private abbrev atlasSource :=
  ((ofScheme G).groupoidPresheaf ⋙ Grpd.forgetToCat).toPseudofunctor'

/-- The kernel-pair lift has the first point as its source after identifying object schemes. -/
private theorem atlasDescentHom_source (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y : Over S} (f₁ f₂ : Y ⟶ P.U)
    (hf : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target =
      f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) :
    relationLift P G tSharp eU eR h_source h_target ι f₁ f₂ hf ≫ G.s =
      f₁ ≫ eqToHom hU := by
  dsimp only [relationLift]
  simp only [Category.assoc]
  rw [← ι.map_s, ← Category.assoc _ P.s ι.obj,
    GroupoidScheme.invariantKernelPairIso_inv_s, ← Category.assoc, pullback.lift_snd]
  exact congrArg (fun f ↦ f₁ ≫ f) hι

/-- The kernel-pair lift has the second point as its target after identifying object schemes. -/
private theorem atlasDescentHom_target (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y : Over S} (f₁ f₂ : Y ⟶ P.U)
    (hf : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target =
      f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) :
    relationLift P G tSharp eU eR h_source h_target ι f₁ f₂ hf ≫ G.t =
      f₂ ≫ eqToHom hU := by
  dsimp only [relationLift]
  simp only [Category.assoc]
  rw [← ι.map_t, ← Category.assoc _ P.t ι.obj,
    GroupoidScheme.invariantKernelPairIso_inv_t, ← Category.assoc, pullback.lift_fst]
  exact congrArg (fun f ↦ f₂ ≫ f) hι

/-- The actual functor-of-points arrow between two restrictions of the atlas.
It is retained as an arrow before passing to the local-arrow completion. -/
private def atlasDescentTransition (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y : Over S} (f₁ f₂ : Y ⟶ P.U)
    (hf : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target =
      f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) :
    ((atlasSource G).map f₁.op.toLoc).toFunctor.obj (eqToHom hU) ⟶
      ((atlasSource G).map f₂.op.toLoc).toFunctor.obj (eqToHom hU) :=
  FunctorPointHom.ofArrow
    (relationLift P G tSharp eU eR h_source h_target ι f₁ f₂ hf)
    (by
      change relationLift P G tSharp eU eR h_source h_target ι f₁ f₂ hf ≫ G.s = _
      exact atlasDescentHom_source P G tSharp eU eR h_source h_target hU ι hι f₁ f₂ hf)
    (by
      change relationLift P G tSharp eU eR h_source h_target ι f₁ f₂ hf ≫ G.t = _
      exact atlasDescentHom_target P G tSharp eU eR h_source h_target hU ι hι f₁ f₂ hf)

set_option backward.isDefEq.respectTransparency false in
/-- Atlas transitions commute with pullback along a morphism of test schemes. -/
private theorem atlasDescentTransition_pullHom (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y' Y : Over S} (g : Y' ⟶ Y)
    (q : Y ⟶ invariantSpectrum P tSharp eU eR h_source h_target)
    (q' : Y' ⟶ invariantSpectrum P tSharp eU eR h_source h_target) (hq : g ≫ q = q')
    (f₁ f₂ : Y ⟶ P.U)
    (hf₁ : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q)
    (hf₂ : f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q)
    (gf₁ gf₂ : Y' ⟶ P.U) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    let π := GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₁ f₂
          (hf₁.trans hf₂.symm)) g gf₁ gf₂ hgf₁ hgf₂ =
      atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι gf₁ gf₂
        ((congrArg (fun f ↦ f ≫ π) hgf₁).symm.trans
          ((Category.assoc g f₁ π).trans
            ((congrArg (fun f ↦ g ≫ f) (hf₁.trans hf₂.symm)).trans
              ((Category.assoc g f₂ π).symm.trans (congrArg (fun f ↦ f ≫ π) hgf₂))))) := by
  subst gf₁ gf₂
  have transport {x x' y y' : (ofScheme G).functorPoints Y'}
      (hx : x = x') (hy : y = y') (φ : x' ⟶ y) :
      (eqToHom hx ≫ φ ≫ eqToHom hy).arrow = φ.arrow := by
    subst x' y'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  dsimp only
  apply FunctorPointHom.ext
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, atlasSource,
    Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
    Functor.toPseudofunctor'_mapComp, Iso.trans_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, Cat.eqToHom_app, eqToHom_trans]
  simp only [transport]
  change g ≫ (pullback.lift f₂ f₁ _ ≫
      (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).inv ≫
      ι.arrow) = pullback.lift (g ≫ f₂) (g ≫ f₁) _ ≫
      (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).inv ≫ ι.arrow
  simp only [← Category.assoc]
  congr 2
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
    pullback.lift_snd]

/-- The atlas transition from a restriction to itself is its identity. -/
private theorem atlasDescentTransition_self (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y : Over S}
    (q : Y ⟶ invariantSpectrum P tSharp eU eR h_source h_target) (f : Y ⟶ P.U)
    (hf : f ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q) :
    atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f f
      (hf.trans hf.symm) = 𝟙 _ := by
  apply FunctorPointHom.ext
  change (pullback.lift f f _ ≫
      (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).inv) ≫
      ι.arrow = (f ≫ eqToHom hU) ≫ G.e
  have hlift : pullback.lift f f (hf.trans hf.symm).symm ≫
      (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).inv =
      f ≫ P.e := by
    apply (cancel_mono
      (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have ht : (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).hom ≫
        pullback.fst _ _ = P.t := by
      rw [GroupoidScheme.invariantKernelPairIso_hom]
      exact (Scheme.PreRelation.kernelPairLift_fst _ _ _).trans P.toPreRelation_t
    have hs : (GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target).hom ≫
        pullback.snd _ _ = P.s := by
      rw [GroupoidScheme.invariantKernelPairIso_hom]
      exact (Scheme.PreRelation.kernelPairLift_snd _ _ _).trans P.toPreRelation_s
    apply pullback.hom_ext
    · simp only [Category.assoc, ht, P.identity_target, Category.comp_id, pullback.lift_fst]
    · simp only [Category.assoc, hs, P.identity_source, Category.comp_id, pullback.lift_snd]
  rw [hlift, Category.assoc, ι.map_e, ← Category.assoc]
  exact congrArg (fun a ↦ (f ≫ a) ≫ G.e) hι

set_option backward.isDefEq.respectTransparency false in
/-- Composition of represented functor-of-points arrows is the represented scheme
composition, with the later arrow in the first pullback coordinate. -/
private theorem atlasDescent_represented_comp_arrow {S : Scheme.{u}} (G : GroupoidScheme S) {Y : Over S}
    {x y z : (ofScheme G).U.left.functorOfPoints.obj (Opposite.op Y)}
    (f : (ofScheme G).FunctorPointHom x y) (g : (ofScheme G).FunctorPointHom y z)
    (h : g.arrow ≫ G.s = f.arrow ≫ G.t) :
    (FunctorPointHom.comp f g).arrow = G.compose g.arrow f.arrow h := by
  let later : Over.mk (f.toHom ≫ (ofScheme G).R.hom) ⟶ (ofScheme G).R :=
    Over.homMk g.toHom
      (SpacePointHom.compArrow_over f.toSpacePointHom g.toSpacePointHom)
  let earlier : Over.mk (f.toHom ≫ (ofScheme G).R.hom) ⟶ (ofScheme G).R :=
    Over.homMk f.toHom rfl
  have hc : later ≫ (ofScheme G).s = earlier ≫ (ofScheme G).t := by
    apply Over.OverMorphism.ext
    exact g.toSpacePointHom.source.trans f.toSpacePointHom.target.symm
  let p := pullback.lift later earlier hc
  change yonedaEquiv (p.left ≫ kernelPairToOfOver G ≫ yoneda.map G.c) = _
  have hlift : p.left ≫ kernelPairToOfOver G =
      yoneda.map (pullback.lift g.arrow f.arrow h) := by
    apply (cancel_mono (PreservesPullback.iso yoneda G.s G.t).hom).1
    dsimp only [kernelPairToOfOver]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst,
        PreservesPullback.iso_hom_fst, ← yoneda.map_comp, pullback.lift_fst]
      change p.left ≫ (pullback.fst (sourceOver G) (targetOver G)).left = _
      rw [← Over.comp_left, pullback.lift_fst]
      change yonedaEquiv.symm g.arrow = yoneda.map g.arrow
      ext T a
      rfl
    · simp only [Category.assoc, pullback.lift_snd,
        PreservesPullback.iso_hom_snd, ← yoneda.map_comp, pullback.lift_snd]
      change p.left ≫ (pullback.snd (sourceOver G) (targetOver G)).left = _
      rw [← Over.comp_left, pullback.lift_snd]
      change yonedaEquiv.symm f.arrow = yoneda.map f.arrow
      ext T a
      rfl
  rw [← Category.assoc]
  erw [hlift]
  rw [← yoneda.map_comp]
  change 𝟙 Y ≫ _ = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- Atlas transitions satisfy the cocycle identity on three restrictions. -/
private theorem atlasDescentTransition_comp (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) {Y : Over S}
    (q : Y ⟶ invariantSpectrum P tSharp eU eR h_source h_target) (f₁ f₂ f₃ : Y ⟶ P.U)
    (hf₁ : f₁ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q)
    (hf₂ : f₂ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q)
    (hf₃ : f₃ ≫ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target = q) :
    atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₁ f₂
        (hf₁.trans hf₂.symm) ≫
      atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₂ f₃
        (hf₂.trans hf₃.symm) =
      atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₁ f₃
        (hf₁.trans hf₃.symm) := by
  let π := GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target
  let e := GroupoidScheme.invariantKernelPairIso P tSharp eU eR h_source h_target
  have source (a b : Y ⟶ P.U) (h : a ≫ π = b ≫ π) :
      (pullback.lift a b h ≫ e.inv) ≫ P.s = b := by
    rw [Category.assoc, GroupoidScheme.invariantKernelPairIso_inv_s, pullback.lift_snd]
  have target (a b : Y ⟶ P.U) (h : a ≫ π = b ≫ π) :
      (pullback.lift a b h ≫ e.inv) ≫ P.t = a := by
    rw [Category.assoc, GroupoidScheme.invariantKernelPairIso_inv_t, pullback.lift_fst]
  let r₁₂ := pullback.lift f₂ f₁ (hf₁.trans hf₂.symm).symm ≫ e.inv
  let r₂₃ := pullback.lift f₃ f₂ (hf₂.trans hf₃.symm).symm ≫ e.inv
  let r₁₃ := pullback.lift f₃ f₁ (hf₁.trans hf₃.symm).symm ≫ e.inv
  have hc : r₂₃ ≫ P.s = r₁₂ ≫ P.t := by
    dsimp only [r₂₃, r₁₂]
    rw [source, target]
  have hcomp : P.compose r₂₃ r₁₂ hc = r₁₃ := by
    obtain ⟨H⟩ := IsEquivalenceRelation.nonempty_equivalenceRelation
      (p₁ := P.t) (p₂ := P.s)
    apply H.right_cancellation
    · rw [P.compose_target]
      dsimp only [r₂₃, r₁₃]
      rw [target, target]
    · rw [P.compose_source]
      dsimp only [r₁₂, r₁₃]
      rw [source, source]
  let a := atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₁ f₂
    (hf₁.trans hf₂.symm)
  let b := atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₂ f₃
    (hf₂.trans hf₃.symm)
  have hab : b.arrow ≫ G.s = a.arrow ≫ G.t := b.source.trans a.target.symm
  apply FunctorPointHom.ext
  change (FunctorPointHom.comp a b).arrow = _
  rw [atlasDescent_represented_comp_arrow G a b hab]
  change G.compose (r₂₃ ≫ ι.arrow) (r₁₂ ≫ ι.arrow) _ = r₁₃ ≫ ι.arrow
  rw [← ι.map_compose_arrow r₂₃ r₁₂ hc hab, hcomp]

/-- Descent data for the atlas of `[U/R]` along the fppf cover `U ⟶ Ū`, using that
`P` is identity-on-objects in `G`. -/
private def atlasDescentData (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    (atlasSource G).DescentData
      (fun _ : Unit ↦ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) where
  obj _ := eqToHom hU
  hom _ _ _ _ f₁ f₂ hf₁ hf₂ :=
    atlasDescentTransition P G tSharp eU eR h_source h_target hU ι hι f₁ f₂
      (hf₁.trans hf₂.symm)
  pullHom_hom _ _ g q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    atlasDescentTransition_pullHom P G tSharp eU eR h_source h_target hU ι hι
      g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
  hom_self _ q _ f hf :=
    atlasDescentTransition_self P G tSharp eU eR h_source h_target hU ι hι q f hf
  hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
    atlasDescentTransition_comp P G tSharp eU eR h_source h_target hU ι hι
      q f₁ f₂ f₃ hf₁ hf₂ hf₃

/-- The single arrow `U ⟶ Ū` generates an fppf covering sieve. -/
private theorem invariantSpectrumQuotient_covers :
    Sieve.ofArrows (fun _ : Unit ↦ P.U)
        (fun _ ↦ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) ∈
      Scheme.fppfTopology.over S
        (invariantSpectrum P tSharp eU eR h_source h_target) := by
  simpa only [Sieve.ofArrows, Presieve.ofArrows_of_unique] using
    GroupoidScheme.invariantSpectrumQuotient_generate_mem_fppf
      P tSharp eU eR h_source h_target

/-- Send the original points and arrows to the local-arrow fibres. Both
indexed functors act by their specified forward maps. -/
private def atlasLocalFibersIndexed :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 (Over S)) (atlasSource G)
      (localFibers (Scheme.fppfTopology.over S) (SmallQuotient.preQuotient (ofScheme G)).p
        (Functor.Cleavage.ofIsFibered (SmallQuotient.preQuotient (ofScheme G)).p)) :=
  let p := (SmallQuotient.preQuotient (ofScheme G)).p
  let χ := Functor.Cleavage.ofIsFibered p
  (Pseudofunctor.CoGrothendieck.standardFibersIndexed (atlasSource G)).comp
    (CartesianBasedFunctor.Indexed.explicit.functor
      (Localized.comparison (Scheme.fppfTopology.over S) p χ) χ
      (localCleavage (Scheme.fppfTopology.over S) p χ))

/-- The actual completion object stores the quotient cover, its atlas points,
and the represented relation arrows on that cover. -/
private def atlasNativeDescentObject (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    DescentCompletion.Object (Scheme.fppfTopology.over S)
      (localFibers (Scheme.fppfTopology.over S) (SmallQuotient.preQuotient (ofScheme G)).p
        (Functor.Cleavage.ofIsFibered (SmallQuotient.preQuotient (ofScheme G)).p))
      (invariantSpectrum P tSharp eU eR h_source h_target) :=
  DescentCompletion.ofCoveringFamily (Scheme.fppfTopology.over S) _
    (fun _ : Unit ↦ GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target)
    (invariantSpectrumQuotient_covers P tSharp eU eR h_source h_target)
    (((atlasLocalFibersIndexed G).mapDescentData _).obj
      (atlasDescentData P G tSharp eU eR h_source h_target hU ι hι))

/-- Realize the stored atlas datum over its actual base, then encode its Hom
universe. Neither step selects a preimage object from an equivalence theorem. -/
private def atlasDescentObject (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    (SmallQuotient.quotientStack (ofScheme G)).p.Fiber
      (invariantSpectrum P tSharp eU eR h_source h_target) :=
  let p := (SmallQuotient.preQuotient (ofScheme G)).p
  let χ := Functor.Cleavage.ofIsFibered p
  let a : GroupoidsOver.Stackification.largeTotal p χ :=
    { base := invariantSpectrum P tSharp eU eR h_source h_target
      fiber := atlasNativeDescentObject P G tSharp eU eR h_source h_target hU ι hι }
  ⟨(ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal p χ)).functor.obj a, rfl⟩

/-- A morphism of represented invariant-spectrum points commutes with their structure maps. -/
private theorem invariantSpectrumToOverQuotientMap_over
    {x y : (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.total}
    (f : x ⟶ y) :
    f.unop.val.unop ≫ y.unop.snd = x.unop.snd := by
  exact f.unop.property

/-- The map between cartesian restrictions of the descended atlas induced by a point morphism. -/
private def invariantSpectrumToOverQuotientMap (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU)
    {x y : (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.total}
    (f : x ⟶ y) :
    ((quotientCleavage G).reindexObj x.unop.snd
        (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).1 ⟶
      ((quotientCleavage G).reindexObj y.unop.snd
        (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).1 :=
  Functor.Cleavage.SliceSection.map (quotientCleavage G)
    (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)
    (a := Over.mk x.unop.snd) (b := Over.mk y.unop.snd)
    (Over.homMk f.unop.val.unop
      (invariantSpectrumToOverQuotientMap_over P tSharp eU eR h_source h_target f))

/-- Cartesian restriction of the descended atlas sends identity point morphisms to identities. -/
private theorem invariantSpectrumToOverQuotientMap_id (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU)
    (x : (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.total) :
    invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι (𝟙 x) =
      𝟙 _ := by
  exact (Functor.Cleavage.SliceSection.total (quotientCleavage G) _
    (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).map_id
      (Over.mk x.unop.snd)

/-- Cartesian restriction of the descended atlas preserves composition of point morphisms. -/
private theorem invariantSpectrumToOverQuotientMap_comp (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU)
    {x y z : (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.total}
    (f : x ⟶ y) (g : y ⟶ z) :
    invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι (f ≫ g) =
      invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι f ≫
        invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι g := by
  exact (Functor.Cleavage.SliceSection.total (quotientCleavage G) _
    (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).map_comp
      (Over.homMk (U := Over.mk x.unop.snd) (V := Over.mk y.unop.snd) f.unop.val.unop
        (invariantSpectrumToOverQuotientMap_over P tSharp eU eR h_source h_target f))
      (Over.homMk (U := Over.mk y.unop.snd) (V := Over.mk z.unop.snd) g.unop.val.unop
        (invariantSpectrumToOverQuotientMap_over P tSharp eU eR h_source h_target g))

/-- The functor on total categories sending a `T`-point of `Ū` to the cartesian
reindexing of the descended atlas. -/
private def invariantSpectrumToOverQuotientFunctor (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.total ⥤
      (SmallQuotient.quotientStack (ofScheme G)).total where
  obj x :=
    ((quotientCleavage G).reindexObj x.unop.snd
      (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).1
  map f := invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι f
  map_id := invariantSpectrumToOverQuotientMap_id P G tSharp eU eR h_source h_target hU ι hι
  map_comp := invariantSpectrumToOverQuotientMap_comp P G tSharp eU eR h_source h_target hU ι hι

/-- The functor `invariantSpectrumToOverQuotientFunctor` lies over `Over S`. -/
private theorem invariantSpectrumToOverQuotientFunctor_w (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    invariantSpectrumToOverQuotientFunctor P G tSharp eU eR h_source h_target hU ι hι ⋙
        (SmallQuotient.quotientStack (ofScheme G)).p =
      (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids.p := by
  refine CategoryTheory.Functor.ext (fun x ↦ ((quotientCleavage G).reindexObj x.unop.snd
    (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)).2) ?_
  intro x y f
  letI : (SmallQuotient.quotientStack (ofScheme G)).p.IsHomLift f.unop.val.unop
      (invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι f) :=
    Functor.Cleavage.SliceSection.map_isHomLift (quotientCleavage G)
      (atlasDescentObject P G tSharp eU eR h_source h_target hU ι hι)
      (Over.homMk (U := Over.mk x.unop.snd) (V := Over.mk y.unop.snd) f.unop.val.unop
        (invariantSpectrumToOverQuotientMap_over P tSharp eU eR h_source h_target f))
  exact CategoryTheory.IsHomLift.fac' (SmallQuotient.quotientStack (ofScheme G)).p
    f.unop.val.unop
    (invariantSpectrumToOverQuotientMap P G tSharp eU eR h_source h_target hU ι hι f)

/-- The canonical 1-morphism `(ofOver Ū).toGroupoids ⟶ [U/R]` whose value on a
`T`-point of `Ū` is the cartesian reindexing of the descended atlas. -/
private def invariantSpectrumToOverQuotient (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    (ofOver (invariantSpectrum P tSharp eU eR h_source h_target)).toGroupoids ⟶
      (SmallQuotient.quotientStack (ofScheme G)) :=
  ofBasedFunctor
    (BasedFunctor.ofFunctor
      (invariantSpectrumToOverQuotientFunctor P G tSharp eU eR h_source h_target hU ι hι)
      (invariantSpectrumToOverQuotientFunctor_w P G tSharp eU eR h_source h_target hU ι
        hι))

/-- The canonical 1-morphism `Ū ⟶ [U/R]` through which the atlas of `G` factors
along the invariant-spectrum quotient of `P`. -/
def invariantSpectrumToQuotient (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    GroupoidsOver.slice (invariantSpectrum P tSharp eU eR h_source h_target) ⟶
      (SmallQuotient.quotientStack (ofScheme G)) :=
  (ofOverSliceEquiv (invariantSpectrum P tSharp eU eR h_source h_target)).inv ≫
    invariantSpectrumToOverQuotient P G tSharp eU eR h_source h_target hU ι hι

/-- Precomposition with `U ⟶ Ū` recovers the atlas of `[U/R]` up to a 2-isomorphism. -/
theorem invariantSpectrumToQuotient_comp_atlas (ι : GroupoidScheme.Hom P G)
    (hι : ι.IsIdentityOnObjects hU) :
    Nonempty
      (overMap (GroupoidScheme.invariantSpectrumQuotient P tSharp eU eR h_source h_target) ≫
          invariantSpectrumToQuotient P G tSharp eU eR h_source h_target hU ι hι ≅
        atlasFromSlice_eqToHom P G hU) := sorry

end AlgebraicGeometry.GroupoidAlgebraicSpace
