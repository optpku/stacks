module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology

/-!
# Essential Surjectivity of Quasicoherent Derived Pullback

Derived restriction along a quasi-compact open immersion is essentially surjective on
complexes with quasicoherent cohomology. The bounded-above and bounded cases additionally
assume that the target scheme is quasi-compact. The unbounded extension is constructed
from open-subspace direct image and its actual restriction counit.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- For an actual open subspace, scheme exact pullback and ringed-space restriction
are induced by the same module functor. The exactness proofs are irrelevant. -/
noncomputable def exactPullbackOpenIso (X : Scheme.{u}) (U : X.Opens) :
    (exactPullback U.ι).mapDerivedCategory ≅
      RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U :=
  Iso.refl _

/-- Restrict the specified `Rj_*` extension using the actual restriction counit.
Both directions come from the existing explicit counit isomorphism. -/
noncomputable def openPushforwardExtensionRestrictionIso
    (X : Scheme.{u}) (U : X.Opens) [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    (exactPullback U.ι).mapDerivedCategory.obj (openPushforwardExtension X U E).obj ≅
      E.obj :=
  (exactPullbackOpenIso X U).app (openPushforwardExtension X U E).obj ≪≫
    (RingedSpace.OpenSubspace.Pushforward.derivedCounitIso X.toRingedSpace U).app E.obj

/-- The comparison uses the specified counit as its forward map. -/
@[simp]
theorem openPushforwardExtensionRestrictionIso_hom
    (X : Scheme.{u}) (U : X.Opens) [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    (openPushforwardExtensionRestrictionIso X U E).hom =
      (RingedSpace.OpenSubspace.Pushforward.derivedCounit X.toRingedSpace U).app E.obj := by
  simp [openPushforwardExtensionRestrictionIso, exactPullbackOpenIso,
    openPushforwardExtension, RingedSpace.OpenSubspace.Pushforward.derivedCounitIso]

/-- The inverse comparison is the already constructed reverse counit. -/
@[simp]
theorem openPushforwardExtensionRestrictionIso_inv
    (X : Scheme.{u}) (U : X.Opens) [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    (openPushforwardExtensionRestrictionIso X U E).inv =
      (RingedSpace.OpenSubspace.Pushforward.derivedCounitInv X.toRingedSpace U).app E.obj := by
  simp [openPushforwardExtensionRestrictionIso, exactPullbackOpenIso,
    openPushforwardExtension, RingedSpace.OpenSubspace.Pushforward.derivedCounitIso]
  exact Category.comp_id _

/-- The specified extension is an actual preimage for scheme restriction. -/
noncomputable def openPushforwardExtensionPullbackIso
    (X : Scheme.{u}) (U : X.Opens) [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace)) :
    (pullback U.ι).obj (openPushforwardExtension X U E) ≅ E :=
  ObjectProperty.isoMk _ (openPushforwardExtensionRestrictionIso X U E)

/-- Only the restriction of the extension is pseudo-coherent. Direct image need
not be pseudo-coherent on the ambient scheme. -/
theorem openPushforwardExtension_restriction_isPseudoCoherent
    (X : Scheme.{u}) (U : X.Opens) [QuasiCompact U.ι]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toScheme.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E.obj) :
    RingedSpace.ModuleDerived.IsPseudoCoherent
      ((exactPullback U.ι).mapDerivedCategory.obj (openPushforwardExtension X U E).obj) := by
  rcases hE with ⟨K, e, hK⟩
  exact ⟨K, openPushforwardExtensionRestrictionIso X U E ≪≫ e, hK⟩

/-- Composition of scheme exact pullback, induced from the actual module
pullback composition isomorphism and localization. -/
noncomputable def exactPullbackCompIso {X U V : Scheme.{u}}
    (f : V ⟶ U) (g : U ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] :
    (exactPullback (f ≫ g)).mapDerivedCategory ≅
      (exactPullback g).mapDerivedCategory ⋙ (exactPullback f).mapDerivedCategory := by
  let e : exactPullback (f ≫ g) ≅ (exactPullback g).comp (exactPullback f) :=
    ObjectProperty.isoMk _ (RingedSpace.Hom.pullbackCompIso f.toShHom g.toShHom)
  exact ExactFunctor.MapDerivedCategory.mapIso e ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso (exactPullback g) (exactPullback f)

/-- Equality of open immersions gives equality of their exact derived pullbacks. -/
noncomputable def exactPullbackCongr {X U : Scheme.{u}} {f g : U ⟶ X}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    (exactPullback f).mapDerivedCategory ≅ (exactPullback g).mapDerivedCategory :=
  eqToIso (by subst g; rfl)

/-- Identity comparison for scheme exact pullback, induced from the module
pullback identity isomorphism. -/
noncomputable def exactPullbackIdIso (X : Scheme.{u}) :
    (exactPullback (𝟙 X)).mapDerivedCategory ≅
      𝟭 (RingedSpace.ModuleDerived X.toRingedSpace) := by
  let e : exactPullback (𝟙 X) ≅ ExactFunctor.id X.toRingedSpace.Modules :=
    ObjectProperty.isoMk _ (RingedSpace.Hom.pullbackIdIso X.toRingedSpace)
  exact ExactFunctor.MapDerivedCategory.mapIso e ≪≫
    ExactFunctor.MapDerivedCategory.idFunctorIso X.toRingedSpace.Modules

/-- The specified isomorphism of an open immersion with its open image. Both
maps are the native open-immersion lifts. -/
noncomputable def rangeIso {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    U ≅ j.opensRange.toScheme :=
  IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by rw [Scheme.Opens.range_ι]; rfl)

@[reassoc (attr := simp)]
theorem rangeIso_hom_fac {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (rangeIso j).hom ≫ j.opensRange.ι = j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
theorem rangeIso_inv_fac {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (rangeIso j).inv ≫ j = j.opensRange.ι :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

/-- Quasi-compactness transfers to the actual open-image inclusion. -/
theorem rangeInclusion_quasiCompact {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] : QuasiCompact j.opensRange.ι := by
  rw [← rangeIso_inv_fac j]
  infer_instance

/-- The specified ambient extension for any quasi-compact open immersion:
transport to its open image, then apply the open-subspace `Rj_*` owner. -/
noncomputable def pushforwardExtension {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  letI := rangeInclusion_quasiCompact j
  openPushforwardExtension X j.opensRange ((pullback (rangeIso j).inv).obj E)

/-- Restriction of the specified ambient extension is identified with the input
by the actual open-subspace counit and the native isomorphism onto the open image. -/
noncomputable def pushforwardExtensionRestrictionIso {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)) :
    (exactPullback j).mapDerivedCategory.obj (pushforwardExtension j E).obj ≅ E.obj := by
  let e := rangeIso j
  letI := rangeInclusion_quasiCompact j
  let F := openPushforwardExtension X j.opensRange ((pullback e.inv).obj E)
  change (exactPullback j).mapDerivedCategory.obj F.obj ≅ E.obj
  exact
    (exactPullbackCongr (rangeIso_hom_fac j).symm).app F.obj ≪≫
    (exactPullbackCompIso e.hom j.opensRange.ι).app F.obj ≪≫
    (exactPullback e.hom).mapDerivedCategory.mapIso
      (openPushforwardExtensionRestrictionIso X j.opensRange ((pullback e.inv).obj E)) ≪≫
    ((exactPullbackCompIso e.hom e.inv).app E.obj).symm ≪≫
    (exactPullbackCongr e.hom_inv_id).app E.obj ≪≫
    (exactPullbackIdIso U).app E.obj

/-- The restriction comparison inside the quasicoherent full subcategory. -/
noncomputable def pushforwardExtensionPullbackIso {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)) :
    (pullback j).obj (pushforwardExtension j E) ≅ E :=
  ObjectProperty.isoMk _ (pushforwardExtensionRestrictionIso j E)

/-- Pseudo-coherence is required only after restriction to the open domain. -/
theorem pushforwardExtension_restriction_isPseudoCoherent
    {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E.obj) :
    RingedSpace.ModuleDerived.IsPseudoCoherent
      ((exactPullback j).mapDerivedCategory.obj (pushforwardExtension j E).obj) := by
  rcases hE with ⟨K, e, hK⟩
  exact ⟨K, pushforwardExtensionRestrictionIso j E ≪≫ e, hK⟩

/-- The ambient extension needed in the first step of Stacks 08EE. Its underlying
object is the specified open direct image; pseudo-coherence supplies quasicoherent
cohomology of the input, without an affine hypothesis on the ambient scheme. -/
noncomputable def pushforwardExtensionOfPseudoCoherent
    {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  pushforwardExtension j
    ⟨E, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hE⟩

/-- The specified restriction comparison for a pseudo-coherent input. -/
noncomputable def pushforwardExtensionOfPseudoCoherentRestrictionIso
    {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    (exactPullback j).mapDerivedCategory.obj
      (pushforwardExtensionOfPseudoCoherent j E hE).obj ≅ E :=
  pushforwardExtensionRestrictionIso j
    ⟨E, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hE⟩

/-- The ambient extension of a pseudo-coherent input is pseudo-coherent after
restriction to its open domain. -/
theorem pushforwardExtensionOfPseudoCoherent_restriction_isPseudoCoherent
    {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    RingedSpace.ModuleDerived.IsPseudoCoherent
      ((exactPullback j).mapDerivedCategory.obj
        (pushforwardExtensionOfPseudoCoherent j E hE).obj) :=
  pushforwardExtension_restriction_isPseudoCoherent j
    ⟨E, ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hE⟩ hE

/-- Derived restriction on unbounded complexes with quasicoherent cohomology along a
quasi-compact open immersion is essentially surjective. -/
instance pullbackEssSurj {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] :
    (pullback j).EssSurj where
  mem_essImage E := ⟨pushforwardExtension j E, ⟨pushforwardExtensionPullbackIso j E⟩⟩

/-- Derived restriction on bounded-below complexes with quasicoherent cohomology along a
quasi-compact open immersion is essentially surjective. -/
instance pullbackPlusEssSurj {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] :
    (pullbackPlus j).EssSurj := sorry

/-- If the target scheme is quasi-compact, derived restriction on bounded-above complexes
with quasicoherent cohomology along a quasi-compact open immersion is essentially
surjective. -/
instance pullbackMinusEssSurj {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] [CompactSpace X] :
    (pullbackMinus j).EssSurj := sorry

/-- If the target scheme is quasi-compact, derived restriction on bounded complexes with
quasicoherent cohomology along a quasi-compact open immersion is essentially surjective. -/
instance pullbackBoundedEssSurj {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] [CompactSpace X] :
    (pullbackBounded j).EssSurj := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion
