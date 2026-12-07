module

public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheafification

/-!
# Pullback sections on standard scheme sites

This file identifies inverse images of modules along the standard restriction
morphisms with sheafifications of their pullback-sections presheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

/-- The identity of `T`, viewed as the terminal object of its small Zariski site. -/
def smallZariskiTerminal (T : Scheme.{u}) : T.smallZariskiSite :=
  MorphismProperty.Over.mk _ (𝟙 T) inferInstance

/-- The structure morphism of `smallZariskiTerminal T` is the identity of `T`. -/
theorem smallZariskiTerminal_hom (T : Scheme.{u}) :
    (smallZariskiTerminal T).hom = 𝟙 T := rfl

/-- The pullback-sections presheaf on the big `τ`-site associated to a module on
the small Zariski site. -/
noncomputable def bigZariskiPullbackSections
    (τ : StandardTopology) (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    _root_.PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj :=
  (_root_.PresheafOfModules.pullback.{u}
    (bigToZariski τ S).structureSheafMap.hom).obj F.val

/-- The big-site pullback-sections presheaf is the canonical presheaf pullback. -/
theorem bigZariskiPullbackSections_def
    (τ : StandardTopology) (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    bigZariskiPullbackSections τ S F =
      (_root_.PresheafOfModules.pullback.{u}
        (bigToZariski τ S).structureSheafMap.hom).obj F.val := rfl

/-- For quasi-coherent coefficients, the associated sheaf of the raw pullback has
the geometric pullback sections. The raw presheaf need not have these sections. -/
theorem bigZariskiPullbackSections_obj
    (τ : StandardTopology) (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S))
    [F.IsQuasicoherent] (U : Over S) :
    IsIsomorphic
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (bigZariskiPullbackSections τ S F)).val.obj (Opposite.op U))
      (((Scheme.Zariski.Small.ringedHom U.hom).modulePullback.obj F).val.obj
        (Opposite.op (smallZariskiTerminal U.left))) := sorry

/-- The canonical inverse-image/sheafification isomorphism for restriction from
the small Zariski site to the big `τ`-site. -/
noncomputable def bigZariskiIso
    (τ : StandardTopology) (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    (bigToZariski τ S).modulePullback.obj F ≅
      (_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (bigZariskiPullbackSections τ S F) :=
  (@SheafOfModules.pullbackIso
    _ _ _ _ _ _ _ _ _
    (RingedSite.Hom.base_isContinuous (bigToZariski τ S))
    (bigToZariski τ S).structureSheafMap
    (bigToZariski_presheafPushforward_isRightAdjoint τ S)
    (big_hasWeakSheafify τ S) (big_wEqualsLocallyBijective τ S)).app F

/-- The topology on the small étale category induced by the big Zariski topology. -/
def smallEtaleZariskiTopology (S : Scheme.{u}) : GrothendieckTopology S.Etale :=
  (Scheme.Etale.forget S).inducedTopology
    (StandardTopology.zariski.overTopology S)

/-- The small-étale Zariski topology is induced along the forgetful functor to
schemes over `S`. -/
theorem smallEtaleZariskiTopology_def (S : Scheme.{u}) :
    smallEtaleZariskiTopology S =
      (Scheme.Etale.forget S).inducedTopology
        (StandardTopology.zariski.overTopology S) := rfl

/-- The pullback-sections presheaf on the small étale site associated to a
module on the small Zariski site. -/
noncomputable def smallEtaleZariskiPullbackSections
    (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    _root_.PresheafOfModules.{u} (Scheme.Etale.Small.structureSheaf S).obj :=
  (_root_.PresheafOfModules.pullback.{u}
    (smallEtaleToZariski S).structureSheafMap.hom).obj F.val

/-- The small-étale pullback-sections presheaf is the canonical presheaf pullback. -/
theorem smallEtaleZariskiPullbackSections_def
    (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    smallEtaleZariskiPullbackSections S F =
      (_root_.PresheafOfModules.pullback.{u}
        (smallEtaleToZariski S).structureSheafMap.hom).obj F.val := rfl

/-- For quasi-coherent coefficients, sheafifying the raw small-étale pullback gives
the module of sections of the geometric pullback. -/
theorem smallEtaleZariskiPullbackSections_obj
    (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S))
    [F.IsQuasicoherent] (U : S.Etale) :
    IsIsomorphic
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
          (smallEtaleZariskiPullbackSections S F)).val.obj (Opposite.op U))
      (((Scheme.Zariski.Small.ringedHom U.hom).modulePullback.obj F).val.obj
        (Opposite.op (smallZariskiTerminal U.left))) := sorry

/-- The canonical inverse-image/sheafification isomorphism from the small
Zariski site to the small étale site. -/
noncomputable def smallEtaleZariskiIso
    (S : Scheme.{u})
    (F : RingedSite.ModuleCat.{u} (Scheme.Zariski.Small.ringedSite S)) :
    (smallEtaleToZariski S).modulePullback.obj F ≅
      (_root_.PresheafOfModules.sheafification
        (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
          (smallEtaleZariskiPullbackSections S F) :=
  (@SheafOfModules.pullbackIso
    _ _ _ _ _ _ _ _ _
    (RingedSite.Hom.base_isContinuous (smallEtaleToZariski S))
    (smallEtaleToZariski S).structureSheafMap
    (smallEtaleToZariski_presheafPushforward_isRightAdjoint S)
    (smallEtale_hasWeakSheafify S) (smallEtale_wEqualsLocallyBijective S)).app F

end AlgebraicGeometry.Scheme.SiteRestriction

namespace AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

/-- The pullback-sections presheaf on the big `τ`-site associated to a module
on the small étale site. -/
noncomputable def over (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S)) :
    _root_.PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj :=
  (_root_.PresheafOfModules.pullback.{u}
    (Scheme.SiteRestriction.bigToEtale τ S hτ).structureSheafMap.hom).obj G.val

/-- The étale pullback-sections presheaf is the canonical presheaf pullback. -/
theorem over_def (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S)) :
    over τ S hτ G =
      (_root_.PresheafOfModules.pullback.{u}
        (Scheme.SiteRestriction.bigToEtale τ S hτ).structureSheafMap.hom).obj
          G.val := rfl

/-- The legacy raw presheaf is identified with the actual finite free-Kan
construction by the comparison of their proved adjunctions. -/
noncomputable def overIso (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S)) :
    (Scheme.SiteRestriction.bigEtalePresheafPullback τ S hτ).obj G.val ≅
      over τ S hτ G :=
  (Scheme.SiteRestriction.bigEtalePresheafPullbackIso τ S hτ).app G.val

/-- For quasi-coherent coefficients, the associated sheaf of the raw pullback has
the sections of the geometric small-étale pullback. -/
theorem over_obj (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S))
    [G.IsQuasicoherent] (U : (Over S)ᵒᵖ) :
    IsIsomorphic
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (over τ S hτ G)).val.obj U)
      (((Scheme.Etale.Small.ringedHom U.unop.hom).modulePullback.obj G).val.obj
        (Opposite.op
          (Scheme.Etale.mk (X := U.unop.left) (Y := U.unop.left)
            (CategoryStruct.id (obj := Scheme.{u}) U.unop.left)))) := sorry

/-- Restriction in `over τ S hτ G` is the restriction map of the canonical
presheaf pullback. -/
theorem over_map (τ : StandardTopology) (S : Scheme.{u})
    (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S))
    {U V : (Over S)ᵒᵖ} (f : U ⟶ V) :
    (over τ S hτ G).map f =
      ((_root_.PresheafOfModules.pullback.{u}
        (Scheme.SiteRestriction.bigToEtale τ S hτ).structureSheafMap.hom).obj
          G.val).map f := rfl

end AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

namespace AlgebraicGeometry.Scheme.SiteRestriction

/-- The canonical inverse-image/sheafification isomorphism from the small
étale site to the big `τ`-site. -/
noncomputable def bigEtaleIso
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite S)) :
    (bigToEtale τ S hτ).modulePullback.obj G ≅
      (_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (Etale.Modules.PullbackSections.over τ S hτ G) :=
  (@SheafOfModules.pullbackIso
    _ _ _ _ _ _ _ _ _
    (RingedSite.Hom.base_isContinuous (bigToEtale τ S hτ))
    (bigToEtale τ S hτ).structureSheafMap
    (bigToEtale_presheafPushforward_isRightAdjoint τ S hτ)
    (big_hasWeakSheafify τ S) (big_wEqualsLocallyBijective τ S)).app G

/-- The pullback-sections presheaf of a scheme module is a sheaf on the explicit
small Zariski site. -/
theorem sourceSmallZariskiView_isSheaf (S : Scheme.{u}) (F : S.Modules) :
    Presheaf.IsSheaf S.smallZariskiTopology
      (Scheme.Modules.PullbackSections.modulePresheaf
        S.smallZariskiForget F).presheaf := sorry

/-- A scheme module viewed on the global-sections small Zariski ringed site by
the formula `U ↦ Γ(U, F|_U)`. -/
noncomputable def sourceSmallZariskiView (S : Scheme.{u}) (F : S.Modules) :
    RingedSite.ModuleCat.{u} (Zariski.Small.ringedSite S) :=
  ⟨Scheme.Modules.PullbackSections.modulePresheaf S.smallZariskiForget F,
    sourceSmallZariskiView_isSheaf S F⟩

/-- The underlying presheaf of `sourceSmallZariskiView` is the
pullback-sections module presheaf. -/
theorem sourceSmallZariskiView_val (S : Scheme.{u}) (F : S.Modules) :
    (sourceSmallZariskiView S F).val =
      Scheme.Modules.PullbackSections.modulePresheaf
        S.smallZariskiForget F := rfl

set_option maxHeartbeats 2000000 in
/-- Geometric big-site sections restrict on the small Zariski site by the identity
on sections. -/
noncomputable def bigZariskiGeometricRestriction
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    (sourceSmallZariskiView S F).val ⟶
      (PresheafOfModules.pushforward (bigToZariski τ S).structureSheafMap.hom).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F) where
  app U :=
    let source := (sourceSmallZariskiView S F).val.obj U
    let target := ((PresheafOfModules.pushforward
      (bigToZariski τ S).structureSheafMap.hom).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F)).obj U
    @ModuleCat.ofHom ((Scheme.Zariski.Small.structureSheaf S).obj.obj U) _
      source target (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
      (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target) {
      toFun := fun s ↦ s
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  naturality := by intros; ext s; rfl

/-- The geometric restriction sends each section to itself. -/
theorem bigZariskiGeometricRestriction_app
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules)
    (U : S.smallZariskiSiteᵒᵖ) (s : (sourceSmallZariskiView S F).val.obj U) :
    (bigZariskiGeometricRestriction τ S F).app U s = s := rfl

/-- The raw big-site comparison is the adjoint transpose of the specified restriction
map. It is not in general an isomorphism of presheaves. -/
noncomputable def bigZariskiPullbackSectionsComparison
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    bigZariskiPullbackSections τ S (sourceSmallZariskiView S F) ⟶
      Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F :=
  ((PresheafOfModules.pullbackPushforwardAdjunction
    (bigToZariski τ S).structureSheafMap.hom).homEquiv _ _).symm
      (bigZariskiGeometricRestriction τ S F)

/-- The raw big-site map is characterized by its specified adjoint transpose. -/
theorem bigZariskiPullbackSectionsComparison_transpose
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    ((PresheafOfModules.pullbackPushforwardAdjunction
      (bigToZariski τ S).structureSheafMap.hom).homEquiv _ _)
        (bigZariskiPullbackSectionsComparison τ S F) =
      bigZariskiGeometricRestriction τ S F :=
  Equiv.apply_symm_apply _ _

/-- The big-site geometric comparison, after applying the existing sheafification functor. -/
noncomputable def bigZariskiSheafComparison
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    ((PresheafOfModules.sheafification
      (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
        (bigZariskiPullbackSections τ S (sourceSmallZariskiView S F))) ⟶
    ((PresheafOfModules.sheafification
      (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F)) :=
  (PresheafOfModules.sheafification
    (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).map
      (bigZariskiPullbackSectionsComparison τ S F)

/-- The specified big-site transpose comparison becomes invertible after sheafification
(070S). -/
theorem bigZariskiSheafComparison_isIso
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    IsIso (bigZariskiSheafComparison τ S F) := sorry

/-- The raw inverse-image presheaf and the geometric pullback-sections presheaf have
isomorphic associated sheaves, via the specified transpose comparison (070S). -/
theorem bigZariskiPullbackSections_sourceView
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) :
    IsIsomorphic
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (bigZariskiPullbackSections τ S (sourceSmallZariskiView S F))))
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
          (Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F))) := by
  letI := bigZariskiSheafComparison_isIso τ S F
  exact ⟨asIso (bigZariskiSheafComparison τ S F)⟩

set_option maxHeartbeats 2000000 in
/-- On small Zariski objects, geometric small-étale sections restrict by the identity
on sections. This is the input for the canonical comparison by adjunction. -/
noncomputable def smallEtaleZariskiGeometricRestriction
    (S : Scheme.{u}) (F : S.Modules) :
    (sourceSmallZariskiView S F).val ⟶
      (PresheafOfModules.pushforward (smallEtaleToZariski S).structureSheafMap.hom).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) F) where
  app U :=
    let source := (sourceSmallZariskiView S F).val.obj U
    let target := ((PresheafOfModules.pushforward
      (smallEtaleToZariski S).structureSheafMap.hom).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) F)).obj U
    @ModuleCat.ofHom ((Scheme.Zariski.Small.structureSheaf S).obj.obj U) _
      source target (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
      (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target) {
      toFun := fun s ↦ s
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  naturality := by intros; ext s; rfl

/-- The small-étale geometric restriction also sends each section to itself. -/
theorem smallEtaleZariskiGeometricRestriction_app
    (S : Scheme.{u}) (F : S.Modules)
    (U : S.smallZariskiSiteᵒᵖ) (s : (sourceSmallZariskiView S F).val.obj U) :
    (smallEtaleZariskiGeometricRestriction S F).app U s = s := rfl

/-- The raw comparison is the adjoint transpose of the identity on geometric sections
over the small Zariski site. It is not asserted to be an isomorphism. -/
noncomputable def smallEtaleZariskiPullbackSectionsComparison
    (S : Scheme.{u}) (F : S.Modules) :
    smallEtaleZariskiPullbackSections S (sourceSmallZariskiView S F) ⟶
      Scheme.Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) F :=
  ((PresheafOfModules.pullbackPushforwardAdjunction
    (smallEtaleToZariski S).structureSheafMap.hom).homEquiv _ _).symm
      (smallEtaleZariskiGeometricRestriction S F)

/-- The raw small-étale map is characterized by its specified adjoint transpose. -/
theorem smallEtaleZariskiPullbackSectionsComparison_transpose
    (S : Scheme.{u}) (F : S.Modules) :
    ((PresheafOfModules.pullbackPushforwardAdjunction
      (smallEtaleToZariski S).structureSheafMap.hom).homEquiv _ _)
        (smallEtaleZariskiPullbackSectionsComparison S F) =
      smallEtaleZariskiGeometricRestriction S F :=
  Equiv.apply_symm_apply _ _

/-- The specified comparison of associated sheaves is obtained by sheafifying the
adjoint-transpose map, rather than choosing an arbitrary isomorphism. -/
noncomputable def smallEtaleZariskiSheafComparison
    (S : Scheme.{u}) (F : S.Modules) :
    ((PresheafOfModules.sheafification
      (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
        (smallEtaleZariskiPullbackSections S (sourceSmallZariskiView S F))) ⟶
    ((PresheafOfModules.sheafification
      (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
        (Scheme.Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) F)) :=
  (PresheafOfModules.sheafification
    (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).map
      (smallEtaleZariskiPullbackSectionsComparison S F)

/-- The canonical transpose comparison becomes an isomorphism after sheafification
(070S). This property concerns the specified map above. -/
theorem smallEtaleZariskiSheafComparison_isIso
    (S : Scheme.{u}) (F : S.Modules) :
    IsIso (smallEtaleZariskiSheafComparison S F) := sorry

/-- Small-étale specialization of the sheafified comparison (070S), witnessed by the
specified adjoint-transpose map. -/
theorem smallEtaleZariskiPullbackSections_sourceView
    (S : Scheme.{u}) (F : S.Modules) :
    IsIsomorphic
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
          (smallEtaleZariskiPullbackSections S (sourceSmallZariskiView S F))))
      (((_root_.PresheafOfModules.sheafification
        (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
          (Scheme.Modules.PullbackSections.modulePresheaf
            (Scheme.Etale.forget S) F))) := by
  letI := smallEtaleZariskiSheafComparison_isIso S F
  exact ⟨asIso (smallEtaleZariskiSheafComparison S F)⟩

/-- The presheaf `f : T ⟶ S ↦ Γ(T, f^*F)` is a sheaf for the big Zariski
topology. -/
theorem bigZariskiPullbackSections_isSheafZariski
    (S : Scheme.{u}) (F : S.Modules) :
    Presheaf.IsSheaf (StandardTopology.zariski.overTopology S)
      (Scheme.Modules.PullbackSections.modulePresheaf
        (𝟭 (Over S)) F).presheaf := sorry

/-- The presheaf `f : T ⟶ S ↦ Γ(T, f^*F)` on the small étale category is a
sheaf for its induced Zariski topology. -/
theorem smallEtalePullbackSections_isSheafZariski
    (S : Scheme.{u}) (F : S.Modules) :
    Presheaf.IsSheaf (smallEtaleZariskiTopology S)
      (Scheme.Modules.PullbackSections.modulePresheaf
        (Scheme.Etale.forget S) F).presheaf := sorry

end AlgebraicGeometry.Scheme.SiteRestriction

namespace AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

/-- The explicit local étale sheafification of the raw presheaf pullback is
an étale sheaf. This does not identify the raw Kan extension with the
geometric rule `f : T ⟶ S ↦ Γ(T, f_small^*G)`. -/
theorem isSheaf
    (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski)
    (G : RingedSite.ModuleCat.{u} (Etale.Small.ringedSite S)) :
    Presheaf.IsSheaf (StandardTopology.etale.overTopology S)
      (SmallSheafify.presheaf (over τ S hτ G).presheaf) :=
  SmallSheafify.presheaf_isSheaf (over τ S hτ G).presheaf

end AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

namespace AlgebraicGeometry.Scheme.Modules.PullbackSections

open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- On an affine scheme, a morphism between quasi-coherent modules is invertible
if its actual map on global sections is invertible. -/
theorem isIso_of_affine_evaluation {X : Scheme.{u}} [IsAffine X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N)
    [IsIso ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).map f)] :
    IsIso f := by
  let e := X.isoSpec
  let D := Modules.restrictFunctor e.inv
  haveI : (D.obj M).IsQuasicoherent := Modules.isQuasicoherent_restrictFunctor e.inv M
  haveI : (D.obj N).IsQuasicoherent := Modules.isQuasicoherent_restrictFunctor e.inv N
  let φ := D.map f
  have ht : e.inv ''ᵁ ⊤ = ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso]
  have hb : Function.Bijective (φ.val.app (Opposite.op ⊤)) := by
    change Function.Bijective (f.val.app (Opposite.op (e.inv ''ᵁ ⊤)))
    rw [ht]
    exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).map f)
  haveI : IsIso ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  haveI : IsIso φ := by
    have h :
        (tilde.functor Γ(X, ⊤)).map ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) ≫
          (D.obj N).fromTildeΓ = (D.obj M).fromTildeΓ ≫ φ :=
      Modules.fromTildeΓNatTrans.naturality φ
    haveI : IsIso (D.obj M).fromTildeΓ := inferInstance
    haveI : IsIso (D.obj N).fromTildeΓ := inferInstance
    have hi : IsIso ((tilde.functor Γ(X, ⊤)).map
        ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ)) :=
      Functor.map_isIso (tilde.functor Γ(X, ⊤)) _
    haveI : IsIso ((tilde.functor Γ(X, ⊤)).map
        ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) ≫ (D.obj N).fromTildeΓ) :=
      IsIso.comp_isIso' hi inferInstance
    exact IsIso.of_isIso_fac_left h.symm
  let E : X.Modules ≌ (Spec Γ(X, ⊤)).Modules :=
    CategoryTheory.Equivalence.mk D (Modules.restrictFunctor e.hom)
      ((Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Modules.restrictFunctorId).symm
      ((Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
        Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Modules.restrictFunctorId)
  haveI : IsIso (E.functor.map f) := by
    change IsIso φ
    infer_instance
  exact isIso_of_reflects_iso f E.functor

end AlgebraicGeometry.Scheme.Modules.PullbackSections
