module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 35.8.5 (1): inverse image from the small Zariski site to the big
`τ`-site is the `τ`-sheafification of `f : T ⟶ S ↦ Γ(T, f^*F)`. -/
@[stacks 070S] #check
  (AlgebraicGeometry.Scheme.SiteRestriction.bigZariskiIso :
    ∀ (τ : StandardTopology) (S : Scheme.{u})
        (F : RingedSite.ModuleCat.{u}
          (AlgebraicGeometry.Scheme.Zariski.Small.ringedSite S)),
      (AlgebraicGeometry.Scheme.SiteRestriction.bigToZariski τ S).modulePullback.obj F ≅
        (_root_.PresheafOfModules.sheafification
          (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
            (AlgebraicGeometry.Scheme.SiteRestriction.bigZariskiPullbackSections τ S F))

/- The raw big-site pullback and the geometric pullback-sections presheaf
have isomorphic associated sheaves; raw equality need not hold. -/
#check
  (AlgebraicGeometry.Scheme.SiteRestriction.bigZariskiPullbackSections_sourceView :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules),
      IsIsomorphic
        ((PresheafOfModules.sheafification
          (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
            (Scheme.SiteRestriction.bigZariskiPullbackSections τ S
              (Scheme.SiteRestriction.sourceSmallZariskiView S F)))
        ((PresheafOfModules.sheafification
          (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
            (Scheme.Modules.PullbackSections.modulePresheaf (𝟭 (Over S)) F)))

/- Lemma 35.8.5 (2): inverse image from the small Zariski site to the small
étale site is the étale sheafification of `f : T ⟶ S ↦ Γ(T, f^*F)`. -/
@[stacks 070S] #check
  (AlgebraicGeometry.Scheme.SiteRestriction.smallEtaleZariskiIso :
    ∀ (S : Scheme.{u})
        (F : RingedSite.ModuleCat.{u}
          (AlgebraicGeometry.Scheme.Zariski.Small.ringedSite S)),
      (AlgebraicGeometry.Scheme.SiteRestriction.smallEtaleToZariski S).modulePullback.obj F ≅
        (_root_.PresheafOfModules.sheafification
          (𝟙 (AlgebraicGeometry.Scheme.Etale.Small.structureSheaf S).obj)).obj
            (AlgebraicGeometry.Scheme.SiteRestriction.smallEtaleZariskiPullbackSections S F))

/- The small-étale comparison also takes place after sheafification. -/
#check
  (AlgebraicGeometry.Scheme.SiteRestriction.smallEtaleZariskiPullbackSections_sourceView :
    ∀ (S : Scheme.{u}) (F : S.Modules),
      IsIsomorphic
        ((PresheafOfModules.sheafification
          (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
            (Scheme.SiteRestriction.smallEtaleZariskiPullbackSections S
              (Scheme.SiteRestriction.sourceSmallZariskiView S F)))
        ((PresheafOfModules.sheafification
          (𝟙 (Scheme.Etale.Small.structureSheaf S).obj)).obj
            (Scheme.Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) F)))

/- Lemma 35.8.5 (3): for non-Zariski `τ`, inverse image from the small étale
site to the big `τ`-site is the `τ`-sheafification of
`f : T ⟶ S ↦ Γ(T, f_small^*G)`. -/
@[stacks 070S] #check
  (AlgebraicGeometry.Scheme.SiteRestriction.bigEtaleIso :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski)
        (G : RingedSite.ModuleCat.{u}
          (AlgebraicGeometry.Scheme.Etale.Small.ringedSite S)),
      (AlgebraicGeometry.Scheme.SiteRestriction.bigToEtale τ S hτ).modulePullback.obj G ≅
        (_root_.PresheafOfModules.sheafification
          (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
            (AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections.over τ S hτ G))

/- For quasi-coherent coefficients, the associated sheaf has the geometric
pullback sections as its values. -/
#check
  (AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections.over_obj :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski)
        (G : RingedSite.ModuleCat.{u}
          (AlgebraicGeometry.Scheme.Etale.Small.ringedSite S))
        [G.IsQuasicoherent] (U : (Over S)ᵒᵖ),
      IsIsomorphic
        (((PresheafOfModules.sheafification
          (𝟙 (StandardTopology.Big.structureSheaf τ S).obj)).obj
            (Scheme.Etale.Modules.PullbackSections.over τ S hτ G)).val.obj U)
        (((AlgebraicGeometry.Scheme.Etale.Small.ringedHom U.unop.hom).modulePullback.obj
          G).val.obj
            (Opposite.op
              (AlgebraicGeometry.Scheme.Etale.mk
                (X := U.unop.left) (Y := U.unop.left)
                (CategoryStruct.id (obj := Scheme.{u}) U.unop.left)))))

/- Restriction in the presheaf of the third clause is the canonical pullback
restriction map. -/
#check
  (AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections.over_map :
    ∀ (τ : StandardTopology) (S : Scheme.{u}) (hτ : τ ≠ .zariski)
        (G : RingedSite.ModuleCat.{u}
          (AlgebraicGeometry.Scheme.Etale.Small.ringedSite S))
        {U V : (Over S)ᵒᵖ} (f : U ⟶ V),
      (AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections.over τ S hτ G).map f =
        ((_root_.PresheafOfModules.pullback.{u}
          (AlgebraicGeometry.Scheme.SiteRestriction.bigToEtale τ S hτ).structureSheafMap.hom).obj
            G.val).map f)
