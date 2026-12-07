module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.Universe

section ModuleForgetBaseChange

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable (Λ : Type v) [Ring Λ]

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P]

variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [X'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [Y'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [X.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [X'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [Y'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify Y'.smallEtaleTopology AddCommGrpCat.{w}]
variable [(sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{w}).IsRightAdjoint]
variable [(sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{w}).IsRightAdjoint]
variable [(sheafToPresheaf X'.smallEtaleTopology AddCommGrpCat.{w}).IsRightAdjoint]
variable [(sheafToPresheaf Y'.smallEtaleTopology AddCommGrpCat.{w}).IsRightAdjoint]
variable [(forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).PreservesLeftKanExtensions
  (smallEtalePullback g).op]
variable [(forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).PreservesLeftKanExtensions
  (smallEtalePullback g').op]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology Y'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
    Y'.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback g').sheafPushforwardContinuous AddCommGrpCat.{w}
    X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (f' ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (g' ≫ f)).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]

/- The abelian square is built from the same site pullback square and the
specified sheaf adjunctions.  In particular, it is not an arbitrary
comparison supplied by a caller. -/
def etaleAbelianSheafPullback_comp {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B)
    [hp : ((smallEtalePullback p).sheafPushforwardContinuous AddCommGrpCat.{w}
      A.smallEtaleTopology B.smallEtaleTopology).IsRightAdjoint]
    [hq : ((smallEtalePullback q).sheafPushforwardContinuous AddCommGrpCat.{w}
      B.smallEtaleTopology C.smallEtaleTopology).IsRightAdjoint]
    [hpq : ((smallEtalePullback (q ≫ p)).sheafPushforwardContinuous AddCommGrpCat.{w}
      A.smallEtaleTopology C.smallEtaleTopology).IsRightAdjoint] :
    (smallEtalePullback p).sheafPullback AddCommGrpCat.{w}
        A.smallEtaleTopology B.smallEtaleTopology ⋙
      (smallEtalePullback q).sheafPullback AddCommGrpCat.{w}
        B.smallEtaleTopology C.smallEtaleTopology ≅
    (smallEtalePullback (q ≫ p)).sheafPullback AddCommGrpCat.{w}
        A.smallEtaleTopology C.smallEtaleTopology :=
  let siteIso : smallEtalePullback p ⋙ smallEtalePullback q ≅
      smallEtalePullback (q ≫ p) :=
    (MorphismProperty.Over.pullbackComp q p).symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback p).sheafAdjunctionContinuous AddCommGrpCat.{w}
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback q).sheafAdjunctionContinuous AddCommGrpCat.{w}
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous AddCommGrpCat.{w}
      A.smallEtaleTopology C.smallEtaleTopology)
    (sheafPushforwardContinuousComp' siteIso AddCommGrpCat.{w}
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

def etaleAbelianSheafPullback_congr {A B : Scheme.{u}} {p q : A ⟶ B}
    (h : p = q)
    [hp : ((smallEtalePullback p).sheafPushforwardContinuous AddCommGrpCat.{w}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]
    [hq : ((smallEtalePullback q).sheafPushforwardContinuous AddCommGrpCat.{w}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint] :
    (smallEtalePullback p).sheafPullback AddCommGrpCat.{w}
        B.smallEtaleTopology A.smallEtaleTopology ≅
      (smallEtalePullback q).sheafPullback AddCommGrpCat.{w}
        B.smallEtaleTopology A.smallEtaleTopology :=
  h ▸ Iso.refl _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
def etaleAbelianSheafPullback_square
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    [hf : ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
    [hg : ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology Y'.smallEtaleTopology).IsRightAdjoint]
    [hf' : ((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hg' : ((smallEtalePullback g').sheafPushforwardContinuous AddCommGrpCat.{w}
      X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hfg : ((smallEtalePullback (f' ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hgF : ((smallEtalePullback (g' ≫ f)).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint] :
    (smallEtalePullback g).sheafPullback AddCommGrpCat.{w}
        Y.smallEtaleTopology Y'.smallEtaleTopology ⋙
      (smallEtalePullback f').sheafPullback AddCommGrpCat.{w}
        Y'.smallEtaleTopology X'.smallEtaleTopology ≅
    (smallEtalePullback f).sheafPullback AddCommGrpCat.{w}
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback g').sheafPullback AddCommGrpCat.{w}
        X.smallEtaleTopology X'.smallEtaleTopology :=
  etaleAbelianSheafPullback_comp (hpq := hfg) g f' ≪≫
    etaleAbelianSheafPullback_congr (hp := hfg) (hq := hgF) h_cart.w.symm ≪≫
    (etaleAbelianSheafPullback_comp (hpq := hgF) f g').symm

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
def etaleAbelianPushforwardBaseChange
    [hf : ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
    [hf' : ((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hg : ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology Y'.smallEtaleTopology).IsRightAdjoint]
    [hg' : ((smallEtalePullback g').sheafPushforwardContinuous AddCommGrpCat.{w}
      X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hfg : ((smallEtalePullback (f' ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hgF : ((smallEtalePullback (g' ≫ f)).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint] :
    (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback g).sheafPullback AddCommGrpCat.{w}
        Y.smallEtaleTopology Y'.smallEtaleTopology ⟶
    (smallEtalePullback g').sheafPullback AddCommGrpCat.{w}
        X.smallEtaleTopology X'.smallEtaleTopology ⋙
      (smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleAbelianSheafPullback_square f g f' g' h_cart)

def etaleModulePushforwardBaseChange_forgetLeft
    [hg : ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology Y'.smallEtaleTopology).IsRightAdjoint]
    [hf : ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
        (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)).obj
        ((etaleModulePushforward f Λ).obj F)) ≅
      ((smallEtalePullback g).sheafPullback AddCommGrpCat.{w}
        Y.smallEtaleTopology Y'.smallEtaleTopology).obj
        (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
          Y.smallEtaleTopology X.smallEtaleTopology).obj
          ((sheafCompose X.smallEtaleTopology
            (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F)) :=
  (etaleModuleSheafPullback_compSheafComposeIso g Λ).app
      ((etaleModulePushforward f Λ).obj F) ≪≫
    ((smallEtalePullback g).sheafPullback AddCommGrpCat.{w}
      Y.smallEtaleTopology Y'.smallEtaleTopology).mapIso
      ((etaleModulePushforward_compSheafComposeIso f Λ).app F)

def etaleModulePushforwardBaseChange_forgetRight
    [hf' : ((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    [hg' : ((smallEtalePullback g').sheafPushforwardContinuous AddCommGrpCat.{w}
      X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
        (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj
      ((etaleModulePushforward f' Λ).obj
        ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ)).obj F)) ≅
      ((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
        Y'.smallEtaleTopology X'.smallEtaleTopology).obj
        (((smallEtalePullback g').sheafPullback AddCommGrpCat.{w}
          X.smallEtaleTopology X'.smallEtaleTopology).obj
          ((sheafCompose X.smallEtaleTopology
            (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F)) :=
  (etaleModulePushforward_compSheafComposeIso f' Λ).app
      ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ)).obj F) ≪≫
    ((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{w}
      Y'.smallEtaleTopology X'.smallEtaleTopology).mapIso
      ((etaleModuleSheafPullback_compSheafComposeIso g' Λ).app F)

theorem etaleModulePushforwardBaseChange_forget_app
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).map
      ((etaleModulePushforwardBaseChange f g f' g' h_cart Λ).app F) =
      (etaleModulePushforwardBaseChange_forgetLeft f g Λ F).hom ≫
        (etaleAbelianPushforwardBaseChange (f := f) (g := g) (f' := f')
          (g' := g') (h_cart := h_cart)).app
          ((sheafCompose X.smallEtaleTopology
            (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).obj F) ≫
        (etaleModulePushforwardBaseChange_forgetRight (f' := f') (g' := g')
          (Λ := Λ) (F := F)).inv := by
  sorry

end ModuleForgetBaseChange

section SameUniverse

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
  Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
  Y.smallEtaleTopology Y'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback f').sheafPushforwardContinuous AddCommGrpCat.{u}
  Y'.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback g').sheafPushforwardContinuous AddCommGrpCat.{u}
  X.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (f' ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{u}
  Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (g' ≫ f)).sheafPushforwardContinuous AddCommGrpCat.{u}
  Y.smallEtaleTopology X'.smallEtaleTopology).IsRightAdjoint]

/-- In the coefficient universe, the generic mate is the existing abelian
`underivedBaseChange` facade. -/
theorem etaleAbelianPushforwardBaseChange_eq_underivedBaseChange :
    etaleAbelianPushforwardBaseChange f g f' g' h_cart =
      (AlgebraicGeometry.Scheme.Hom.underivedBaseChange f g f' g' h_cart) := by
  sorry

end SameUniverse

end AlgebraicGeometry.Scheme.Etale.Universe

end
