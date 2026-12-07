module

public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Injective
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Direct image along a proper morphism commutes with inverse image in a cartesian
square of schemes for every set-valued small étale sheaf. -/
@[stacks 0A3U]
theorem proper_baseChange_isIso {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [IsProper f] :
    IsIso (BaseChange.setMap g f' g' f h_cart.flip F) := sorry

/-- The canonical comparison for a cartesian square with a proper direct-image
morphism is an isomorphism when the cartesian-square proof is supplied by `Fact`. -/
instance proper_baseChange_isIso_of_fact {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    [h_cart : Fact (IsPullback g' f' f g)]
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [IsProper f] :
    IsIso (BaseChange.setMap g f' g' f h_cart.out.flip F) :=
  proper_baseChange_isIso f g f' g' h_cart.out F

noncomputable section

/-- The underlying-set functor, lifted only on the set side. Abelian coefficients
remain in their original universe. -/
def properBaseChangeForget : AddCommGrpCat.{u} ⥤ Type (u + 1) :=
  CategoryTheory.forget AddCommGrpCat.{u} ⋙ uliftFunctor.{u + 1, u}

/-- Forgetting abelian structure and lifting sets preserves the sheaf condition. -/
instance properBaseChangeForget_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose properBaseChangeForget.{u} := by
  letI : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  letI : PreservesLimitsOfSize.{u, u + 1} uliftFunctor.{u + 1, u} := by
    infer_instance
  letI : PreservesLimitsOfSize.{u, u + 1} properBaseChangeForget.{u} :=
    comp_preservesLimits _ _
  exact hasSheafCompose_of_preservesLimitsOfSize
    (J := X.smallEtaleTopology) (F := properBaseChangeForget.{u})

/-- The specified change-of-coefficients comparison is the transpose of the
forgotten abelian pullback unit. Its source uses large sets, not large groups. -/
def properBaseChangeForgetPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ((smallEtalePullback f).sheafPullback (Type (u + 1))
      Y.smallEtaleTopology X.smallEtaleTopology).obj
        ((sheafCompose Y.smallEtaleTopology properBaseChangeForget).obj F) ⟶
      (sheafCompose X.smallEtaleTopology properBaseChangeForget).obj
        ((Hom.etaleAbelianSheafPullback f).obj F) :=
  (((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology).homEquiv _ _).symm
      ((sheafCompose Y.smallEtaleTopology properBaseChangeForget).map
        (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app F))

/-- The coefficient comparison commutes with the actual adjunction units. -/
theorem properBaseChangeForgetPullback_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
        Y.smallEtaleTopology X.smallEtaleTopology).unit.app
          ((sheafCompose Y.smallEtaleTopology properBaseChangeForget).obj F)) ≫
      ((smallEtalePullback f).sheafPushforwardContinuous (Type (u + 1))
        Y.smallEtaleTopology X.smallEtaleTopology).map
          (properBaseChangeForgetPullback f F) =
      (sheafCompose Y.smallEtaleTopology properBaseChangeForget).map
        (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app F) := by
  exact (((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology).homEquiv _ _).apply_symm_apply _

/-- The unit equation uniquely determines the change-of-coefficients map. -/
theorem properBaseChangeForgetPullback_unique {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (α : ((smallEtalePullback f).sheafPullback (Type (u + 1))
        Y.smallEtaleTopology X.smallEtaleTopology).obj
          ((sheafCompose Y.smallEtaleTopology properBaseChangeForget).obj F) ⟶
        (sheafCompose X.smallEtaleTopology properBaseChangeForget).obj
          ((Hom.etaleAbelianSheafPullback f).obj F))
    (hα : (((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
        Y.smallEtaleTopology X.smallEtaleTopology).unit.app
          ((sheafCompose Y.smallEtaleTopology properBaseChangeForget).obj F)) ≫
      ((smallEtalePullback f).sheafPushforwardContinuous (Type (u + 1))
        Y.smallEtaleTopology X.smallEtaleTopology).map α =
      (sheafCompose Y.smallEtaleTopology properBaseChangeForget).map
        (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app F)) :
    α = properBaseChangeForgetPullback f F := by
  apply (((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
    Y.smallEtaleTopology X.smallEtaleTopology).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact hα.trans (properBaseChangeForgetPullback_unit f F).symm

/-- Inverse image commutes with the specified lifted forgetful functor. This
is a coefficient comparison, independent of any properness hypothesis. -/
theorem properBaseChangeForgetPullback_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (properBaseChangeForgetPullback f F) := by
  sorry

/-- The two specified base-change mates commute with the unit-defined coefficient
comparison. No isomorphism between their endpoints is supplied as input. -/
theorem properBaseChangeForgetPullback_underivedBaseChange
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    properBaseChangeForgetPullback g ((Hom.abelianPushforwardAlong f).obj F) ≫
        (sheafCompose Y'.smallEtaleTopology properBaseChangeForget).map
          ((Hom.underivedBaseChange f g f' g' h_cart).app F) =
      BaseChange.setMap g f' g' f h_cart.flip
          ((sheafCompose X.smallEtaleTopology properBaseChangeForget).obj F) ≫
        ((smallEtalePullback f').sheafPushforwardContinuous (Type (u + 1))
          Y'.smallEtaleTopology X'.smallEtaleTopology).map
            (properBaseChangeForgetPullback g' F) := by
  sorry

/-- Proper base change for the actual underived abelian mate, with no torsion
condition and with abelian coefficients in the original universe. -/
theorem proper_underivedBaseChange_isIso
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    IsIso ((Hom.underivedBaseChange f g f' g' h_cart).app F) := by
  letI := properBaseChangeForgetPullback_isIso g ((Hom.abelianPushforwardAlong f).obj F)
  letI := properBaseChangeForgetPullback_isIso g' F
  letI := proper_baseChange_isIso f g f' g' h_cart
    ((sheafCompose X.smallEtaleTopology properBaseChangeForget).obj F)
  haveI : IsIso (properBaseChangeForgetPullback g ((Hom.abelianPushforwardAlong f).obj F) ≫
      (sheafCompose Y'.smallEtaleTopology properBaseChangeForget).map
        ((Hom.underivedBaseChange f g f' g' h_cart).app F)) := by
    rw [properBaseChangeForgetPullback_underivedBaseChange]
    exact IsIso.comp_isIso'
      (proper_baseChange_isIso f g f' g' h_cart
        ((sheafCompose X.smallEtaleTopology properBaseChangeForget).obj F))
      (Functor.map_isIso _ (properBaseChangeForgetPullback g' F))
  have hmap := IsIso.of_isIso_comp_left
    (properBaseChangeForgetPullback g ((Hom.abelianPushforwardAlong f).obj F))
    ((sheafCompose Y'.smallEtaleTopology properBaseChangeForget).map
      ((Hom.underivedBaseChange f g f' g' h_cart).app F))
  letI : properBaseChangeForget.{u}.ReflectsIsomorphisms := by
    dsimp [properBaseChangeForget]
    infer_instance
  exact (isIso_iff_of_reflects_iso _
    (sheafCompose Y'.smallEtaleTopology properBaseChangeForget)).mp hmap


/-- The proper underived base-change isomorphism, with forward map the specified
abelian mate. Only the inverse of that particular morphism is selected. -/
def proper_underivedBaseChangeIso
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    (Hom.etaleAbelianSheafPullback g).obj ((Hom.abelianPushforwardAlong f).obj F) ≅
      (Hom.abelianPushforwardAlong f').obj ((Hom.etaleAbelianSheafPullback g').obj F) :=
  @asIso _ _ _ _ ((Hom.underivedBaseChange f g f' g' h_cart).app F)
    (proper_underivedBaseChange_isIso f g f' g' h_cart F)

/-- The proper isomorphism preserves the specified forward mate. -/
@[simp]
theorem proper_underivedBaseChangeIso_hom
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    (proper_underivedBaseChangeIso f g f' g' h_cart F).hom =
      (Hom.underivedBaseChange f g f' g' h_cart).app F := rfl

end

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Hom

variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    ((smallEtalePullback h).sheafPushforwardContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]

/-- For a proper morphism of schemes, the canonical étale base-change comparison
is an isomorphism in every cohomological degree for every cartesian square and
every locally torsion abelian étale sheaf. -/
@[stacks 095T]
theorem cohomologyCommutesWithBaseChange_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    CohomologyCommutesWithBaseChange f := sorry

end AlgebraicGeometry.Scheme.Hom
