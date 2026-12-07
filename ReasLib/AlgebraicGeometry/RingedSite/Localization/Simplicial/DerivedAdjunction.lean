module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Module

/-!
# Derived module adjunction for simplicial augmentations
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily (overSiteDiagram overSiteTotalTopology totalForget)

variable {X : RingedSite.{u, v, w}}

section Simplicial

variable (L : SimplicialObject (FormalCoproduct.{ι} X.carrier))
variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology L) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram L))ᵒᵖ ⥤ Type w,
    (totalForget L).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology L).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

universe u₀ v₀ u₁ v₁

set_option backward.isDefEq.respectTransparency false in
/-- The actual module-pushforward equivalence under a change of site model. -/
private def moduleReindexEquivalence
    {C : Type u₀} [Category.{v₀} C] {D : Type u₁} [Category.{v₁} D]
    (J : GrothendieckTopology C) (e : C ≌ D) (R : Sheaf J RingCat.{w}) :
    SheafOfModules.{w} R ≌ SheafOfModules.{w}
      ((e.inverse.sheafPushforwardContinuous RingCat.{w}
        (e.inverse.inducedTopology J) J).obj R) := by
  let J₀ := e.inverse.inducedTopology J
  letI : e.symm.functor.IsContinuous J₀ J :=
    inferInstanceAs (e.inverse.IsContinuous J₀ J)
  letI : e.functor.IsDenseSubsite J J₀ := by
    dsimp only [J₀]
    infer_instance
  letI : e.functor.IsCoverDense J₀ :=
    Functor.IsDenseSubsite.isCoverDense J J₀ e.functor
  letI : e.functor.IsLocallyFull J₀ :=
    Functor.IsDenseSubsite.isLocallyFull J J₀ e.functor
  letI : e.functor.IsLocallyFaithful J₀ :=
    Functor.IsDenseSubsite.isLocallyFaithful J J₀ e.functor
  letI hcont : e.functor.IsContinuous J J₀ :=
    Functor.IsCoverDense.isContinuous J J₀ e.functor
      (Functor.IsDenseSubsite.coverPreserving J J₀ e.functor)
  letI : e.symm.inverse.IsContinuous J J₀ := hcont
  let R₀ := (e.inverse.sheafPushforwardContinuous RingCat.{w} J₀ J).obj R
  let ψ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J J₀).obj R₀ :=
    ((e.sheafCongr J J₀ RingCat.{w}).unitIso.app R).hom
  refine SheafOfModules.pushforwardPushforwardEquivalence
    (J := J₀) (K := J) (S := R₀) (R := R) e.symm (𝟙 R₀) ψ ?_ ?_
  · ext U : 2
    change R.obj.map (e.unitIso.inv.app U.unop).op =
      R.obj.map (e.unitIso.inv.app U.unop).op ≫ 𝟙 _
    rw [Category.comp_id]
  · ext U : 2
    change 𝟙 _ ≫ R.obj.map (e.unitInv.app (e.inverse.obj U.unop)).op ≫
      R.obj.map (e.inverse.map (e.counitInv.app U.unop)).op = 𝟙 _
    rw [Category.id_comp, ← R.obj.map_comp]
    change R.obj.map
      (e.inverse.map (e.counitInv.app U.unop) ≫
        e.unitInv.app (e.inverse.obj U.unop)).op = 𝟙 _
    exact (congrArg (fun f ↦ R.obj.map f.op)
      (e.inverse_counitInv_comp U.unop)).trans (R.obj.map_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The total site's module category has the coefficient-universe Grothendieck
structure used by the K-injective pushforward owner. Transport along the
canonical small site model uses only the original `UnivLE` bound. -/
theorem totalModules_isGrothendieckAbelian :
    IsGrothendieckAbelian.{w} (ModuleCat.{w} (site L)) := by
  let C := (site L).carrier
  let J := (site L).siteTopology
  let R := (site L).structureSheaf
  letI : Small.{w} C :=
    @Small.trans_univLE.{max ι u v, w, max ι u v} C inferInstance inferInstance
  letI : LocallySmall.{w} C :=
    ⟨fun U V ↦ @Small.trans_univLE.{max ι u v, w, max ι u v} (U ⟶ V)
      inferInstance inferInstance⟩
  letI : EssentiallySmall.{w} C := inferInstance
  let e := equivSmallModel.{w} C
  let J₀ := e.inverse.inducedTopology J
  let R₀ := (e.inverse.sheafPushforwardContinuous RingCat.{w} J₀ J).obj R
  letI : IsGrothendieckAbelian.{w} (SheafOfModules.{w} R₀) :=
    SheafOfModules.isGrothendieckAbelian R₀
  exact IsGrothendieckAbelian.of_equivalence (moduleReindexEquivalence J e R).symm

/-- Module pullback along a simplicial augmentation admits an unbounded total left
derived functor. -/
theorem toAmbient_hasModulePullbackDerived :
    ToposHom.HasModulePullbackDerived (toAmbient L) := by
  letI : PreservesFiniteLimits (toAmbient L).modulePullback :=
    (toAmbient_modulePullback_exact L).1
  letI : PreservesFiniteColimits (toAmbient L).modulePullback :=
    (toAmbient_modulePullback_exact L).2
  exact ToposHom.DerivedAdjunctionExistence.exactPullback_hasDerived (toAmbient L)

/-- Module pushforward along a simplicial augmentation admits an unbounded total right
derived functor. -/
theorem toAmbient_hasModulePushforwardDerived :
    ToposHom.HasModulePushforwardDerived (toAmbient L) := by
  letI := totalModules_isGrothendieckAbelian L
  exact ToposHom.modulePushforwardToDerived.hasRightDerived (toAmbient L)

/-- The module pullback and pushforward of a simplicial augmentation form an
absolute-derived adjoint pair. -/
theorem toAmbient_hasModuleDerivedAdjunction
    [ToposHom.HasModulePullbackDerived (toAmbient L)]
    [ToposHom.HasModulePushforwardDerived (toAmbient L)] :
    ToposHom.HasModuleDerivedAdjunction (toAmbient L) := by
  letI := totalModules_isGrothendieckAbelian L
  letI : PreservesFiniteLimits (toAmbient L).modulePullback :=
    (toAmbient_modulePullback_exact L).1
  letI : PreservesFiniteColimits (toAmbient L).modulePullback :=
    (toAmbient_modulePullback_exact L).2
  exact ToposHom.DerivedAdjunctionExistence.exactPullback_hasPair (toAmbient L)

/-- The unbounded derived inverse image along a simplicial augmentation. -/
def derivedPullback : Hom.ModuleDerived.{w} X ⥤ Hom.ModuleDerived.{w} (site L) :=
  @ToposHom.modulePullbackDerived _ _ inferInstance inferInstance (toAmbient L)
    inferInstance inferInstance inferInstance (toAmbient_hasModulePullbackDerived L)

/-- The unbounded derived direct image along a simplicial augmentation. -/
def derivedPushforward : Hom.ModuleDerived.{w} (site L) ⥤ Hom.ModuleDerived.{w} X :=
  @ToposHom.modulePushforwardDerived _ _ inferInstance inferInstance (toAmbient L)
    inferInstance inferInstance (toAmbient_hasModulePushforwardDerived L)

/-- The canonical derived inverse-image–direct-image adjunction of a simplicial
augmentation. -/
def derivedAdjunction : derivedPullback L ⊣ derivedPushforward L :=
  @ToposHom.moduleDerivedAdjunction _ _ inferInstance inferInstance (toAmbient L)
    inferInstance inferInstance inferInstance
    (toAmbient_hasModulePullbackDerived L) (toAmbient_hasModulePushforwardDerived L)
    (@toAmbient_hasModuleDerivedAdjunction _ L inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (toAmbient_hasModulePullbackDerived L) (toAmbient_hasModulePushforwardDerived L))

/-- The functor on homotopy categories induced by module direct image along a
simplicial augmentation. -/
def modulePushforwardHomotopy : Hom.ModuleHomotopy.{w} (site L) ⥤ Hom.ModuleHomotopy.{w} X :=
  @Functor.mapHomotopyCategory _ _ _ _ _ _ _ (toAmbient L).modulePushforward
    (ToposHom.modulePushforward_additive (toAmbient L)) (ComplexShape.up ℤ)

end Simplicial

variable (K : HypercoveringOf.Terminal.{ι} X.siteTopology)
variable [UnivLE.{max ι u v, w}] [UnivLE.{max u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ ⥤ Type w,
    (totalForget K.simplicial).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology K.simplicial).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

/-- The canonical unit of derived module pullback and pushforward along a terminal
hypercovering augmentation. -/
def derivedUnit :
    𝟭 (Hom.ModuleDerived.{w} X) ⟶
      derivedPullback K.simplicial ⋙ derivedPushforward K.simplicial :=
  (derivedAdjunction K.simplicial).unit

end RingedSite.Localization.AtSimplicialSR
