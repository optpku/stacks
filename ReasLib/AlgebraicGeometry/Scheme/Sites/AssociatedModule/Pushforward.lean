module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Pullback

/-!
# Pushforward compatibility for associated modules

This module compares pushforward of quasi-coherent modules on schemes with
pushforward of their associated modules on standard sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.StandardTopology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable {S T : Scheme.{u}}

/-- For every standard big topology, big-site pushforward is not universally
compatible with qcqs scheme-theoretic pushforward. -/
theorem notBigPushforwardCompatible (τ : StandardTopology) :
    ¬ ∀ (S T : Scheme.{u}) (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f],
      IsIsomorphic
        (bigFunctor τ T ⋙
          (SheafOfModules.isQuasicoherent (bigStructureSheaf τ T)).ι ⋙
          (StandardTopology.Big.pullbackRingedHom τ f).modulePushforward)
        (Scheme.QCoh.pushforward f ⋙ bigFunctor τ S ⋙
          (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).ι) := sorry

/-- Along a qcqs scheme morphism, associated modules on a selected small
standard site commute with pushforward. -/
theorem smallPushforwardCompatible (σ : SmallStandardTopology)
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    IsIsomorphic
      (smallFunctor σ T ⋙ SmallStandardTopology.QCoh.pushforward σ f)
      (Scheme.QCoh.pushforward f ⋙ smallFunctor σ S) := sorry

/- The objectwise map below is the base-change map on sections.  Its naturality
is kept as a named proposition so that the map itself has no proof-valued data
hole and can be reused by the derived comparison layer. -/

noncomputable def smallPushforwardComparisonObjAppZariski
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (U : (SmallStandardTopology.zariski.site S)ᵒᵖ) :
    (((smallFunctor .zariski S).obj ((Scheme.QCoh.pushforward f).obj F)).obj).val.obj U ⟶
      (((SmallStandardTopology.QCoh.pushforward .zariski f).obj
        ((smallFunctor .zariski T).obj F)).obj).val.obj U := by
  let A := ((smallFunctor .zariski S).obj ((Scheme.QCoh.pushforward f).obj F)).obj
  let B := ((SmallStandardTopology.QCoh.pushforward .zariski f).obj
    ((smallFunctor .zariski T).obj F)).obj
  change A.val.obj U ⟶ B.val.obj U
  let V := (SmallStandardTopology.zariski.toOver S).obj U.unop
  let sq : IsPullback (Limits.pullback.snd V.hom f)
      (Limits.pullback.fst V.hom f) f V.hom :=
    (IsPullback.of_hasPullback V.hom f).flip
  dsimp [A, B, smallFunctor, SmallStandardTopology.QCoh.pushforward,
    SmallStandardTopology.QCoh.ambientPushforward, small, smallPresheaf]
  rw [Scheme.Modules.pullbackSectionsPresheaf_obj]
  change (V.left.toRingedSpace.moduleGlobalSectionsFunctor).obj
      ((Scheme.QCoh.pullback V.hom).obj ((Scheme.QCoh.pushforward f).obj F)).obj ⟶ _
  exact (V.left.toRingedSpace.moduleGlobalSectionsFunctor).map
    ((Scheme.QCoh.BaseChange.map sq.toCommSq).app F).hom

noncomputable def smallPushforwardComparisonObjAppEtale
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (U : (SmallStandardTopology.etale.site S)ᵒᵖ) :
    (((smallFunctor .etale S).obj ((Scheme.QCoh.pushforward f).obj F)).obj).val.obj U ⟶
      (((SmallStandardTopology.QCoh.pushforward .etale f).obj
        ((smallFunctor .etale T).obj F)).obj).val.obj U := by
  let A := ((smallFunctor .etale S).obj ((Scheme.QCoh.pushforward f).obj F)).obj
  let B := ((SmallStandardTopology.QCoh.pushforward .etale f).obj
    ((smallFunctor .etale T).obj F)).obj
  change A.val.obj U ⟶ B.val.obj U
  let V := (SmallStandardTopology.etale.toOver S).obj U.unop
  let sq : IsPullback (Limits.pullback.snd V.hom f)
      (Limits.pullback.fst V.hom f) f V.hom :=
    (IsPullback.of_hasPullback V.hom f).flip
  dsimp [A, B, smallFunctor, SmallStandardTopology.QCoh.pushforward,
    SmallStandardTopology.QCoh.ambientPushforward, small, smallPresheaf]
  rw [Scheme.Modules.pullbackSectionsPresheaf_obj]
  change (V.left.toRingedSpace.moduleGlobalSectionsFunctor).obj
      ((Scheme.QCoh.pullback V.hom).obj ((Scheme.QCoh.pushforward f).obj F)).obj ⟶ _
  exact (V.left.toRingedSpace.moduleGlobalSectionsFunctor).map
    ((Scheme.QCoh.BaseChange.map sq.toCommSq).app F).hom

noncomputable def smallPushforwardComparisonObjApp (σ : SmallStandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) (U : (σ.site S)ᵒᵖ) :
    (((smallFunctor σ S).obj ((Scheme.QCoh.pushforward f).obj F)).obj).val.obj U ⟶
      (((SmallStandardTopology.QCoh.pushforward σ f).obj
        ((smallFunctor σ T).obj F)).obj).val.obj U := by
  cases σ
  · exact smallPushforwardComparisonObjAppZariski f F U
  · exact smallPushforwardComparisonObjAppEtale f F U

theorem smallPushforwardComparisonObj_naturality (σ : SmallStandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) {U V : (σ.site S)ᵒᵖ} (g : U ⟶ V) :
    ((smallFunctor σ S).obj ((Scheme.QCoh.pushforward f).obj F)).obj.val.map g ≫
        (ModuleCat.restrictScalars
          ((smallStructureSheaf σ S).obj.map g).hom).map
          (smallPushforwardComparisonObjApp σ f F V) =
      smallPushforwardComparisonObjApp σ f F U ≫
        ((SmallStandardTopology.QCoh.pushforward σ f).obj
          ((smallFunctor σ T).obj F)).obj.val.map g := sorry

/-- The canonical layer comparison, oriented from the associated module of the
scheme-theoretic pushforward to the small-site pushforward. -/
noncomputable def smallPushforwardComparison (σ : SmallStandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) :
    (smallFunctor σ S).obj ((Scheme.QCoh.pushforward f).obj F) ⟶
      (SmallStandardTopology.QCoh.pushforward σ f).obj
        ((smallFunctor σ T).obj F) := by
  refine ⟨{ val := ?_ }⟩
  let app := fun U ↦ smallPushforwardComparisonObjApp σ f F U
  refine { app := app, naturality := ?_ }
  intro U V g
  exact smallPushforwardComparisonObj_naturality σ f F g

theorem smallPushforwardComparison_isIso (σ : SmallStandardTopology)
    {S T : Scheme.{u}} (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : Scheme.QCoh T) :
    IsIso (smallPushforwardComparison σ f F) := sorry

/-- Objectwise, small-site pushforward of an associated quasi-coherent module
is associated to the scheme-theoretic pushforward. -/
theorem smallPushforwardCompatibleObj (σ : SmallStandardTopology)
    (f : T ⟶ S) [QuasiCompact f] [QuasiSeparated f] (F : Scheme.QCoh T) :
    IsIsomorphic
      ((SmallStandardTopology.QCoh.pushforward σ f).obj ((smallFunctor σ T).obj F))
      ((smallFunctor σ S).obj ((Scheme.QCoh.pushforward f).obj F)) := sorry

end AlgebraicGeometry.Scheme.AssociatedModule
