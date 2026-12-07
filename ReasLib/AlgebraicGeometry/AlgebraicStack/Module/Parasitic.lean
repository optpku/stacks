module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Parasitic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent

/-!
# Parasitic modules and restriction to smooth or flat objects

Parasitic vanishing is characterized by zero module pullback to the
lisse-étale or flat-fppf site. In the étale case, flat base change is required.
The supplied coefficient model changes only coefficient universes. Zero objects and the flat-object
vanishing condition are preserved and reflected by the explicit lift.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.FiberedCategoryOver.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace SmallCoefficients

section ZeroTransport

universe v w

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}

/-- A module sheaf is zero exactly when each of its actual section types is
subsingleton. This also applies when the site is larger than the coefficients. -/
theorem module_isZero_iff_sections {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{w} R) :
    IsZero M ↔ ∀ V, Subsingleton (M.val.obj V) := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h V
    refine ⟨fun x y => ?_⟩
    have hx := congrArg (fun f : M ⟶ M => f.val.app V x) h
    have hy := congrArg (fun f : M ⟶ M => f.val.app V y) h
    change x = 0 at hx
    change y = 0 at hy
    exact hx.trans hy.symm
  · intro h
    ext V x
    exact (h V).elim _ _

/-- Zero module sheaves can be compared through their underlying type sheaves,
including when the coefficient rings differ. -/
theorem module_isZero_iff_of_carrierIso
    {R T : Sheaf J RingCat.{w}}
    [J.HasSheafCompose (forget RingCat.{w})]
    (M : SheafOfModules.{w} R) (N : SheafOfModules.{w} T)
    (e : (Sheaf.InternalModule.ToInternal.underlying R).obj M ≅
      (Sheaf.InternalModule.ToInternal.underlying T).obj N) :
    IsZero M ↔ IsZero N := by
  rw [module_isZero_iff_sections, module_isZero_iff_sections]
  apply forall_congr'
  intro V
  exact (Iso.toEquiv ((sheafToPresheaf J (Type w)).mapIso e |>.app V)).subsingleton_congr

end ZeroTransport

/-- Lifting the actual module carriers preserves and reflects zero objects. -/
theorem moduleLift_isZero_iff {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    (M : SheafOfModules.{u} R) :
    IsZero (SheafOfModules.UniverseLift.obj R M) ↔ IsZero M := by
  rw [module_isZero_iff_sections, module_isZero_iff_sections]
  apply forall_congr'
  intro V
  exact (Equiv.ulift : ULift.{u + 1} (M.val.obj V) ≃ M.val.obj V).subsingleton_congr

variable (X : GroupoidsOver S) [AlgebraicStack X]

/-- The original parasitic condition is unchanged by lifting all fppf module
sections. The right side is the same flat-object vanishing condition in the model. -/
theorem isParasitic_iff_fppfLift (F : SheafOfModules.{u} (structureSheaf X)) :
    IsParasitic F.val ↔
      ∀ {U : Over S} (x : X.p.Fiber U),
        AlgebraicStack.Flat (YonedaSlice.representative x) →
          IsZero ((SheafOfModules.UniverseLift.obj (structureSheaf X) F).val.obj
            (Opposite.op (CategoryTheory.Functor.Fiber.fiberInclusion.obj x))) := by
  constructor
  · intro h U x hx
    rw [ModuleCat.isZero_iff_subsingleton]
    have hs := ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx)
    change Subsingleton (F.val.obj _) at hs
    change Subsingleton (ULift.{u + 1} (F.val.obj _))
    exact (Equiv.ulift : ULift.{u + 1} (F.val.obj _) ≃ F.val.obj _).subsingleton_congr.mpr hs
  · intro h
    constructor
    intro U x hx
    rw [ModuleCat.isZero_iff_subsingleton]
    have hs := ModuleCat.subsingleton_of_isZero (h x hx)
    exact (Equiv.ulift : ULift.{u + 1} (F.val.obj _) ≃ F.val.obj _).subsingleton_congr.mp hs

/-- The same transport for étale modules retains the original flat-object
condition; restriction of scalars does not change their carriers. -/
theorem isParasitic_iff_etaleLift (F : etaleModules X) :
    IsParasitic (etaleModulePresheaf F) ↔
      ∀ {U : Over S} (x : X.p.Fiber U),
        AlgebraicStack.Flat (YonedaSlice.representative x) →
          IsZero ((SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F).val.obj
            (Opposite.op (CategoryTheory.Functor.Fiber.fiberInclusion.obj x))) := by
  constructor
  · intro h U x hx
    rw [ModuleCat.isZero_iff_subsingleton]
    have hs := ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx)
    change Subsingleton (F.val.obj _) at hs
    change Subsingleton (ULift.{u + 1} (F.val.obj _))
    exact (Equiv.ulift : ULift.{u + 1} (F.val.obj _) ≃ F.val.obj _).subsingleton_congr.mpr hs
  · intro h
    constructor
    intro U x hx
    rw [ModuleCat.isZero_iff_subsingleton]
    have hs := ModuleCat.subsingleton_of_isZero (h x hx)
    exact (Equiv.ulift : ULift.{u + 1} (F.val.obj _) ≃ F.val.obj _).subsingleton_congr.mp hs

/-- The canonical underlying-sheaf inverse-image comparison identifies zero
pullback in the lifted model with zero original lisse-étale restriction. -/
theorem lisseEtaleModulePullback_isZero_iff_restriction (F : etaleModules X) :
    IsZero ((lisseEtaleModulePullback X).obj
      (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)) ↔
      IsZero ((lisseEtaleModuleRestriction X).obj F) := by
  let M := SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F
  let N := (lisseEtaleModuleRestriction X).obj F
  let e := ((lisseEtaleRingedToposHom X).toTopos.moduleInverseImageForgetIso
    (etaleRingedSite X).structureSheaf).app M ≪≫
    (lisseEtaleInverseImageIso X).app
      ((Sheaf.InternalModule.ToInternal.underlying (etaleRingedSite X).structureSheaf).obj M)
  exact (module_isZero_iff_of_carrierIso ((lisseEtaleModulePullback X).obj M)
    (SheafOfModules.UniverseLift.obj (lisseEtaleStructureSheaf X) N) e).trans
      (moduleLift_isZero_iff _ N)

/-- The flat-fppf comparison uses the specified inverse structure map and the
canonical underlying-sheaf comparison, with no chosen module isomorphism. -/
theorem flatFppfModulePullback_isZero_iff_restriction
    (F : SheafOfModules.{u} (structureSheaf X)) :
    IsZero ((flatFppfModulePullback X).obj
      (SheafOfModules.UniverseLift.obj (structureSheaf X) F)) ↔
      IsZero ((flatFppfModuleRestriction X).obj F) := by
  let M := SheafOfModules.UniverseLift.obj (structureSheaf X) F
  let N := (flatFppfModuleRestriction X).obj F
  let e := ((flatFppfRingedToposHom X).toTopos.moduleInverseImageForgetIso
    (fppfRingedSite X).structureSheaf).app M ≪≫
    (flatFppfInverseImageIso X).app
      ((Sheaf.InternalModule.ToInternal.underlying (fppfRingedSite X).structureSheaf).obj M)
  exact (module_isZero_iff_of_carrierIso ((flatFppfModulePullback X).obj M)
    (SheafOfModules.UniverseLift.obj (flatFppfStructureSheaf X) N) e).trans
      (moduleLift_isZero_iff _ N)

end SmallCoefficients

/-- An étale module with flat base change is parasitic if and only if its
lisse-étale module pullback is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem isParasitic_iff_lisseEtaleModulePullback_isZero
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F] :
    IsParasitic (etaleModulePresheaf F) ↔
      IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)) :=
  sorry

/-- An fppf module is parasitic if and only if its flat-fppf module pullback
is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem isParasitic_iff_flatFppfModulePullback_isZero
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)) :
    IsParasitic F.val ↔
      IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)) :=
  sorry

/-- The lisse-étale module pullback of a parasitic étale module with flat
base change is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem lisseEtaleModulePullback_isZero_of_isParasitic
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F] :
    IsParasitic (etaleModulePresheaf F) →
      IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)) :=
  (isParasitic_iff_lisseEtaleModulePullback_isZero X F).mp

/-- An étale module with flat base change is parasitic if its lisse-étale
module pullback is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem isParasitic_of_lisseEtaleModulePullback_isZero
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F] :
    IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)) →
      IsParasitic (etaleModulePresheaf F) :=
  (isParasitic_iff_lisseEtaleModulePullback_isZero X F).mpr

/-- The flat-fppf module pullback of a parasitic fppf module is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem flatFppfModulePullback_isZero_of_isParasitic
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)) :
    IsParasitic F.val →
      IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)) :=
  (isParasitic_iff_flatFppfModulePullback_isZero X F).mp

/-- An fppf module is parasitic if its flat-fppf module pullback is zero.
The module stays in its original universe; its pullback is computed in the
canonical lifted coefficient model on the same geometric sites. -/
theorem isParasitic_of_flatFppfModulePullback_isZero
    (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)) :
    IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)) →
      IsParasitic F.val :=
  (isParasitic_iff_flatFppfModulePullback_isZero X F).mpr

end AlgebraicGeometry.AlgebraicStack
