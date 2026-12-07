module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Detecting isomorphisms on an open slice

The slice restriction is the canonical `SheafOfModules.overFunctor`. To detect an
isomorphism there, it suffices to check ambient additive stalks at points of the open.
The proof uses mathlib's gluing theorem for bijective stalk maps; it does not use a
module-stalk comparison or an admitted stalk-detection theorem.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

/-- A module-sheaf morphism with bijective components is an isomorphism. The component
inverses are taken only after proving their bijectivity. -/
theorem isIso_of_components_bijective
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ V, Function.Bijective (f.val.app V)) : IsIso f := by
  let e : M.val ≅ N.val := PresheafOfModules.isoMk
    (fun V ↦ (LinearEquiv.ofBijective (f.val.app V).hom (h V)).toModuleIso)
    (fun _ _ i ↦ f.val.naturality i)
  have he : e.hom = f.val := by
    ext V m
    rfl
  haveI : IsIso ((SheafOfModules.forget R).map f) :=
    show IsIso f.val from he ▸ e.isIso_hom
  exact isIso_of_reflects_iso f (SheafOfModules.forget R)

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}

/-- Ambient stalk bijectivity on `U` implies bijectivity of every component on its
slice. This is the gluing step, including uniqueness on overlaps. -/
theorem over_app_bijective_of_stalk_bijective
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : Opens X)
    (h : ∀ x ∈ U, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R.obj).map f.val)))
    (V : Over U) : Function.Bijective ((f.over U).val.app (op V)) := by
  exact TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    ((SheafOfModules.toSheaf R).map f) V.left (fun x hx ↦ h x (V.hom.le hx))

/-- Detect the actual restriction of a morphism on ambient stalks. No local-ring,
commutativity, or invertibility hypothesis is needed for this criterion. -/
theorem isIso_over_of_stalk_bijective
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : Opens X)
    (h : ∀ x ∈ U, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R.obj).map f.val))) : IsIso (f.over U) := by
  apply isIso_of_components_bijective
  intro V
  exact over_app_bijective_of_stalk_bijective f U h V.unop

end SheafOfModules.RingedSite
