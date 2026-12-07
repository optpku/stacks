module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import stacks_project.Chap06.Lemma_6_24_2
import StacksCheckRecall

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Presheaf TopCat TopCat.Presheaf

noncomputable section

universe u

section

/- The site-generic module adjunction is the reusable mathlib owner, including for modules over
possibly noncommutative ring presheaves and for changes of sites. -/
recall PresheafOfModules.pullbackPushforwardAdjunction

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (𝒪 : Y.Presheaf CommRingCat.{u})
variable (𝒢 : PMod(ringPresheafOfComm 𝒪))
variable (ℱ : PMod(ringPresheafOfComm ((pullback CommRingCat f).obj 𝒪)))

/- Lemma 6.24.3: under the Stacks convention that rings are commutative with `1`, inverse image of
presheaves of modules along `f` is left adjoint to direct image. -/
@[stacks 008U "adjunction between inverse and direct image of presheaves of modules"]
#check
  ((PresheafOfModules.pullbackPushforwardAdjunction
      (commRingPresheafPullbackUnit f 𝒪)).homEquiv 𝒢 ℱ :
    ((PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪)).obj 𝒢 ⟶ ℱ) ≃
      (𝒢 ⟶ (PresheafOfModules.pushforward
        (commRingPresheafPullbackUnit f 𝒪)).obj ℱ))

/-- Under the canonical comparison of 008T, the module Hom correspondence is the ordinary
additive-presheaf Hom correspondence. Thus 008U concerns the concrete inverse image, with
restriction of scalars along `i_𝒪`, rather than an unrelated abstract left adjoint. -/
@[stacks 008U "compatibility with the additive-presheaf Hom correspondence"]
theorem TopCat.Presheaf.modulePullbackHomEquiv_toPresheaf
    (ψ : (PresheafOfModules.pullback (commRingPresheafPullbackUnit f 𝒪)).obj 𝒢 ⟶ ℱ) :
    (pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv 𝒢.presheaf ℱ.presheaf
      ((modulePullbackToPresheafComparison f 𝒪).app 𝒢 ≫
        (PresheafOfModules.toPresheaf _).map ψ) =
      (PresheafOfModules.toPresheaf _).map
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (commRingPresheafPullbackUnit f 𝒪)).homEquiv 𝒢 ℱ ψ) := by
  rw [Adjunction.homEquiv_naturality_right,
    modulePullbackToPresheafComparison_unit, Adjunction.homEquiv_unit,
    Functor.map_comp]
  rfl

end
