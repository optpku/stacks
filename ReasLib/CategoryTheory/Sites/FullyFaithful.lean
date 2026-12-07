module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fully faithful functors of sites

This file owns the unit and counit isomorphisms on sheaf categories induced by
a fully faithful functor that is both continuous and cocontinuous.  The
bundled statements accept local full-faithfulness evidence directly; companion
instances serve ordinary typeclass-driven applications.
-/

@[expose] public section

open CategoryTheory

universe w vC vD uC uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (u : C ⥤ D)
variable {A : Type w} [Category A]

namespace FullyFaithful

/-- A fully faithful continuous and cocontinuous functor of sites induces an
invertible unit for the continuous sheaf adjunction. -/
@[stacks 077I "(1)"]
theorem sheafAdjunctionContinuous_unit_app_isIso
    (hu : u.FullyFaithful)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    (F : Sheaf J A) [u.op.HasPointwiseLeftKanExtension F.obj]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P] :
    IsIso ((u.sheafAdjunctionContinuous A J K).unit.app F) := sorry

/-- A fully faithful continuous and cocontinuous functor of sites induces an
invertible counit for the cocontinuous sheaf adjunction. -/
@[stacks 077I "(2)"]
theorem sheafAdjunctionCocontinuous_counit_app_isIso
    (hu : u.FullyFaithful)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
    (F : Sheaf J A) :
    IsIso ((u.sheafAdjunctionCocontinuous A J K).counit.app F) := sorry

/-- A fully faithful continuous and cocontinuous functor of sites has an
invertible unit for its continuous sheaf adjunction.  This bundled form is
suited to applications where full faithfulness is available as local evidence
rather than as ambient instances. -/
theorem sheafAdjunctionContinuous_unit_isIso
    (hu : u.FullyFaithful)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P] :
    IsIso (u.sheafAdjunctionContinuous A J K).unit := sorry

/-- Sheaf pullback along a fully faithful continuous and cocontinuous functor of sites induces a
bijection on morphisms between any two sheaves. -/
@[stacks 00XU "(2)"]
theorem sheafPullback_map_bijective
    (hu : u.FullyFaithful)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
    (X Y : Sheaf J A) :
    Function.Bijective (fun f : X ⟶ Y => (u.sheafPullback A J K).map f) := sorry

/-- A fully faithful continuous and cocontinuous functor of sites admits a sheaf extension up to
restriction along its continuous sheaf pushforward. -/
theorem exists_sheaf_extension
    (hu : u.FullyFaithful)
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
    (F : Sheaf J A) :
    ∃ F' : Sheaf K A,
      Nonempty ((u.sheafPushforwardContinuous A J K).obj F' ≅ F) := sorry

end FullyFaithful

/-- Sheaf pullback along a fully faithful continuous and cocontinuous functor of sites is full. -/
instance sheafPullback_full_of_fullyFaithful
    [u.Full] [u.Faithful]
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P] :
    (u.sheafPullback A J K).Full where
  map_surjective {X Y} :=
    (FullyFaithful.sheafPullback_map_bijective J K u (.ofFullyFaithful u) X Y).2

/-- Sheaf pullback along a fully faithful continuous and cocontinuous functor of sites is faithful. -/
instance sheafPullback_faithful_of_fullyFaithful
    [u.Full] [u.Faithful]
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P] :
    (u.sheafPullback A J K).Faithful where
  map_injective {X Y} :=
    (FullyFaithful.sheafPullback_map_bijective J K u (.ofFullyFaithful u) X Y).1

/-- For a fully faithful continuous and cocontinuous functor of sites, every component of the unit
of the continuous sheaf adjunction is an isomorphism. -/
instance sheafAdjunctionContinuous_unit_app_isIso_of_fullyFaithful
    [u.Full] [u.Faithful]
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
    (F : Sheaf J A) :
    IsIso ((u.sheafAdjunctionContinuous A J K).unit.app F) := sorry

/-- For a fully faithful continuous and cocontinuous functor of sites, every component of the
counit of the cocontinuous sheaf adjunction is an isomorphism. -/
instance sheafAdjunctionCocontinuous_counit_app_isIso_of_fullyFaithful
    [u.Full] [u.Faithful]
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P]
    (F : Sheaf J A) :
    IsIso ((u.sheafAdjunctionCocontinuous A J K).counit.app F) := sorry

/-- The unit of the continuous sheaf adjunction is invertible when the site
functor is fully faithful. -/
instance sheafAdjunctionContinuous_unit_isIso_of_fullyFaithful
    [u.Full] [u.Faithful]
    [u.IsContinuous J K] [u.IsCocontinuous J K]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension P] :
    IsIso (u.sheafAdjunctionContinuous A J K).unit := sorry

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open Opposite

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
variable [u.IsContinuous J K] [HasWeakSheafify K (Type w)]
variable [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For a cover-dense continuous site functor, injectivity of the counit on
sections suffices for its invertibility. The adjunction unit gives local
preimages on every image object; cover density then gives local surjectivity.
This criterion makes the two geometric obligations explicit and introduces
no chosen inverse as data. -/
theorem sheafAdjunctionContinuous_counit_isIso_of_isCoverDense
    [u.IsCoverDense K]
    (hinj : ∀ (F : Sheaf K (Type w)) (V : D),
      Function.Injective
        (((u.sheafAdjunctionContinuous (Type w) J K).counit.app F).hom.app (op V))) :
    IsIso (u.sheafAdjunctionContinuous (Type w) J K).counit := by
  haveI (F : Sheaf K (Type w)) :
      IsIso ((u.sheafAdjunctionContinuous (Type w) J K).counit.app F) := by
    apply (Sheaf.isLocallyBijective_iff_isIso _).mp
    constructor
    · apply Presheaf.isLocallyInjective_of_injective
      intro V
      exact hinj F V.unop
    · constructor
      intro V s
      apply K.superset_covering ?_ (u.is_cover_of_isCoverDense K V)
      rintro W f ⟨⟨U, a, b, h⟩⟩
      let t := (((u.sheafAdjunctionContinuous (Type w) J K).unit.app
        ((u.sheafPushforwardContinuous (Type w) J K).obj F)).hom.app (op U))
          (F.obj.map b.op s)
      refine ⟨((u.sheafPullback (Type w) J K).obj
        ((u.sheafPushforwardContinuous (Type w) J K).obj F)).obj.map a.op t, ?_⟩
      have ht : (((u.sheafAdjunctionContinuous (Type w) J K).counit.app F).hom.app
          (op (u.obj U))) t = F.obj.map b.op s := by
        have triangle := congrArg
          (fun g : (u.sheafPushforwardContinuous (Type w) J K).obj F ⟶
            (u.sheafPushforwardContinuous (Type w) J K).obj F =>
              g.hom.app (op U) (F.obj.map b.op s))
          ((u.sheafAdjunctionContinuous (Type w) J K).right_triangle_components F)
        exact triangle
      have hn : (((u.sheafAdjunctionContinuous (Type w) J K).counit.app F).hom.app
          (op W)) (((u.sheafPullback (Type w) J K).obj
            ((u.sheafPushforwardContinuous (Type w) J K).obj F)).obj.map a.op t) =
          F.obj.map a.op ((((u.sheafAdjunctionContinuous (Type w) J K).counit.app
            F).hom.app (op (u.obj U))) t) :=
        NatTrans.naturality_apply
          ((u.sheafAdjunctionContinuous (Type w) J K).counit.app F).hom a.op t
      change _ = F.obj.map f.op s
      rw [hn, ht, ← F.obj.map_comp_apply, ← op_comp, h]
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Functor
