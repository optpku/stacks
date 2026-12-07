module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Gluing
public import ReasLib.AlgebraicGeometry.RingedSite.FiberwiseSerre

/-!
# Unbounded gluing of locally given derived modules

Local derived modules with cohomology in a fiberwise weak Serre family glue
uniquely when negative self-Exts vanish and their indexing category covers an
auxiliary site whose functor preserves equalizers and pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom RingedSite.Localization
open RingedSite.ModuleDerived
open scoped SemiRepresentableFamily

noncomputable section

universe ιfam wι u v w uB vB u' v'

namespace RingedSite.ModuleDerived.LocallyGiven

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The usual flatness-to-left-exactness implication with independent site universes.
Mathlib's automatic instance is stated for small categories in one universe. -/
private theorem sheafPullback_preservesFiniteLimits_of_representablyFlat
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (J : GrothendieckTopology C) (J' : GrothendieckTopology C')
    (F : C' ⥤ C) [F.IsContinuous J' J] [RepresentablyFlat F] :
    PreservesFiniteLimits (F.sheafPullback (Type (max u v u' v')) J' J) := by
  letI : PreservesFiniteLimits
      (F.op.lan : (C'ᵒᵖ ⥤ Type (max u v u' v')) ⥤ Cᵒᵖ ⥤ Type (max u v u' v')) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max u v u' v'}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation
      (F.op.lan : (C'ᵒᵖ ⥤ Type (max u v u' v')) ⥤ Cᵒᵖ ⥤ Type (max u v u' v')) I
    intro Y
    letI : IsFiltered (CostructuredArrow F.op Y) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop Y))
    let e : F.op.lan ⋙ (evaluation Cᵒᵖ (Type (max u v u' v'))).obj Y ≅
        (Functor.whiskeringLeft _ _ (Type (max u v u' v'))).obj
          (CostructuredArrow.proj F.op Y) ⋙ colim :=
      NatIso.ofComponents (fun G =>
        IsColimit.coconePointUniqueUpToIso
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.op G Y)
          (colimit.isColimit _)) (fun {G₁ G₂} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.op G₁ Y).hom_ext
        intro T
        have h₁ := fun (G : C'ᵒᵖ ⥤ Type (max u v u' v')) =>
          IsColimit.comp_coconePointUniqueUpToIso_hom
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.op G Y)
          (colimit.isColimit _) T
        have h₂ := congr_app (F.op.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)
    exact preservesLimitsOfShape_of_natIso e.symm
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits
    F (Type (max u v u' v')) J' J


variable {X : RingedSite.{u, v, w}}
variable {B : Type uB} [Category.{vB} B]
variable [UnivLE.{max u v, w}]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ U : X, (X.siteTopology.over U).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ {U V : X} (f : V ⟶ U),
    (SheafOfModules.restrictScalars.{w} (relocalization X f).structureMap).IsRightAdjoint]

/-- A locally given datum has cohomology in a fiberwise weak Serre family when
each `E_U` has cohomology in `A.property` at `u(U)`. -/
def obj_mem_cohomologyIn (D : LocallyGiven.{u, v, w, w, uB, vB} X B)
    (A : FiberwiseSerre.{wι, u, v, w} X) : Prop :=
  ∀ (U : B) (n : ℤ),
    A.property (D.u.obj U) ((DerivedCategory.homologyFunctor _ n).obj (D.obj U))

/-- Unfolding of cohomology-in membership for a locally given datum. -/
theorem obj_mem_cohomologyIn_iff (D : LocallyGiven.{u, v, w, w, uB, vB} X B)
    (A : FiberwiseSerre.{wι, u, v, w} X) :
    obj_mem_cohomologyIn D A ↔
      ∀ (U : B) (n : ℤ),
        A.property (D.u.obj U) ((DerivedCategory.homologyFunctor _ n).obj (D.obj U)) :=
  sorry

end RingedSite.ModuleDerived.LocallyGiven

namespace RingedSite.ModuleDerived.LocallyGiven

variable {X : RingedSite.{u, v, w}}
variable [h_eqX : HasEqualizers X.carrier] [h_pbX : HasPullbacks X.carrier]
variable {B : Type uB} [Category.{vB} B]
variable [h_univLE : UnivLE.{max u v, w}]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ U : X, (X.siteTopology.over U).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ {U V : X} (f : V ⟶ U),
    (SheafOfModules.restrictScalars.{w} (relocalization X f).structureMap).IsRightAdjoint]
variable (D : LocallyGiven.{u, v, w, w, uB, vB} X B)
variable {C' : Type u'} [Category.{v'} C']
variable [h_eqC : HasEqualizers C'] [h_pbC : HasPullbacks C']
variable (J' : GrothendieckTopology C') (u' : C' ⥤ X)
-- Stacks uses continuity and exactness of sheaf pullback, rather than
-- representable flatness of the underlying functor. Use the universe in the
-- definition of `Functor.IsContinuous`, large enough for both sites.
variable [h_cont : u'.IsContinuous J' X.siteTopology]
variable [h_leftExact : PreservesFiniteLimits
    (u'.sheafPullback (Type (max u v u' v')) J' X.siteTopology)]
variable [h_eqPres : PreservesLimitsOfShape WalkingParallelPair u']
variable [h_pbPres : PreservesLimitsOfShape WalkingCospan u']
variable (ι : B ⥤ C') [h_full : ι.Full] [h_faithful : ι.Faithful]
variable (A : FiberwiseSerre.{wι, u, v, w} X)
include h_eqX h_pbX h_eqC h_pbC h_cont h_leftExact h_eqPres h_pbPres h_full h_faithful

/-- Locally given derived modules with vanishing negative self-Exts and
cohomology in a fiberwise weak Serre family admit a global solution when their
indexing category embeds fully faithfully as a covering basis in an auxiliary
site whose functor is continuous, has left exact sheaf pullback, and preserves
equalizers and pullbacks, with both sites admitting these limits. -/
@[stacks 0DCC]
theorem exists_solution_of_cohomologyIn_of_exact_sheafPullback
    (h_restrict : D.u = ι ⋙ u')
    (h_cover : ∀ W : C', ∃ 𝒰 : FormalCoproduct.{ιfam} (Over W),
      𝒰.IsBasisCovering J'.toPrecoverage (Set.range ι.obj))
    (h_neg : negativeSelfExt h_univLE D)
    (h_mem : obj_mem_cohomologyIn D A) :
    Nonempty (Solution D) :=
  sorry

/-- Any two solutions of locally given derived modules with vanishing negative
self-Exts and cohomology in a fiberwise weak Serre family admit a unique
compatible isomorphism when the indexing category embeds fully faithfully as a
covering basis in an auxiliary site whose functor is continuous, has left exact
sheaf pullback, and preserves equalizers and pullbacks, with both sites admitting
these limits. -/
@[stacks 0DCC]
theorem unique_hom_solution_of_cohomologyIn_of_exact_sheafPullback
    (h_restrict : D.u = ι ⋙ u')
    (h_cover : ∀ W : C', ∃ 𝒰 : FormalCoproduct.{ιfam} (Over W),
      𝒰.IsBasisCovering J'.toPrecoverage (Set.range ι.obj))
    (h_neg : negativeSelfExt h_univLE D)
    (h_mem : obj_mem_cohomologyIn D A)
    (S S' : Solution D) :
    ∃ e : S.obj ≅ S'.obj,
      Solution.IsCompatibleIso S S' e ∧
        ∀ e' : S.obj ≅ S'.obj, Solution.IsCompatibleIso S S' e' → e'.hom = e.hom :=
  sorry

end RingedSite.ModuleDerived.LocallyGiven

namespace RingedSite.ModuleDerived.LocallyGiven

variable {X : RingedSite.{u, v, w}}
variable [h_eqX : HasEqualizers X.carrier] [h_pbX : HasPullbacks X.carrier]
variable {B : Type uB} [Category.{vB} B]
variable [h_univLE : UnivLE.{max u v, w}]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ U : X, (X.siteTopology.over U).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ {U V : X} (f : V ⟶ U),
    (SheafOfModules.restrictScalars.{w} (relocalization X f).structureMap).IsRightAdjoint]
variable (D : LocallyGiven.{u, v, w, w, uB, vB} X B)
variable {C' : Type u'} [Category.{v'} C']
variable [h_eqC : HasEqualizers C'] [h_pbC : HasPullbacks C']
variable (J' : GrothendieckTopology C') (u' : C' ⥤ X)
variable [h_sites : IsMorphismOfSites J' X.siteTopology u']
variable [h_eqPres : PreservesLimitsOfShape WalkingParallelPair u']
variable [h_pbPres : PreservesLimitsOfShape WalkingCospan u']
variable (ι : B ⥤ C') [h_full : ι.Full] [h_faithful : ι.Faithful]
variable (A : FiberwiseSerre.{wι, u, v, w} X)
include h_eqX h_pbX h_eqC h_pbC h_sites h_eqPres h_pbPres h_full h_faithful

/-- Compatibility specialization of
`exists_solution_of_cohomologyIn_of_exact_sheafPullback` to the Stacks
site-morphism interface. -/
@[stacks 0DCC]
theorem exists_solution_of_cohomologyIn
    (h_restrict : D.u = ι ⋙ u')
    (h_cover : ∀ W : C', ∃ 𝒰 : FormalCoproduct.{ιfam} (Over W),
      𝒰.IsBasisCovering J'.toPrecoverage (Set.range ι.obj))
    (h_neg : negativeSelfExt h_univLE D)
    (h_mem : obj_mem_cohomologyIn D A) :
    Nonempty (Solution D) := by
  letI : u'.IsContinuous J' X.siteTopology := h_sites.toIsContinuous
  letI := h_sites.preservesFiniteLimits_sheafPullback
  exact exists_solution_of_cohomologyIn_of_exact_sheafPullback
    D J' u' ι A h_restrict h_cover h_neg h_mem

/-- Compatibility specialization of
`unique_hom_solution_of_cohomologyIn_of_exact_sheafPullback` to the Stacks
site-morphism interface. -/
@[stacks 0DCC]
theorem unique_hom_solution_of_cohomologyIn
    (h_restrict : D.u = ι ⋙ u')
    (h_cover : ∀ W : C', ∃ 𝒰 : FormalCoproduct.{ιfam} (Over W),
      𝒰.IsBasisCovering J'.toPrecoverage (Set.range ι.obj))
    (h_neg : negativeSelfExt h_univLE D)
    (h_mem : obj_mem_cohomologyIn D A)
    (S S' : Solution D) :
    ∃ e : S.obj ≅ S'.obj,
      Solution.IsCompatibleIso S S' e ∧
        ∀ e' : S.obj ≅ S'.obj, Solution.IsCompatibleIso S S' e' → e'.hom = e.hom := by
  letI : u'.IsContinuous J' X.siteTopology := h_sites.toIsContinuous
  letI := h_sites.preservesFiniteLimits_sheafPullback
  exact unique_hom_solution_of_cohomologyIn_of_exact_sheafPullback
    D J' u' ι A h_restrict h_cover h_neg h_mem S S'

end RingedSite.ModuleDerived.LocallyGiven
