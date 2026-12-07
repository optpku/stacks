module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homwise local surjectivity for heterogeneous cartesian functors

This file owns the site-local surjectivity condition on the minimally lifted Hom-presheaf maps of
a universe-polymorphic cartesian based functor. Fixed-universe fibred categories and structured
stack layers expose this property only through their underlying cartesian based functors.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

namespace CartesianBasedFunctor

namespace Homwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A heterogeneous cartesian functor is homwise locally surjective when each of its minimally
lifted canonical Hom-presheaf maps is locally surjective on the corresponding slice site. -/
@[stacks 06P2 "heterogeneous homwise local surjectivity"]
def IsLocallySurjective
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) : Prop :=
  ∀ {U : C} (x y : p₁.Fiber U),
    Presheaf.IsLocallySurjective (J.over U) (HomPresheaf.Chosen.map F x y)

/-- Homwise local surjectivity is the pointwise local surjectivity of the minimally lifted
canonical Hom-presheaf maps. -/
theorem isLocallySurjective_iff
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) :
    IsLocallySurjective J F ↔
      ∀ {U : C} (x y : p₁.Fiber U),
        Presheaf.IsLocallySurjective (J.over U) (HomPresheaf.Chosen.map F x y) := Iff.rfl

/-- Every minimally lifted canonical Hom-presheaf map of a homwise locally surjective cartesian
functor is locally surjective. -/
theorem IsLocallySurjective.homPresheafMap
    {J : GrothendieckTopology C} {F : CartesianBasedFunctor p₁ p₂}
    (hF : IsLocallySurjective J F) {U : C} (x y : p₁.Fiber U) :
    Presheaf.IsLocallySurjective (J.over U) (HomPresheaf.Chosen.map F x y) := hF x y

/-- The identity cartesian based functor is homwise locally surjective. -/
theorem IsLocallySurjective.id (J : GrothendieckTopology C) :
    IsLocallySurjective J (CartesianBasedFunctor.id p₁) := by
  intro U x y
  letI := HomPresheaf.Chosen.map.isIso_of_fiberwiseFullyFaithful
    (CartesianBasedFunctor.id p₁)
    (fun V => ⟨Functor.FullyFaithful.ofFullyFaithful (𝟭 (p₁.Fiber V))⟩) x y
  infer_instance

-- These local coherence proofs use the cartesian universal property directly, so the
-- local-surjectivity results do not depend on the upstream coherence proof debt.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem comparison_comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    (F : CartesianBasedFunctor p₁ p₂) (G : CartesianBasedFunctor p₂ p₃)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) (χ₃ : p₃.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    Reindex.mapIso (F.comp G) χ₁ χ₃ f x =
      Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x) ≪≫
        (G.fiberFunctor V).mapIso (Reindex.mapIso F χ₁ χ₂ f x) := by
  letI := Map.stronglyCartesianOfLift (F.comp G) f (χ₁.cartesianHom f x)
    (χ₁.reindexLift f x).isStronglyCartesian
  apply Iso.ext
  let ψ := (Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x) ≪≫
    (G.fiberFunctor V).mapIso (Reindex.mapIso F χ₁ χ₂ f x)).hom
  letI := ψ.2
  letI := (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).hom.2
  apply Functor.Fiber.hom_ext
  apply Functor.IsStronglyCartesian.ext p₃ f
    ((F.comp G).toFunctor.map (χ₁.cartesianHom f x)) (𝟙 V)
  change (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).hom.1 ≫ _ =
    ((Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x)).hom.1 ≫
      G.toFunctor.map (Reindex.mapIso F χ₁ χ₂ f x).hom.1) ≫
        G.toFunctor.map (F.toFunctor.map (χ₁.cartesianHom f x))
  rw [Reindex.mapIso.hom.fac, Category.assoc, ← G.toFunctor.map_comp,
    Reindex.mapIso.hom.fac, Reindex.mapIso.hom.fac]
  rfl

private theorem map_comp_apply
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C} [p₃.IsFibered]
    (F : CartesianBasedFunctor p₁ p₂) (G : CartesianBasedFunctor p₂ p₃)
    {U : C} (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ)
    (a : ((Functor.fiberPseudofunctor p₁).presheafHom x y).obj W) :
    ((HomPresheaf.Chosen.map (F.comp G) x y).app W (ULift.up a)).down =
      ((HomPresheaf.Chosen.map G ((F.fiberFunctor U).obj x)
        ((F.fiberFunctor U).obj y)).app W
          (ULift.up (((HomPresheaf.Chosen.map F x y).app W (ULift.up a)).down))).down := by
  simp only [HomPresheaf.Chosen.map.app.apply]
  rw [comparison_comp F G (Functor.Cleavage.ofIsFibered p₁)
    (Functor.Cleavage.ofIsFibered p₂) (Functor.Cleavage.ofIsFibered p₃),
    comparison_comp F G (Functor.Cleavage.ofIsFibered p₁)
      (Functor.Cleavage.ofIsFibered p₂) (Functor.Cleavage.ofIsFibered p₃)]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    fiberFunctor.comp, Functor.comp_map]
  simp only [Functor.map_comp, Category.assoc]

set_option maxHeartbeats 800000 in
/-- Homwise locally surjective heterogeneous cartesian functors are closed under composition. -/
theorem IsLocallySurjective.comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C} [p₃.IsFibered]
    {J : GrothendieckTopology C}
    {F : CartesianBasedFunctor p₁ p₂} {G : CartesianBasedFunctor p₂ p₃}
    (hF : IsLocallySurjective J F) (hG : IsLocallySurjective J G) :
    IsLocallySurjective J (F.comp G) := by
  intro U x y
  let f := HomPresheaf.Chosen.map F x y
  let g := HomPresheaf.Chosen.map G ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)
  let P₂ := (Functor.fiberPseudofunctor p₂).presheafHom
    ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)
  let P₃ := (Functor.fiberPseudofunctor p₃).presheafHom
    (((F.comp G).fiberFunctor U).obj x) (((F.comp G).fiberFunctor U).obj y)
  letI := hF x y
  letI := hG ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)
  constructor
  intro W s
  let t := ULift.up s.down
  let R := Presheaf.imageSieve g t
  apply (J.over U).superset_covering
    (S := Sieve.bind R (fun _ _ h => Presheaf.imageSieve f (ULift.up h.choose.down)))
  · rintro Z _ ⟨V, a, b, hb, ha, rfl⟩
    obtain ⟨c, hc⟩ := ha
    refine ⟨ULift.up c.down, ?_⟩
    apply ULift.ext
    rw [map_comp_apply F G x y]
    have hc' : (f.app _ c).down = P₂.map a.op hb.choose.down :=
      congrArg ULift.down hc
    have hb' : (g.app _ hb.choose).down = P₃.map b.op s.down :=
      congrArg ULift.down hb.choose_spec
    have hn : (g.app _ (ULift.up (P₂.map a.op hb.choose.down))).down =
        P₃.map a.op (g.app _ hb.choose).down :=
      congrArg ULift.down (ConcreteCategory.congr_hom (g.naturality a.op) hb.choose)
    change (g.app _ (ULift.up (f.app _ c).down)).down = P₃.map (a ≫ b).op s.down
    rw [hc', hn, hb', op_comp, P₃.map_comp]
    rfl
  · apply (J.over U).bind_covering
    · exact (hG ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)).imageSieve_mem t
    · intro V b hb
      exact (hF x y).imageSieve_mem (ULift.up hb.choose.down)

/-- If a composite is homwise locally surjective, then the right factor is locally surjective on
Hom-presheaves whose endpoints lie in the image of the left factor. -/
theorem IsLocallySurjective.rightOnImage_of_comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C} [p₃.IsFibered]
    {J : GrothendieckTopology C}
    {F : CartesianBasedFunctor p₁ p₂} {G : CartesianBasedFunctor p₂ p₃}
    (h : IsLocallySurjective J (F.comp G)) {U : C} (x y : p₁.Fiber U) :
    Presheaf.IsLocallySurjective (J.over U)
      (HomPresheaf.Chosen.map G
        ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)) := by
  letI := h x y
  constructor
  intro W s
  apply (J.over U).superset_covering _
    ((h x y).imageSieve_mem (U := W) (ULift.up s.down))
  intro V a ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨ULift.up (((HomPresheaf.Chosen.map F x y).app _ (ULift.up b.down)).down), ?_⟩
  apply ULift.ext
  rw [← map_comp_apply F G x y]
  exact congrArg ULift.down hb

/-- Homwise local surjectivity is preserved when the topology is enlarged. -/
theorem IsLocallySurjective.of_le
    {J K : GrothendieckTopology C} (hJK : J ≤ K)
    {F : CartesianBasedFunctor p₁ p₂} (hF : IsLocallySurjective J F) :
    IsLocallySurjective K F := by
  intro U x y
  apply Presheaf.isLocallySurjective_of_le _ _ (hF x y)
  intro W S hS
  exact hJK _ hS

/-- An equivalence over the base is homwise locally surjective. -/
theorem IsLocallySurjective.of_isEquivalence
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂)
    (hF : F.toBasedFunctor.IsEquivalence) : IsLocallySurjective J F := by
  intro U x y
  letI := HomPresheaf.Chosen.map.isIso_of_isEquivalence F hF x y
  infer_instance

/-- Transport homwise local surjectivity along an isomorphism of parallel heterogeneous
cartesian functors. -/
theorem IsLocallySurjective.of_iso
    {J : GrothendieckTopology C} {F G : CartesianBasedFunctor p₁ p₂}
    (e : F ≅ G) (hF : IsLocallySurjective J F) : IsLocallySurjective J G := sorry

/-- Isomorphic parallel heterogeneous cartesian functors are homwise locally surjective
simultaneously. -/
theorem isLocallySurjective_iff_of_iso
    {J : GrothendieckTopology C} {F G : CartesianBasedFunctor p₁ p₂}
    (e : F ≅ G) : IsLocallySurjective J F ↔ IsLocallySurjective J G :=
  ⟨IsLocallySurjective.of_iso e, IsLocallySurjective.of_iso e.symm⟩

end Homwise

/-- A heterogeneous cartesian functor locally lifts fiber morphisms when its minimally lifted
canonical Hom-presheaf maps are locally surjective. -/
@[stacks 06P2 "heterogeneous local lifting of fiber morphisms"]
abbrev LocallyLifts
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) : Prop :=
  Homwise.IsLocallySurjective J F

/-- Local lifting of fiber morphisms is exactly homwise local surjectivity. -/
theorem LocallyLifts.iff_homwise
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) :
    LocallyLifts J F ↔ Homwise.IsLocallySurjective J F := Iff.rfl

/-- The Hom-presheaf formulation of heterogeneous local lifting is equivalent to lifting every
fiber morphism after passage to a covering sieve. -/
@[stacks 06P2 "coverwise criterion for heterogeneous local lifting"]
theorem LocallyLifts.iff_forall_cover
    {J : GrothendieckTopology C} {F : CartesianBasedFunctor p₁ p₂} :
    LocallyLifts J F ↔
      ∀ {U : C} (x x' : p₁.Fiber U)
        (b : (F.fiberFunctor U).obj x ⟶ (F.fiberFunctor U).obj x'),
        ∃ T : J.Cover U, ∀ I : T.Arrow,
          ∃ a :
            I.f⁎[Functor.Cleavage.ofIsFibered p₁] x ⟶
              I.f⁎[Functor.Cleavage.ofIsFibered p₁] x',
            CommSq
              (((Functor.Cleavage.ofIsFibered p₂).reindex I.f).map b)
              (CartesianBasedFunctor.Reindex.mapIso F
                (Functor.Cleavage.ofIsFibered p₁)
                (Functor.Cleavage.ofIsFibered p₂) I.f x).hom
              (CartesianBasedFunctor.Reindex.mapIso F
                (Functor.Cleavage.ofIsFibered p₁)
                (Functor.Cleavage.ofIsFibered p₂) I.f x').hom
              ((F.fiberFunctor I.Y).map a) := sorry

end CartesianBasedFunctor

end CategoryTheory
