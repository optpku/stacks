module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback
public import ReasLib.CategoryTheory.Fibered.AutomorphismFunctor

/-!
# Pullback preservation by automorphism functors

The automorphism functor of an object in a category cofibered in groupoids
satisfying the Rim-Schlessinger condition preserves pullback squares along
surjective algebra maps.
-/

@[expose] public section

open CategoryTheory Limits Under

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber Chosen

/-- For a category cofibered in groupoids satisfying the Rim-Schlessinger condition,
the automorphism functor of any object sends pullback squares in the under-category
whose second underlying algebra map is surjective to pullback squares of types. -/
theorem HasRimSchlessinger.autFunctor_isPullback
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [HasRimSchlessinger p] (x : F)
    {W W1 W2 P : Under (p.obj x)}
    (f1 : W1 ⟶ W) (f2 : W2 ⟶ W) (π1 : P ⟶ W1) (π2 : P ⟶ W2)
    (hf2 : Function.Surjective f2.right.hom) (h : IsPullback π1 π2 f1 f2) :
    IsPullback ((autFunctor p x).map π1) ((autFunctor p x).map π2)
      ((autFunctor p x).map f1) ((autFunctor p x).map f2) := by
  let y (U : Under (p.obj x)) := pushforwardObj p U.hom (ofObj p x)
  let c {U V : Under (p.obj x)} (a : U ⟶ V) := pushforwardComparison p a (ofObj p x)
  letI cLift {U V : Under (p.obj x)} (a : U ⟶ V) : p.IsHomLift a.right (c a) :=
    pushforwardComparison_isHomLift p a (ofObj p x)
  have lift_eq {R S : ArtinianLocalAlgCat Λ k} {a b : F}
      (f : R ⟶ S) (g : a ⟶ b) (ha : p.obj a = R) (hb : p.obj b = S)
      (hg : p.IsHomLift f g) : f ≫ eqToHom hb.symm = eqToHom ha.symm ≫ p.map g := by
    cases hg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have map_c {U V : Under (p.obj x)} (a : U ⟶ V) :
      a.right ≫ eqToHom (y V).property.symm = eqToHom (y U).property.symm ≫ p.map (c a) :=
    lift_eq a.right (c a) (y U).property (y V).property (cLift a)
  have comp_c {U V T : Under (p.obj x)} (a : U ⟶ V) (b : V ⟶ T) :
      c a ≫ c b = c (a ≫ b) := by
    apply pushforwardComparison_unique p (a ≫ b) (ofObj p x)
    · exact IsHomLift.comp p a.right b.right (c a) (c b)
    · rw [← Category.assoc, pushforwardComparison_fac, pushforwardComparison_fac]
  have sq : CommSq (c π1) (c π2) (c f1) (c f2) :=
    ⟨by rw [comp_c, comp_c, h.w]⟩
  letI : HasPullback f1.right f2.right :=
    (ArtinianLocalAlgCat.isPullback_pullback f1.right f2.right (Or.inr hf2)).hasPullback
  letI : HasPullback ((Under.forget (p.obj x)).map f1) ((Under.forget (p.obj x)).map f2) :=
    show HasPullback f1.right f2.right from inferInstance
  letI : HasLimit (cospan f1 f2 ⋙ Under.forget (p.obj x)) :=
    hasLimit_of_iso (cospanCompIso (Under.forget (p.obj x)) f1 f2).symm
  have image : IsPullback (p.map (c π1)) (p.map (c π2)) (p.map (c f1)) (p.map (c f2)) :=
    (h.map (Under.forget (p.obj x))).of_iso
      (eqToIso (y P).property.symm) (eqToIso (y W1).property.symm)
      (eqToIso (y W2).property.symm) (eqToIso (y W).property.symm)
      (map_c π1) (map_c π2) (map_c f1) (map_c f2)
  have imageSurj : ∀ {R S : ArtinianLocalAlgCat Λ k} {a b : F}
      (f : R ⟶ S) (g : a ⟶ b), p.IsHomLift f g →
        Function.Surjective f.hom → Function.Surjective (p.map g).hom := by
    intro R S a b f g hg hf
    cases hg
    exact hf
  have surj := imageSurj f2.right (c f2) (cLift f2) hf2
  have total := HasRimSchlessinger.isPullback p surj sq image
  have opLift : ∀ {R S : ArtinianLocalAlgCat Λ k} {a b : F} (f : R ⟶ S) (g : a ⟶ b),
      p.IsHomLift f g → p.op.IsHomLift f.op g.op := by
    intro R S a b f g hg
    cases hg
    exact IsHomLift.map _
  have cartesianAt : ∀ {R S : ArtinianLocalAlgCat Λ k} {a b : F} (f : R ⟶ S) (g : a ⟶ b),
      p.IsHomLift f g → p.op.IsCartesian f.op g.op := by
    intro R S a b f g hg
    cases hg
    exact IsFibered.InGroupoids.all_isCartesian g.op
  have cancel_c {U V : Under (p.obj x)} (a : U ⟶ V) (α β : Aut (y V))
      (hab : c a ≫ α.hom.1 = c a ≫ β.hom.1) : α = β := by
    apply Aut.ext
    apply Fiber.hom_ext
    apply Quiver.Hom.op_inj
    letI := cartesianAt a.right (c a) (cLift a)
    letI := opLift (𝟙 V.right) α.hom.1 α.hom.2
    letI := opLift (𝟙 V.right) β.hom.1 β.hom.2
    apply IsCartesian.ext p.op a.right.op (c a).op α.hom.1.op β.hom.1.op
    exact congrArg Quiver.Hom.op hab
  have vert {U : Under (p.obj x)} (α : Aut (y U)) : p.map α.hom.1 = 𝟙 _ := by
    letI := α.hom.2
    rw [IsHomLift.fac' p (𝟙 U.right) α.hom.1]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨(autFunctor p x).map_commSq h.toCommSq |>.w, ?_, ?_⟩
  · intro α β hab
    apply Aut.ext
    apply Fiber.hom_ext
    apply total.hom_ext
    · change α.hom.1 ≫ c π1 = β.hom.1 ≫ c π1
      exact (autFunctor_map_fac p x π1 α).symm.trans
        ((congrArg (fun a => c π1 ≫ a.hom.1) hab.1).trans (autFunctor_map_fac p x π1 β))
    · change α.hom.1 ≫ c π2 = β.hom.1 ≫ c π2
      exact (autFunctor_map_fac p x π2 α).symm.trans
        ((congrArg (fun a => c π2 ≫ a.hom.1) hab.2).trans (autFunctor_map_fac p x π2 β))
  · intro α β hab
    have compat : (c π1 ≫ α.hom.1) ≫ c f1 = (c π2 ≫ β.hom.1) ≫ c f2 := by
      calc
        _ = c π1 ≫ c f1 ≫ ((autFunctor p x).map f1 α).hom.1 := by
          rw [autFunctor_map_fac p x f1 α]
          exact Category.assoc _ _ _
        _ = c π2 ≫ c f2 ≫ ((autFunctor p x).map f2 β).hom.1 := by
          rw [← Category.assoc, sq.w, hab, Category.assoc]
        _ = _ := by
          rw [autFunctor_map_fac p x f2 β]
          exact (Category.assoc _ _ _).symm
    let m := total.lift (c π1 ≫ α.hom.1) (c π2 ≫ β.hom.1) compat
    have hm1 : m ≫ c π1 = c π1 ≫ α.hom.1 := total.lift_fst _ _ compat
    have hm2 : m ≫ c π2 = c π2 ≫ β.hom.1 := total.lift_snd _ _ compat
    have hm : p.map m = 𝟙 _ := by
      apply image.hom_ext
      · exact ((p.map_comp m (c π1)).symm.trans
          ((congrArg (fun g => p.map g) hm1).trans
            ((p.map_comp (c π1) α.hom.1).trans
              ((congrArg (fun g => p.map (c π1) ≫ g) (vert α)).trans
                ((Category.comp_id _).trans (Category.id_comp _).symm)))))
      · exact ((p.map_comp m (c π2)).symm.trans
          ((congrArg (fun g => p.map g) hm2).trans
            ((p.map_comp (c π2) β.hom.1).trans
              ((congrArg (fun g => p.map (c π2) ≫ g) (vert β)).trans
                ((Category.comp_id _).trans (Category.id_comp _).symm)))))
    letI : p.IsHomLift (𝟙 P.right) m := IsHomLift.of_fac' p _ m (y P).property
      (y P).property (by simpa using hm)
    haveI : IsIso (p.map m) := hm ▸ inferInstance
    haveI : IsIso (p.op.map m.op) := inferInstanceAs (IsIso (p.map m).op)
    letI : p.op.IsStronglyCartesian (p.op.map m.op) m.op :=
      IsFibered.InGroupoids.all_isStronglyCartesian m.op
    haveI : IsIso m.op := IsStronglyCartesian.isIso_of_base_isIso p.op (p.op.map m.op) m.op
    haveI : IsIso m := inferInstanceAs (IsIso m.op.unop)
    let γ : Aut (y P) := Fiber.isoMk (asIso m)
      (show p.IsHomLift (𝟙 P.right) m from inferInstance)
    refine ⟨γ, ?_, ?_⟩
    · apply cancel_c π1
      exact (autFunctor_map_fac p x π1 γ).trans hm1
    · apply cancel_c π2
      exact (autFunctor_map_fac p x π2 γ).trans hm2

/-- A pullback square in the under-category induces the map from automorphisms
over its vertex to the compatible pair of their images under its projections. -/
noncomputable def autFunctorComparison
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] (x : F)
    {W W1 W2 P : Under (p.obj x)}
    (f1 : W1 ⟶ W) (f2 : W2 ⟶ W) (π1 : P ⟶ W1) (π2 : P ⟶ W2)
    (h : IsPullback π1 π2 f1 f2) :
    (autFunctor p x).obj P →
      Types.PullbackObj ((autFunctor p x).map f1) ((autFunctor p x).map f2) :=
  (PullbackCone.mk ((autFunctor p x).map π1) ((autFunctor p x).map π2)
    ((autFunctor p x).map_commSq h.toCommSq).w).toPullbackObj

/-- The automorphism comparison map has as its underlying pair the images under
the two projections of the pullback square. -/
theorem autFunctorComparison_spec
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] (x : F)
    {W W1 W2 P : Under (p.obj x)}
    (f1 : W1 ⟶ W) (f2 : W2 ⟶ W) (π1 : P ⟶ W1) (π2 : P ⟶ W2)
    (h : IsPullback π1 π2 f1 f2) (α : (autFunctor p x).obj P) :
    (autFunctorComparison p x f1 f2 π1 π2 h α).1 =
      ((autFunctor p x).map π1 α, (autFunctor p x).map π2 α) := rfl

/-- For a category satisfying the Rim-Schlessinger condition, the automorphism
comparison map is bijective on pullback squares whose second underlying algebra
map is surjective. -/
theorem HasRimSchlessinger.autFunctorComparison_bijective
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [HasRimSchlessinger p] (x : F)
    {W W1 W2 P : Under (p.obj x)}
    (f1 : W1 ⟶ W) (f2 : W2 ⟶ W) (π1 : P ⟶ W1) (π2 : P ⟶ W2)
    (h : IsPullback π1 π2 f1 f2) (hf2 : Function.Surjective f2.right.hom) :
    Function.Bijective (autFunctorComparison p x f1 f2 π1 π2 h) := by
  exact (PullbackCone.isLimitEquivBijective _)
    (HasRimSchlessinger.autFunctor_isPullback p x f1 f2 π1 π2 hf2 h).isLimit

end CategoryTheory.Functor
