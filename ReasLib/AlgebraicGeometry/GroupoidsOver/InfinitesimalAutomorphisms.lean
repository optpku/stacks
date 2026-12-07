module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian

/-!
# Infinitesimal automorphisms of a fibered lift

For a lift `x'` of a fibre object `x` along an `S`-algebra map `A' ⟶ A`, the group
`Inf(x'/x)` is the equalizer subgroup of fibre automorphisms of the codomain of `x'`
that fix the underlying total morphism of the lift. This coincides with the kernel of
restriction `Aut(x') →* Aut(x)` along the cartesian universal property of the lift.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {A A' : CommRingCat.{u}} {σA : Spec A ⟶ S} {σA' : Spec A' ⟶ S}
variable {x : X.p.Fiber (Over.mk σA)} {fA : A' ⟶ A}
variable {hfA : Spec.map fA ≫ σA' = σA}

/-- A lift morphism is cartesian over its displayed `S`-algebra map. -/
instance lift_isCartesian (x' : liftCat x fA hfA) :
    X.p.IsCartesian (specOverHom fA hfA) x'.hom := by
  have hcart : ∀ {a b} (φ : a ⟶ b) {U V} (f : U ⟶ V),
      X.p.IsHomLift f φ → X.p.IsCartesian f φ := by
    intro a b φ U V f h
    cases h
    infer_instance
  exact hcart x'.hom (specOverHom fA hfA) inferInstance

/-- Postcomposition of a lift morphism with a fibre endomorphism of its codomain still
lifts the same `S`-algebra map. -/
theorem lift_comp_fiber_isHomLift (x' : liftCat x fA hfA)
    (η : x'.codomain ⟶ x'.codomain) :
    X.p.IsHomLift (specOverHom fA hfA)
      (x'.hom ≫ Fiber.fiberInclusion.map η) := by
  exact @IsHomLift.comp_lift_id_right _ _ _ _ X.p _ _ _ _ _
    (specOverHom fA hfA) x'.hom (UnderLift.isHomLift x')
    (Fiber.fiberInclusion.map η) η.property

/-- The cartesian factor of a total morphism through a lift, as a vertical endomorphism
of the source fibre object. -/
def restrictAutArrow (x' : liftCat x fA hfA)
    (ψ : Fiber.fiberInclusion.obj x ⟶ x'.right)
    (hψ : X.p.IsHomLift (specOverHom fA hfA) ψ) :
    Fiber.fiberInclusion.obj x ⟶ Fiber.fiberInclusion.obj x :=
  @IsCartesian.map _ _ _ _ X.p _ _ _ _ (specOverHom fA hfA) x'.hom
    (lift_isCartesian x') (Fiber.fiberInclusion.obj x) ψ hψ

/-- The cartesian factor of a lift through `x'.hom` is vertical over `Spec(A)`. -/
theorem restrictAutArrow_isHomLift (x' : liftCat x fA hfA)
    (ψ : Fiber.fiberInclusion.obj x ⟶ x'.right)
    (hψ : X.p.IsHomLift (specOverHom fA hfA) ψ) :
    X.p.IsHomLift (𝟙 (Over.mk σA)) (restrictAutArrow x' ψ hψ) :=
  @IsCartesian.map_isHomLift _ _ _ _ X.p _ _ _ _ (specOverHom fA hfA) x'.hom
    (lift_isCartesian x') (Fiber.fiberInclusion.obj x) ψ hψ

/-- The cartesian factor satisfies its defining triangle. -/
theorem restrictAutArrow_fac (x' : liftCat x fA hfA)
    (ψ : Fiber.fiberInclusion.obj x ⟶ x'.right)
    (hψ : X.p.IsHomLift (specOverHom fA hfA) ψ) :
    restrictAutArrow x' ψ hψ ≫ x'.hom = ψ :=
  @IsCartesian.fac _ _ _ _ X.p _ _ _ _ (specOverHom fA hfA) x'.hom
    (lift_isCartesian x') (Fiber.fiberInclusion.obj x) ψ hψ

set_option backward.isDefEq.respectTransparency false in
/-- Factoring the identity endomorphism gives the identity. -/
theorem restrictAutArrow_id (x' : liftCat x fA hfA) :
    restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map (𝟙 x'.codomain))
      (lift_comp_fiber_isHomLift x' (𝟙 x'.codomain)) =
      𝟙 (Fiber.fiberInclusion.obj x) := by
  letI := restrictAutArrow_isHomLift x'
    (x'.hom ≫ Fiber.fiberInclusion.map (𝟙 x'.codomain))
    (lift_comp_fiber_isHomLift x' (𝟙 x'.codomain))
  letI : X.p.IsHomLift (𝟙 (Over.mk σA)) (𝟙 (Fiber.fiberInclusion.obj x)) :=
    IsHomLift.id x.property
  apply IsCartesian.ext X.p (specOverHom fA hfA) x'.hom
  rw [restrictAutArrow_fac]
  change x'.hom ≫ 𝟙 x'.right = 𝟙 (Fiber.fiberInclusion.obj x) ≫ x'.hom
  exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian factorization respects composition of fibre endomorphisms. -/
theorem restrictAutArrow_comp (x' : liftCat x fA hfA) (η θ : x'.codomain ⟶ x'.codomain) :
    restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map η)
        (lift_comp_fiber_isHomLift x' η) ≫
      restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map θ)
        (lift_comp_fiber_isHomLift x' θ) =
    restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map (η ≫ θ))
      (lift_comp_fiber_isHomLift x' (η ≫ θ)) := by
  letI := restrictAutArrow_isHomLift x' _ (lift_comp_fiber_isHomLift x' η)
  letI := restrictAutArrow_isHomLift x' _ (lift_comp_fiber_isHomLift x' θ)
  letI := restrictAutArrow_isHomLift x' _ (lift_comp_fiber_isHomLift x' (η ≫ θ))
  apply IsCartesian.ext X.p (specOverHom fA hfA) x'.hom
  rw [Category.assoc, restrictAutArrow_fac, ← Category.assoc, restrictAutArrow_fac,
    restrictAutArrow_fac, Functor.map_comp,
    Category.assoc]

/-- The group of infinitesimal automorphisms `Inf(x'/x)` of a lift `x'` of `x`. As a
subgroup of `Aut(x'.codomain)` it is the equalizer of postcomposition with `x'.hom`. -/
def infinitesimalAut (x' : liftCat x fA hfA) : Subgroup (Aut x'.codomain) where
  carrier := {α | x'.hom ≫ Fiber.fiberInclusion.map α.hom = x'.hom}
  mul_mem' := by
    intro α β hα hβ
    change x'.hom ≫ Fiber.fiberInclusion.map α.hom = x'.hom at hα
    change x'.hom ≫ Fiber.fiberInclusion.map β.hom = x'.hom at hβ
    calc
      x'.hom ≫ Fiber.fiberInclusion.map (β.hom ≫ α.hom) =
          (x'.hom ≫ Fiber.fiberInclusion.map β.hom) ≫
            Fiber.fiberInclusion.map α.hom := by
        rw [Functor.map_comp]
        exact (Category.assoc _ _ _).symm
      _ = x'.hom ≫ Fiber.fiberInclusion.map α.hom :=
        congrArg (fun z => z ≫ Fiber.fiberInclusion.map α.hom) hβ
      _ = x'.hom := hα
  one_mem' := by
    change x'.hom ≫ 𝟙 _ = x'.hom
    simp
  inv_mem' := by
    intro α hα
    change x'.hom ≫ Fiber.fiberInclusion.map α.hom = x'.hom at hα
    change x'.hom ≫ Fiber.fiberInclusion.map α.inv = x'.hom
    calc
      x'.hom ≫ Fiber.fiberInclusion.map α.inv =
          (x'.hom ≫ Fiber.fiberInclusion.map α.hom) ≫
            Fiber.fiberInclusion.map α.inv :=
        congrArg (fun z => z ≫ Fiber.fiberInclusion.map α.inv) hα.symm
      _ = x'.hom ≫ (Fiber.fiberInclusion.map α.hom ≫
          Fiber.fiberInclusion.map α.inv) := Category.assoc _ _ _
      _ = x'.hom ≫ Fiber.fiberInclusion.map (α.hom ≫ α.inv) :=
        congrArg (fun z => x'.hom ≫ z)
          (Fiber.fiberInclusion.map_comp α.hom α.inv).symm
      _ = x'.hom ≫ Fiber.fiberInclusion.map (𝟙 x'.codomain) :=
        congrArg (fun z => x'.hom ≫ Fiber.fiberInclusion.map z) α.hom_inv_id
      _ = x'.hom := by
        change x'.hom ≫ 𝟙 x'.right = x'.hom
        exact Category.comp_id _

/-- Membership in `infinitesimalAut` is the equalizer condition that a fibre
automorphism of the lift becomes the identity after composing with `x'.hom`. -/
theorem mem_infinitesimalAut (x' : liftCat x fA hfA) (α : Aut x'.codomain) :
    α ∈ infinitesimalAut x' ↔ x'.hom ≫ Fiber.fiberInclusion.map α.hom = x'.hom := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction `Aut(x') →* Aut(x)` along a lift, sending a fibre automorphism of the
codomain to the unique vertical automorphism of `x` obtained from the cartesian
universal property of `x'.hom`. -/
def restrictAut (x' : liftCat x fA hfA) : Aut x'.codomain →* Aut x where
  toFun α :=
    Fiber.isoMk
      { hom :=
          restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map α.hom)
            (lift_comp_fiber_isHomLift x' α.hom)
        inv :=
          restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map α.inv)
            (lift_comp_fiber_isHomLift x' α.inv)
        hom_inv_id := by
          rw [restrictAutArrow_comp, α.hom_inv_id]
          exact restrictAutArrow_id x'
        inv_hom_id := by
          rw [restrictAutArrow_comp, α.inv_hom_id]
          exact restrictAutArrow_id x' }
      (restrictAutArrow_isHomLift x' (x'.hom ≫ Fiber.fiberInclusion.map α.hom)
        (lift_comp_fiber_isHomLift x' α.hom))
  map_one' := by
    apply Iso.ext
    apply Fiber.hom_ext
    exact restrictAutArrow_id x'
  map_mul' α β := by
    apply Iso.ext
    apply Fiber.hom_ext
    change restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map (β.hom ≫ α.hom))
        (lift_comp_fiber_isHomLift x' (β.hom ≫ α.hom)) =
      restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map β.hom)
          (lift_comp_fiber_isHomLift x' β.hom) ≫
        restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map α.hom)
          (lift_comp_fiber_isHomLift x' α.hom)
    exact (restrictAutArrow_comp x' β.hom α.hom).symm

/-- The underlying total morphism of `restrictAut x' α` is the cartesian factor of
`x'.hom ≫ α` through `x'.hom`. -/
theorem restrictAut_apply (x' : liftCat x fA hfA) (α : Aut x'.codomain) :
    Fiber.fiberInclusion.map (restrictAut x' α).hom =
      restrictAutArrow x' (x'.hom ≫ Fiber.fiberInclusion.map α.hom)
        (lift_comp_fiber_isHomLift x' α.hom) := by
  rfl

/-- Restriction along a lift is characterised by the commutative square
`restrictAut(α) ≫ x'.hom = x'.hom ≫ α`. -/
theorem restrictAut_comp (x' : liftCat x fA hfA) (α : Aut x'.codomain) :
    Fiber.fiberInclusion.map (restrictAut x' α).hom ≫ x'.hom =
      x'.hom ≫ Fiber.fiberInclusion.map α.hom := by
  rw [restrictAut_apply]
  exact @IsCartesian.fac _ _ _ _ X.p _ _ _ _ (specOverHom fA hfA) x'.hom
    (lift_isCartesian x') (Fiber.fiberInclusion.obj x)
    (x'.hom ≫ Fiber.fiberInclusion.map α.hom)
    (lift_comp_fiber_isHomLift x' α.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The equalizer subgroup `infinitesimalAut` is the kernel of `restrictAut`. -/
theorem infinitesimalAut_eq_ker (x' : liftCat x fA hfA) :
    infinitesimalAut x' = (restrictAut x').ker := by
  ext α
  rw [mem_infinitesimalAut, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Iso.ext
    apply Fiber.hom_ext
    apply IsCartesian.ext X.p (specOverHom fA hfA) x'.hom
    change Fiber.fiberInclusion.map (restrictAut x' α).hom ≫ x'.hom =
      𝟙 (Fiber.fiberInclusion.obj x) ≫ x'.hom
    exact ((restrictAut_comp x' α).trans h).trans (Category.id_comp _).symm
  · intro h
    have hcomp := restrictAut_comp x' α
    rw [h] at hcomp
    change 𝟙 (Fiber.fiberInclusion.obj x) ≫ x'.hom =
      x'.hom ≫ Fiber.fiberInclusion.map α.hom at hcomp
    exact hcomp.symm.trans (Category.id_comp _)

end AlgebraicGeometry.GroupoidsOver
