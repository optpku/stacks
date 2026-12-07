module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper
public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.Over.Projection

/-!
# The stack of finite-type algebraic spaces

The full subcategory of `Spaces` on pairs `X / U` whose structure morphism is of
finite type, its restricted projection, and its stack structure over the fppf site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

namespace FiniteType

/-- Package a finite-type morphism `X ⟶ ofOver U` as an object of the full
subcategory. -/
def mk {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FiniteType pX] :
    (Spaces.finiteType S).FullSubcategory where
  obj := Spaces.mk pX
  property := (inferInstance : FiniteType pX)

/-- The underlying object of `mk pX` is `Spaces.mk pX`. -/
theorem mk_obj {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FiniteType pX] :
    (mk pX).obj = Spaces.mk pX :=
  rfl

/-- Objects of the finite-type full subcategory have finite-type structure
morphisms. -/
instance instFiniteType {S : Scheme.{u}}
    (x : (Spaces.finiteType S).FullSubcategory) :
    FiniteType x.obj.hom :=
  x.property

/-- The inclusion of finite-type objects into `Spaces`. -/
abbrev inclusion (S : Scheme.{u}) :
    (Spaces.finiteType S).FullSubcategory ⥤ Spaces S :=
  (Spaces.finiteType S).ι

/-- The projection from finite-type algebraic spaces is the restriction of
`Spaces.p` to the finite-type full subcategory. -/
def p (S : Scheme.{u}) : (Spaces.finiteType S).FullSubcategory ⥤ Over S :=
  (Spaces.finiteType S).ι ⋙ (Spaces.p : Spaces S ⥤ Over S)

/-- The restricted projection is the inclusion followed by `Spaces.p`. -/
theorem inclusion_comp_p (S : Scheme.{u}) :
    inclusion S ⋙ (Spaces.p : Spaces S ⥤ Over S) = p S :=
  rfl

/-- The restricted projection sends `mk pX` to the scheme `U` over `S`. -/
theorem p_obj {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FiniteType pX] : (p S).obj (mk pX) = U :=
  rfl

/-- The restricted projection sends a morphism to its underlying morphism of
schemes over `S`. -/
theorem p_map {S : Scheme.{u}} {x y : (Spaces.finiteType S).FullSubcategory}
    (φ : x ⟶ y) : (p S).map φ = φ.hom.right :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strongly cartesian morphism in `Spaces` gives a pullback square of
algebraic spaces. -/
theorem isPullback_of_isStronglyCartesian {S : Scheme.{u}} {P Q : Spaces S}
    (φ : P ⟶ Q) [(Spaces.p : Spaces S ⥤ Over S).IsStronglyCartesian φ.right φ] :
    IsPullback φ.left P.hom Q.hom ((ofOverFunctor S).map φ.right) where
  w := φ.w
  isLimit' := ⟨Limits.PullbackCone.isLimitAux' _ (fun c ↦ by
    let t : Spaces S := Spaces.mk c.snd
    let ψ : t ⟶ Q := { left := c.fst, right := φ.right, w := c.condition }
    letI : (Spaces.p : Spaces S ⥤ Over S).IsHomLift φ.right ψ := by
      change (Spaces.p : Spaces S ⥤ Over S).IsHomLift (Spaces.p.map ψ) ψ
      exact .map ψ
    let χ := Functor.IsStronglyCartesian.map (Spaces.p : Spaces S ⥤ Over S)
      φ.right φ (g := 𝟙 P.right) (Category.id_comp φ.right).symm ψ
    letI : (Spaces.p : Spaces S ⥤ Over S).IsHomLift (𝟙 P.right) χ :=
      Functor.IsStronglyCartesian.map_isHomLift (Spaces.p : Spaces S ⥤ Over S)
        φ.right φ (g := 𝟙 P.right) (Category.id_comp φ.right).symm ψ
    have hχ : χ.right = 𝟙 P.right :=
      (IsHomLift.eq_of_isHomLift (Spaces.p : Spaces S ⥤ Over S)
        (a := t) (b := P) (𝟙 P.right) χ).symm
    have hfac : χ ≫ φ = ψ := Functor.IsStronglyCartesian.fac
      (Spaces.p : Spaces S ⥤ Over S) φ.right φ (Category.id_comp φ.right).symm ψ
    refine ⟨χ.left, congrArg (fun k ↦ k.left) hfac, ?_, ?_⟩
    · change χ.left ≫ P.hom = c.snd
      exact χ.w.trans ((congrArg
        (fun g : P.right ⟶ P.right ↦ t.hom ≫ (ofOverFunctor S).map g) hχ).trans
          ((congrArg (fun g : ofOver P.right ⟶ ofOver P.right ↦ t.hom ≫ g)
            ((ofOverFunctor S).map_id P.right)).trans (Category.comp_id t.hom)))
    · intro m hm₁ hm₂
      let μ : t ⟶ P :=
        { left := m, right := 𝟙 P.right,
          w := by
            change m ≫ P.hom = c.snd ≫ (ofOverFunctor S).map (𝟙 P.right)
            exact hm₂.trans ((Category.comp_id c.snd).symm.trans
              (congrArg (fun g : ofOver P.right ⟶ ofOver P.right ↦ c.snd ≫ g)
                ((ofOverFunctor S).map_id P.right).symm)) }
      letI : (Spaces.p : Spaces S ⥤ Over S).IsHomLift (𝟙 P.right) μ := by
        change (Spaces.p : Spaces S ⥤ Over S).IsHomLift (Spaces.p.map μ) μ
        exact .map μ
      have hm : μ ≫ φ = ψ :=
        Comma.hom_ext _ _ hm₁ (Category.id_comp φ.right)
      exact congrArg (fun k ↦ k.left) (Functor.IsStronglyCartesian.map_uniq
        (Spaces.p : Spaces S ⥤ Over S) φ.right φ
        (Category.id_comp φ.right).symm ψ μ hm))⟩

/-- Finite type of structure morphisms is stable under strongly cartesian
pullback in `Spaces`. -/
theorem cartesianPullback (S : Scheme.{u}) :
    ObjectProperty.IsStableUnder.CartesianPullback (Spaces.finiteType S)
      (Spaces.p : Spaces S ⥤ Over S) := by
  intro R T f P Q φ hφ hQ
  letI := hφ
  subst_hom_lift (Spaces.p : Spaces S ⥤ Over S) f φ
  apply ObjectProperty.le_isoClosure
  exact Spaces.finiteType_of_isPullback φ
    (@isPullback_of_isStronglyCartesian _ P Q φ hφ) hQ

/-- The projection from finite-type algebraic spaces is a stack over the fppf
site of schemes over the base. -/
instance instIsStackOnSite (S : Scheme.{u}) :
    IsStack.OnSite (Scheme.fppfTopology.over S) (p S) :=
  sorry

/-- The stack of finite-type algebraic spaces over the fppf site of schemes
over `S`. -/
abbrev stack (S : Scheme.{u}) : StackOver (Scheme.fppfTopology.over S) :=
  StackOver.ofProjection (Scheme.fppfTopology.over S) (p S)

/-- The projection of `stack S` is the functor `p S`. -/
theorem stack_p (S : Scheme.{u}) : (stack S).p = p S :=
  rfl

end FiniteType

end AlgebraicGeometry.AlgebraicSpace.Spaces
