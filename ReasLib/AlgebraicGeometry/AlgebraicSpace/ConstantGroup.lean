module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.ConstantGroup

/-!
# Constant group algebraic spaces

The constant group algebraic space over an algebraic space `B` over a scheme `S` is the
base change of the constant group scheme over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open scoped AlgebraicGeometry CategoryTheory MonObj MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ConstantGroup

/-- The product comparison sends a point to the pair of its two projections. -/
private theorem constantGroup_tensorComparison_app {S : Scheme.{u}} (X Y : Over S)
    (T : (Over S)ᵒᵖ)
    (p : (Limits.pullback (toBase (ofOver X)) (toBase (ofOver Y))).functorOfPoints.obj T) :
    (ofOverPullbackHom X Y ≫ tensorComparison X Y).app T p =
      lift ((pullback.fst (toBase (ofOver X)) (toBase (ofOver Y))).app T p)
        ((pullback.snd (toBase (ofOver X)) (toBase (ofOver Y))).app T p) := by
  have hf := congrArg (fun f ↦ f.app T p)
    (AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst
      (toBase (ofOver X)) (toBase (ofOver Y))
      (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
  have hg := congrArg (fun f ↦ f.app T p)
    (AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd
      (toBase (ofOver X)) (toBase (ofOver Y))
      (pullback.fst _ _) (pullback.snd _ _) pullback.condition)
  change (𝟙 T.unop) ≫ lift _ _ = _
  rw [Category.id_comp]
  change lift ((𝟙 T.unop) ≫ _) ((𝟙 T.unop) ≫ _) = _
  simp only [Category.id_comp]
  exact congrArg₂ lift hf hg

/-- Realization of the multiplication evaluates to multiplication of scheme-valued points. -/
private theorem constantGroup_mul_app {S : Scheme.{u}} (U : Over S) [GrpObj U]
    {R : AlgebraicSpace S}
    (f : R ⟶ Limits.pullback (toBase (ofOver U)) (toBase (ofOver U)))
    (T : (Over S)ᵒᵖ) (p : R.functorOfPoints.obj T) :
    let a : T.unop ⟶ U := (f ≫ pullback.fst _ _).app T p
    let b : T.unop ⟶ U := (f ≫ pullback.snd _ _).app T p
    (f ≫ ofOverPullbackHom U U ≫ tensorComparison U U ≫
      AlgebraicSpace.ofOverMap μ[U]).app T p = a * b := by
  dsimp only
  change (ofOverPullbackHom U U ≫ tensorComparison U U).app T (f.app T p) ≫ μ[U] = _
  rw [constantGroup_tensorComparison_app]
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Scheme realization preserves the explicit group operations on a group object. -/
@[implicit_reducible]
private noncomputable def constantGroup_realizationGrpObj {S : Scheme.{u}}
    (U : Over S) [GrpObj U] :
    GrpObj (Over.mk (toBase (ofOver U))) where
  one := Over.homMk (AlgebraicSpace.ofOverMap (η[U])) (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  mul :=
    Over.homMk
      (ofOverPullbackHom U U ≫
        tensorComparison U U ≫
        AlgebraicSpace.ofOverMap (μ[U]))
      (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  inv := Over.homMk (AlgebraicSpace.ofOverMap (ι[U])) (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  one_mul := by
    apply Over.OverMorphism.ext
    erw [Over.comp_left]
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    erw [constantGroup_mul_app]
    erw [Over.whiskerRight_left_fst, Over.whiskerRight_left_snd]
    let q : T.unop ⟶ 𝟙_ (Over S) :=
      (pullback.fst (𝟙 (ofOver (Over.mk (𝟙 S)))) (toBase (ofOver U))).app T p
    have hq : q = toUnit T.unop := toUnit_unique _ _
    change (q ≫ η[U]) * _ = _
    rw [hq]
    exact _root_.one_mul _
  mul_one := by
    apply Over.OverMorphism.ext
    erw [Over.comp_left]
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    erw [constantGroup_mul_app]
    erw [Over.whiskerLeft_left_fst, Over.whiskerLeft_left_snd]
    let q : T.unop ⟶ 𝟙_ (Over S) :=
      (pullback.snd (toBase (ofOver U)) (𝟙 (ofOver (Over.mk (𝟙 S))))).app T p
    have hq : q = toUnit T.unop := toUnit_unique _ _
    change _ * (q ≫ η[U]) = _
    rw [hq]
    exact _root_.mul_one _
  mul_assoc := by
    let A := Over.mk (toBase (ofOver U))
    let m : A ⊗ A ⟶ A := Over.homMk
      (ofOverPullbackHom U U ≫ tensorComparison U U ≫ AlgebraicSpace.ofOverMap μ[U])
      (by
        calc
          _ = toBase _ := eq_toBase _
          _ = _ := (eq_toBase _).symm)
    apply Over.OverMorphism.ext
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    change ((m ▷ A).left ≫ ofOverPullbackHom U U ≫ tensorComparison U U ≫
        AlgebraicSpace.ofOverMap μ[U]).app T p =
      ((A ◁ m).left ≫ ofOverPullbackHom U U ≫ tensorComparison U U ≫
        AlgebraicSpace.ofOverMap μ[U]).app T ((α_ A A A).hom.left.app T p)
    erw [constantGroup_mul_app U (m ▷ A).left T p,
      constantGroup_mul_app U (A ◁ m).left T ((α_ A A A).hom.left.app T p)]
    erw [Over.whiskerRight_left_fst (R := A) m,
      Over.whiskerRight_left_snd (R := A) m,
      Over.whiskerLeft_left_fst (R := A) m,
      Over.whiskerLeft_left_snd (R := A) m]
    erw [constantGroup_mul_app U (pullback.fst (A ⊗ A).hom A.hom) T p,
      constantGroup_mul_app U (pullback.snd A.hom (A ⊗ A).hom) T
        ((α_ A A A).hom.left.app T p)]
    have h₁ := congrArg (fun f ↦ f.app T p) (Over.associator_hom_left_fst A A A)
    have h₂ := congrArg (fun f ↦ f.app T p) (Over.associator_hom_left_snd_fst A A A)
    have h₃ := congrArg (fun f ↦ f.app T p) (Over.associator_hom_left_snd_snd A A A)
    erw [h₁, h₂, h₃]
    exact _root_.mul_assoc (G := T.unop ⟶ U) _ _ _
  left_inv := by
    apply Over.OverMorphism.ext
    erw [Over.comp_left]
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    erw [constantGroup_mul_app]
    erw [Over.lift_left, pullback.lift_fst, pullback.lift_snd]
    let q : T.unop ⟶ U := p
    change q⁻¹ * q = 1
    exact inv_mul_cancel q
  right_inv := by
    apply Over.OverMorphism.ext
    erw [Over.comp_left]
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    erw [constantGroup_mul_app]
    erw [Over.lift_left, pullback.lift_fst, pullback.lift_snd]
    let q : T.unop ⟶ U := p
    change q * q⁻¹ = 1
    exact mul_inv_cancel q

/-- The constant group scheme `G_S` viewed as a group object in the slice over `S`. -/
noncomputable instance instGrpObjOfOver (S : Scheme.{u}) (G : GrpCat.{u}) :
    GrpObj (Over.mk (toBase (ofOver (baseChange S G).X))) where
  one := Over.homMk (AlgebraicSpace.ofOverMap (η[(baseChange S G).X])) (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  mul :=
    Over.homMk
      (ofOverPullbackHom (baseChange S G).X (baseChange S G).X ≫
        tensorComparison (baseChange S G).X (baseChange S G).X ≫
        AlgebraicSpace.ofOverMap (μ[(baseChange S G).X]))
      (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  inv := Over.homMk (AlgebraicSpace.ofOverMap (ι[(baseChange S G).X])) (by
    calc
      _ = toBase _ := eq_toBase _
      _ = _ := (eq_toBase _).symm)
  one_mul := by
    letI := constantGroup_realizationGrpObj (baseChange S G).X
    exact MonObj.one_mul _
  mul_one := by
    letI := constantGroup_realizationGrpObj (baseChange S G).X
    exact MonObj.mul_one _
  mul_assoc := by
    letI := constantGroup_realizationGrpObj (baseChange S G).X
    exact MonObj.mul_assoc _
  left_inv := by
    letI := constantGroup_realizationGrpObj (baseChange S G).X
    exact GrpObj.left_inv _
  right_inv := by
    letI := constantGroup_realizationGrpObj (baseChange S G).X
    exact GrpObj.right_inv _

/-- The constant group algebraic space `G_B = B ×_S G_S` over an algebraic space `B`. -/
def space {S : Scheme.{u}} (B : AlgebraicSpace S) (G : GrpCat.{u}) :
    GroupAlgebraicSpace B :=
  (Over.pullback (toBase B)).mapGrp.obj
    (.mk (Over.mk (toBase (ofOver (baseChange S G).X))))

/-- The underlying object of `space B G` is the pullback of `G_S` along `toBase B`. -/
theorem space_X {S : Scheme.{u}} (B : AlgebraicSpace S) (G : GrpCat.{u}) :
    (space B G).X =
      (Over.pullback (toBase B)).obj (Over.mk (toBase (ofOver (baseChange S G).X))) :=
  rfl

/-- The underlying algebraic space of `space B G` is the fibre product of the structure maps. -/
theorem space_left {S : Scheme.{u}} (B : AlgebraicSpace S) (G : GrpCat.{u}) :
    (space B G).X.left =
      Limits.pullback (toBase (ofOver (baseChange S G).X)) (toBase B) :=
  rfl

end AlgebraicGeometry.ConstantGroup
