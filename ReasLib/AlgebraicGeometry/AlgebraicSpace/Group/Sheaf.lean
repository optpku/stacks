module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Torsor.Basic
public import ReasLib.AlgebraicGeometry.SheafTorsor.Restriction

/-!
# The sheaf of relative points of a group algebraic space
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

/-- The morphism `ofOver V ⟶ G` over `B` associated to a fibre point. -/
def FiberPoint.asOverHom {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    Over.mk (ofOverMap (overMapHom V) ≫ b) ⟶ G.X :=
  Over.homMk (yonedaEquiv.symm x.val) (by
    apply yonedaEquiv.injective
    change yonedaEquiv ((yonedaEquiv.symm x.val :
      yoneda.obj ((Over.map U.hom).obj V) ⟶ G.X.left.functorOfPoints) ≫ G.X.hom) =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b)
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using x.property)

/-- Multiplication of fibre points uses the multiplication of `G`. -/
def FiberPoint.mul {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x y : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) }) where
  val := yonedaEquiv ((lift (FiberPoint.asOverHom G x) (FiberPoint.asOverHom G y)).left ≫ μ[G.X].left)
  property := by
    change G.X.hom.app _ (yonedaEquiv _) = _
    rw [← yonedaEquiv_comp]
    exact congrArg yonedaEquiv (Over.w
      (lift (FiberPoint.asOverHom G x) (FiberPoint.asOverHom G y) ≫ μ[G.X]))

/-- The identity fibre point is the unit of `G` pulled back along `b`. -/
def FiberPoint.one {U : Over S} {b : ofOver U ⟶ B} (V : Over U.left) :
    ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) }) where
  val :=
    yonedaEquiv
      ((toUnit (Over.mk (ofOverMap (overMapHom V) ≫ b))).left ≫ η[G.X].left)
  property := by
    change G.X.hom.app _ (yonedaEquiv _) = _
    rw [← yonedaEquiv_comp]
    exact congrArg yonedaEquiv (Over.w
      (toUnit (Over.mk (ofOverMap (overMapHom V) ≫ b)) ≫ η[G.X]))

/-- Inversion of fibre points uses the inverse of `G`. -/
def FiberPoint.inv {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) }) where
  val := yonedaEquiv ((FiberPoint.asOverHom G x).left ≫ ι[G.X].left)
  property := by
    change G.X.hom.app _ (yonedaEquiv _) = _
    rw [← yonedaEquiv_comp]
    exact congrArg yonedaEquiv (Over.w (FiberPoint.asOverHom G x ≫ ι[G.X]))

/-- The Yoneda morphism of a product of fibre points is their product in the slice. -/
@[simp]
theorem FiberPoint.asOverHom_mul {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x y : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.asOverHom G (FiberPoint.mul G x y) =
      FiberPoint.asOverHom G x * FiberPoint.asOverHom G y := by
  apply Over.OverMorphism.ext
  exact yonedaEquiv.symm_apply_apply _

/-- The Yoneda morphism of the identity fibre point is the identity group element. -/
@[simp]
theorem FiberPoint.asOverHom_one {U : Over S} {b : ofOver U ⟶ B} (V : Over U.left) :
    FiberPoint.asOverHom G (FiberPoint.one (b := b) G V) = 1 := by
  apply Over.OverMorphism.ext
  exact yonedaEquiv.symm_apply_apply _

/-- The Yoneda morphism of an inverse fibre point is the inverse morphism. -/
@[simp]
theorem FiberPoint.asOverHom_inv {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.asOverHom G (FiberPoint.inv G x) = (FiberPoint.asOverHom G x)⁻¹ := by
  apply Over.OverMorphism.ext
  exact yonedaEquiv.symm_apply_apply _

/-- The morphism associated to a fibre point determines the point. -/
theorem FiberPoint.asOverHom_injective {U : Over S} {b : ofOver U ⟶ B}
    {V : Over U.left} : Function.Injective (FiberPoint.asOverHom G (b := b) (V := V)) := by
  intro x y h
  apply Subtype.ext
  exact yonedaEquiv.symm.injective (congrArg Over.Hom.left h)

/-- Associativity of multiplication of fibre points. -/
theorem FiberPoint.mul_assoc {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x y z : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.mul G (FiberPoint.mul G x y) z =
      FiberPoint.mul G x (FiberPoint.mul G y z) := by
  apply FiberPoint.asOverHom_injective G
  simp only [FiberPoint.asOverHom_mul, _root_.mul_assoc]

/-- Left unit law for fibre points. -/
theorem FiberPoint.one_mul {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.mul G (FiberPoint.one G V) x = x := by
  apply FiberPoint.asOverHom_injective G
  simp only [FiberPoint.asOverHom_mul, FiberPoint.asOverHom_one, _root_.one_mul]

/-- Right unit law for fibre points. -/
theorem FiberPoint.mul_one {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.mul G x (FiberPoint.one G V) = x := by
  apply FiberPoint.asOverHom_injective G
  simp only [FiberPoint.asOverHom_mul, FiberPoint.asOverHom_one, _root_.mul_one]

/-- Left inverse law for fibre points. -/
theorem FiberPoint.inv_mul_cancel {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) :
    FiberPoint.mul G (FiberPoint.inv G x) x = FiberPoint.one G V := by
  apply FiberPoint.asOverHom_injective G
  simp only [FiberPoint.asOverHom_mul, FiberPoint.asOverHom_inv,
    FiberPoint.asOverHom_one, _root_.inv_mul_cancel]

/-- Fibre points of `G` over `b` form a group. -/
@[reducible]
def instGroup_fiberPoint {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left) :
    Group (({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })) where
  mul := FiberPoint.mul G
  one := FiberPoint.one G V
  inv := FiberPoint.inv G
  mul_assoc := FiberPoint.mul_assoc G
  one_mul := FiberPoint.one_mul G
  mul_one := FiberPoint.mul_one G
  inv_mul_cancel := FiberPoint.inv_mul_cancel G

/-- The group of points of the total space lying over the specified base point. -/
def fiberPointGrp {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left) : GrpCat.{u} where
  carrier := ({ val : G.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
      G.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ b) })
  str := instGroup_fiberPoint G b V

/-- The carrier of the group of relative points over a scheme. -/
abbrev FiberPoint {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left) : Type u :=
  fiberPointGrp G b V

/-- A relative group point maps to the prescribed point of the base. -/
theorem FiberPoint.over_b {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (x : FiberPoint G b V) :
    G.X.hom.app (op ((Over.map U.hom).obj V)) x.val =
      yonedaEquiv (ofOverMap (overMapHom V) ≫ b) := x.property

/-- Restriction of the scheme representing a fibre point, as a map over `B`. -/
def fiberSourceMap {U : Over S} (b : ofOver U ⟶ B) {V W : Over U.left} (f : W ⟶ V) :
    Over.mk (ofOverMap (overMapHom W) ≫ b) ⟶
      Over.mk (ofOverMap (overMapHom V) ≫ b) :=
  Over.homMk (ofOverMap ((Over.map U.hom).map f)) (by
    have h : (Over.map U.hom).map f ≫ overMapHom V = overMapHom W :=
      Over.OverMorphism.ext (Over.w f)
    have hcomp : ofOverMap ((Over.map U.hom).map f) ≫ ofOverMap (overMapHom V) =
        ofOverMap (overMapHom W) :=
      (ofOverMap_comp _ _).symm.trans (congrArg ofOverMap h)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ b) hcomp))

/-- Restriction of a fibre point along a morphism of schemes over `U`. -/
def FiberPoint.res {U : Over S} {b : ofOver U ⟶ B} {V W : Over U.left} (f : W ⟶ V)
    (x : FiberPoint G b V) : FiberPoint G b W where
  val := G.X.left.functorOfPoints.map ((Over.map U.hom).map f).op x.val
  property := by
    change G.X.hom.app _ (G.X.left.functorOfPoints.map _ x.val) = _
    calc
      G.X.hom.app _ (G.X.left.functorOfPoints.map _ x.val) =
          B.functorOfPoints.map ((Over.map U.hom).map f).op
            (G.X.hom.app _ x.val) := by
              exact congrArg (fun k ↦ k x.val)
                (G.X.hom.naturality ((Over.map U.hom).map f).op)
      _ = B.functorOfPoints.map ((Over.map U.hom).map f).op
            (yonedaEquiv (ofOverMap (overMapHom V) ≫ b)) := by rw [x.property]
      _ = yonedaEquiv (ofOverMap ((Over.map U.hom).map f) ≫
            (ofOverMap (overMapHom V) ≫ b)) := by
        rw [ofOverMap_eq]
        exact yonedaEquiv_naturality _ _
      _ = yonedaEquiv (ofOverMap (overMapHom W) ≫ b) := by
        have h : (Over.map U.hom).map f ≫ overMapHom V = overMapHom W :=
          Over.OverMorphism.ext (Over.w f)
        have hcomp : ofOverMap ((Over.map U.hom).map f) ≫ ofOverMap (overMapHom V) =
            ofOverMap (overMapHom W) :=
          (ofOverMap_comp _ _).symm.trans (congrArg ofOverMap h)
        exact congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
          (congrArg (fun k ↦ k ≫ b) hcomp))

/-- Restriction corresponds to precomposition on morphisms over `B`. -/
@[simp]
theorem FiberPoint.asOverHom_res {U : Over S} {b : ofOver U ⟶ B} {V W : Over U.left}
    (f : W ⟶ V) (x : FiberPoint G b V) :
    FiberPoint.asOverHom G (FiberPoint.res G f x) =
      fiberSourceMap b f ≫ FiberPoint.asOverHom G x := by
  apply Over.OverMorphism.ext
  exact (yonedaEquiv_symm_naturality_left ((Over.map U.hom).map f)
    G.X.left.functorOfPoints x.val).symm

/-- Restriction of fibre points is a group homomorphism. -/
def FiberPoint.resHom {U : Over S} {b : ofOver U ⟶ B} {V W : Over U.left} (f : W ⟶ V) :
    FiberPoint G b V →* FiberPoint G b W where
  toFun := FiberPoint.res G f
  map_one' := by
    apply FiberPoint.asOverHom_injective G
    change FiberPoint.asOverHom G (FiberPoint.res G f (FiberPoint.one G V)) =
      FiberPoint.asOverHom G (FiberPoint.one G W)
    rw [FiberPoint.asOverHom_res, FiberPoint.asOverHom_one, FiberPoint.asOverHom_one]
    exact MonObj.comp_one _
  map_mul' := by
    intro x y
    apply FiberPoint.asOverHom_injective G
    change FiberPoint.asOverHom G (FiberPoint.res G f (FiberPoint.mul G x y)) =
      FiberPoint.asOverHom G (FiberPoint.mul G (FiberPoint.res G f x) (FiberPoint.res G f y))
    simp only [FiberPoint.asOverHom_res, FiberPoint.asOverHom_mul]
    exact MonObj.comp_mul _ _ _

/-- The group-valued presheaf of points of `U ×_{b,ℬ} 𝒢`. -/
def baseChangePresheaf {U : Over S} (b : ofOver U ⟶ B) :
    (Over U.left)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := fiberPointGrp G b V.unop
  map {V W} f := ConcreteCategory.ofHom (C := GrpCat) (FiberPoint.resHom G f.unop)
  map_id := by
    intro V
    ext x
    change FiberPoint.res G (𝟙 V.unop) x = x
    apply Subtype.ext
    simp [FiberPoint.res]
  map_comp := by
    intro V W Z f g
    ext x
    change FiberPoint.res G (g.unop ≫ f.unop) x =
      FiberPoint.res G g.unop (FiberPoint.res G f.unop x)
    apply Subtype.ext
    simp [FiberPoint.res]

/-- The group-valued presheaf of points of `U ×_{b,ℬ} 𝒢` is an fppf sheaf. -/
theorem baseChangePresheaf_isSheaf {U : Over S} (b : ofOver U ⟶ B) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) (baseChangePresheaf G b) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  let Q := (SheafTorsors.restrict U).obj
    (⟨G.X.left.functorOfPoints, G.X.left.isSheaf⟩ :
      Sheaf (Scheme.fppfTopology.over S) (Type u))
  let B' := (SheafTorsors.restrict U).obj
    (⟨B.functorOfPoints, B.isSheaf⟩ : Sheaf (Scheme.fppfTopology.over S) (Type u))
  have hQ := (isSheaf_iff_isSheaf_of_type _ Q.obj).1 Q.property
  have hB := (isSheaf_iff_isSheaf_of_type _ B'.obj).1 B'.property
  intro V R hR x hx
  let q : Presieve.FamilyOfElements Q.obj R.arrows :=
    fun W a ha ↦ (x a ha).val
  have hq : q.Compatible := by
    intro W₁ W₂ Z a₁ a₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg (fun z ↦ z.val) (hx a₁ a₂ hf₁ hf₂ h)
  obtain ⟨t, ht, huniq⟩ := hQ R hR q hq
  have hb : G.X.hom.app (op ((Over.map U.hom).obj V)) t =
      yonedaEquiv (F := B.functorOfPoints) (ofOverMap (overMapHom V) ≫ b) := by
    apply (hB R hR).isSeparatedFor.ext
    intro W a ha
    change B.functorOfPoints.map ((Over.map U.hom).map a).op
        (G.X.hom.app (op ((Over.map U.hom).obj V)) t) =
      B.functorOfPoints.map ((Over.map U.hom).map a).op
        (yonedaEquiv (F := B.functorOfPoints)
          (ofOverMap (overMapHom V) ≫ b))
    calc
      _ = G.X.hom.app (op ((Over.map U.hom).obj W))
          (G.X.left.functorOfPoints.map ((Over.map U.hom).map a).op t) :=
        (NatTrans.naturality_apply _ _ _).symm
      _ = G.X.hom.app (op ((Over.map U.hom).obj W)) (x a ha).val :=
        congrArg _ (ht a ha)
      _ = yonedaEquiv (F := B.functorOfPoints)
          (ofOverMap (overMapHom W) ≫ b) := (x a ha).property
      _ = _ := by
        rw [yonedaEquiv_naturality]
        congr 1
        change ofOverMap (overMapHom W) ≫ b =
          ofOverMap ((Over.map U.hom).map a) ≫ ofOverMap (overMapHom V) ≫ b
        rw [← Category.assoc, ← ofOverMap_comp]
        have h : (Over.map U.hom).map a ≫ overMapHom V = overMapHom W :=
          Over.OverMorphism.ext (Over.w a)
        rw [h]
  refine ⟨⟨t, hb⟩, ?_, ?_⟩
  · intro W a ha
    apply Subtype.ext
    exact ht a ha
  · intro y hy
    apply Subtype.ext
    apply huniq y.val
    intro W a ha
    exact congrArg (fun z ↦ z.val) (hy a ha)

/-- The fppf sheaf of groups `U ×_{b,ℬ} 𝒢` on `(Sch/U)_fppf`. -/
def baseChangeGroupSheaf {U : Over S} (b : ofOver U ⟶ B) :
    Sheaf (Scheme.fppfTopology.over U.left) GrpCat.{u} where
  obj := baseChangePresheaf G b
  property := baseChangePresheaf_isSheaf G b

/-- The underlying group-valued presheaf of `baseChangeGroupSheaf` is
`baseChangePresheaf`. -/
theorem baseChangeGroupSheaf_obj {U : Over S} (b : ofOver U ⟶ B) :
    (baseChangeGroupSheaf G b).obj = baseChangePresheaf G b := rfl

/-- Naturality of the equation defining a fibre of the points functor. -/
theorem fiberPoint_reindex_over {T T' : Over S} (k : T' ⟶ T)
    (a : ofOver T ⟶ B)
    (x : { val : G.X.left.functorOfPoints.obj (op T) //
      G.X.hom.app (op T) val = yonedaEquiv a }) :
    G.X.hom.app (op T') (G.X.left.functorOfPoints.map k.op x.val) =
      yonedaEquiv (ofOverMap k ≫ a) := by
  calc
    _ = B.functorOfPoints.map k.op (G.X.hom.app (op T) x.val) :=
      NatTrans.naturality_apply G.X.hom k.op x.val
    _ = B.functorOfPoints.map k.op (yonedaEquiv a) :=
      congrArg (fun z ↦ B.functorOfPoints.map k.op z) x.property
    _ = yonedaEquiv (ofOverMap k ≫ a) := yonedaEquiv_naturality a k

/-- Group sections of `U ×_{b,ℬ} 𝒢` and of `U' ×_{b',ℬ} 𝒢` agree after inverse
image along `f`. -/
def groupMulEquiv {U U' : Over S} (f : U ⟶ U') (b' : ofOver U' ⟶ B)
    (V : Over U.left) :
    FiberPoint G (ofOverMap f ≫ b') V ≃*
      FiberPoint G b' ((Over.map f.left).obj V) where
  toEquiv :=
    { toFun x :=
        { val := G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op x.val
          property := by
            have hn := fiberPoint_reindex_over G (baseOverIso f V).symm.hom _ x
            apply hn.trans
            apply congrArg yonedaEquiv
            have h : (baseOverIso f V).symm.hom ≫ overMapHom V ≫ f =
                overMapHom ((Over.map f.left).obj V) := by
              apply Over.OverMorphism.ext
              simp [baseOverIso, overMapHom]
            have hh := congrArg (fun k ↦ ofOverMap k ≫ b') h
            simp only [ofOverMap_comp, Category.assoc] at hh
            exact hh }
      invFun x :=
        { val := G.X.left.functorOfPoints.map (baseOverIso f V).hom.op x.val
          property := by
            have hn := fiberPoint_reindex_over G (baseOverIso f V).hom _ x
            apply hn.trans
            apply congrArg yonedaEquiv
            have h : (baseOverIso f V).hom ≫
                overMapHom ((Over.map f.left).obj V) = overMapHom V ≫ f := by
              apply Over.OverMorphism.ext
              simp [baseOverIso, overMapHom]
            have hh := congrArg (fun k ↦ ofOverMap k ≫ b') h
            simp only [ofOverMap_comp, Category.assoc] at hh
            exact hh }
      left_inv x := by
        apply Subtype.ext
        change G.X.left.functorOfPoints.map (baseOverIso f V).hom.op
          (G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op x.val) = x.val
        rw [← types_comp_apply, ← Functor.map_comp]
        simp
      right_inv x := by
        apply Subtype.ext
        change G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op
          (G.X.left.functorOfPoints.map (baseOverIso f V).hom.op x.val) = x.val
        rw [← types_comp_apply, ← Functor.map_comp]
        simp }
  map_mul' := by
    intro x y
    apply FiberPoint.asOverHom_injective G
    let a := (baseOverIso f V).inv
    have hbase :
        ofOverMap a ≫ ofOverMap (overMapHom V) ≫ (ofOverMap f ≫ b') =
          ofOverMap (overMapHom ((Over.map f.left).obj V)) ≫ b' := by
      have h : a ≫ overMapHom V ≫ f = overMapHom ((Over.map f.left).obj V) := by
        apply Over.OverMorphism.ext
        simp [a, baseOverIso, overMapHom]
      have hh := congrArg (fun k ↦ ofOverMap k ≫ b') h
      simpa only [ofOverMap_comp, Category.assoc] using hh
    let r :
        Over.mk (ofOverMap (overMapHom ((Over.map f.left).obj V)) ≫ b') ⟶
          Over.mk (ofOverMap (overMapHom V) ≫ (ofOverMap f ≫ b')) :=
      Over.homMk (ofOverMap a) hbase
    let φ : FiberPoint G (ofOverMap f ≫ b') V →
        { val : G.X.left.functorOfPoints.obj
            (op ((Over.map U'.hom).obj ((Over.map f.left).obj V))) //
          G.X.hom.app (op ((Over.map U'.hom).obj ((Over.map f.left).obj V))) val =
            yonedaEquiv
              (ofOverMap (overMapHom ((Over.map f.left).obj V)) ≫ b') } := fun z =>
      { val := G.X.left.functorOfPoints.map a.op z.val
        property := by
          have hn := fiberPoint_reindex_over G a _ z
          apply hn.trans
          apply congrArg yonedaEquiv
          have h : a ≫ overMapHom V ≫ f =
              overMapHom ((Over.map f.left).obj V) := by
            apply Over.OverMorphism.ext
            simp [a, baseOverIso, overMapHom]
          have hh := congrArg (fun k ↦ ofOverMap k ≫ b') h
          simp only [ofOverMap_comp, Category.assoc] at hh
          exact hh }
    have hn (z : FiberPoint G (ofOverMap f ≫ b') V) :
        FiberPoint.asOverHom G (φ z) =
          r ≫ FiberPoint.asOverHom G z := by
      apply Over.OverMorphism.ext
      change yonedaEquiv.symm
          (G.X.left.functorOfPoints.map a.op z.val) =
        r.left ≫ yonedaEquiv.symm z.val
      rw [← yonedaEquiv_symm_naturality_left]
      rfl
    change FiberPoint.asOverHom G (φ (FiberPoint.mul G x y)) = _
    rw [hn, FiberPoint.asOverHom_mul, MonObj.comp_mul]
    rw [← hn x, ← hn y]
    change FiberPoint.asOverHom G (φ x) * FiberPoint.asOverHom G (φ y) =
      FiberPoint.asOverHom G (FiberPoint.mul G (φ x) (φ y))
    rw [FiberPoint.asOverHom_mul]

/-- Transport a fibre point along an equality of morphisms to `B`. -/
def FiberPoint.transport {U : Over S} {b b' : ofOver U ⟶ B} (h : b = b')
    {V : Over U.left} (x : FiberPoint G b V) : FiberPoint G b' V :=
  h ▸ x

end AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors
