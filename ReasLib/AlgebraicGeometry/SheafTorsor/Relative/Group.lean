module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.SheafTorsor.Restriction

/-!
# Group objects in the slice of fppf sheaves

A group object of `Sh((Sch/S)_fppf)/ℬ` is an internal group in `Over ℬ`. Fibrewise
sections of `U ×_{b,ℬ} 𝒢` are points of `𝒢` over `V → U` lying over `b|_V`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory
open AlgebraicGeometry.SheafTorsors (inverseImageGrp)
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.SheafTorsorsOver

/-- The slice of fppf sheaves over `ℬ` carries its canonical Cartesian monoidal
structure, given by fibre products over `ℬ`. -/
noncomputable instance instCartesianMonoidalCategoryOver
    {S : Scheme.{u}} (ℬ : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    CartesianMonoidalCategory (Over ℬ) :=
  Over.cartesianMonoidalCategory ℬ

variable {S : Scheme.{u}} {ℬ : Sheaf (Scheme.fppfTopology.over S) (Type u)}

/-- The morphism `(Over.map U.hom).obj V ⟶ U` induced by the structure map of `V`. -/
def overMapHom {U : Over S} (V : Over U.left) :
    (Over.map U.hom).obj V ⟶ U :=
  Over.homMk V.hom rfl

/-- The sheaf morphism `y(V) ⟶ ℬ` obtained by restricting the section `b` along
`V → U`. -/
def restrictSection {U : Over S} (b : ℬ.obj.obj (op U)) (V : Over U.left) :
    (Scheme.fppfTopology.over S).yoneda.obj ((Over.map U.hom).obj V) ⟶ ℬ :=
  (Scheme.fppfTopology.over S).yonedaEquiv.symm (ℬ.obj.map (overMapHom V).op b)

/-- Composing `V → U → S` or `V → U → U' → S` yields the same object of `Over S`. -/
def baseOverIso {U U' : Over S} (f : U ⟶ U') (V : Over U.left) :
    (Over.map U.hom).obj V ≅ (Over.map U'.hom).obj ((Over.map f.left).obj V) :=
  Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans
      ((Category.assoc V.hom f.left U'.hom).trans
        (congrArg (fun t ↦ V.hom ≫ t) (Over.w f))))

variable (𝒢 : Grp (Over ℬ))

/-- A scheme-valued point of `𝒢` over `V → U` lying over the section `b` of `ℬ`. -/
structure FiberPoint {U : Over S} (b : ℬ.obj.obj (op U)) (V : Over U.left) where
  /-- The underlying section of the total sheaf of `𝒢`. -/
  val : 𝒢.X.left.obj.obj (op ((Over.map U.hom).obj V))
  /-- The point lies over `b` restricted to `V`. -/
  over_b :
    𝒢.X.hom.hom.app (op ((Over.map U.hom).obj V)) val =
      ℬ.obj.map (overMapHom V).op b

/-- Fibre points are determined by their underlying section. -/
@[ext]
theorem FiberPoint.ext {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    {x y : FiberPoint 𝒢 b V} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The morphism `y(V) ⟶ 𝒢` over `ℬ` associated to a fibre point. -/
def FiberPoint.asOverHom {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x : FiberPoint 𝒢 b V) :
    Over.mk (restrictSection b V) ⟶ 𝒢.X :=
  Over.homMk ((Scheme.fppfTopology.over S).yonedaEquiv.symm x.val) (by
    apply (Scheme.fppfTopology.over S).yonedaEquiv.injective
    change (Scheme.fppfTopology.over S).yonedaEquiv
      ((Scheme.fppfTopology.over S).yonedaEquiv.symm x.val ≫ 𝒢.X.hom) =
      (Scheme.fppfTopology.over S).yonedaEquiv
        ((Scheme.fppfTopology.over S).yonedaEquiv.symm _)
    erw [GrothendieckTopology.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact x.over_b)

/-- The Yoneda section of a morphism over `ℬ` lies in the specified fibre. -/
theorem FiberPoint.over_yonedaEquiv {U : Over S} {b : ℬ.obj.obj (op U)}
    {V : Over U.left} (h : Over.mk (restrictSection b V) ⟶ 𝒢.X) :
    𝒢.X.hom.hom.app (op ((Over.map U.hom).obj V))
        ((Scheme.fppfTopology.over S).yonedaEquiv h.left) =
      ℬ.obj.map (overMapHom V).op b := by
  calc
    _ = (Scheme.fppfTopology.over S).yonedaEquiv (h.left ≫ 𝒢.X.hom) :=
      (GrothendieckTopology.yonedaEquiv_comp _ _ _).symm
    _ = (Scheme.fppfTopology.over S).yonedaEquiv (restrictSection b V) :=
      congrArg _ (Over.w h)
    _ = _ := (Scheme.fppfTopology.over S).yonedaEquiv.apply_symm_apply _

/-- Multiplication of fibre points uses the multiplication of `𝒢`. -/
def FiberPoint.mul {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x y : FiberPoint 𝒢 b V) : FiberPoint 𝒢 b V where
  val :=
    (Scheme.fppfTopology.over S).yonedaEquiv
      ((lift x.asOverHom y.asOverHom).left ≫ μ[𝒢.X].left)
  over_b := FiberPoint.over_yonedaEquiv 𝒢 (lift x.asOverHom y.asOverHom ≫ μ[𝒢.X])

/-- The identity fibre point is the unit of `𝒢` pulled back along `b`. -/
def FiberPoint.one {U : Over S} {b : ℬ.obj.obj (op U)} (V : Over U.left) :
    FiberPoint 𝒢 b V where
  val :=
    (Scheme.fppfTopology.over S).yonedaEquiv
      ((toUnit (Over.mk (restrictSection b V))).left ≫ η[𝒢.X].left)
  over_b := FiberPoint.over_yonedaEquiv 𝒢 (toUnit (Over.mk (restrictSection b V)) ≫ η[𝒢.X])

/-- Inversion of fibre points uses the inverse of `𝒢`. -/
def FiberPoint.inv {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x : FiberPoint 𝒢 b V) : FiberPoint 𝒢 b V where
  val :=
    (Scheme.fppfTopology.over S).yonedaEquiv (x.asOverHom.left ≫ ι[𝒢.X].left)
  over_b := FiberPoint.over_yonedaEquiv 𝒢 (x.asOverHom ≫ ι[𝒢.X])

/-- Passing from fibre points to morphisms over `ℬ` is injective. -/
theorem FiberPoint.asOverHom_injective {U : Over S} {b : ℬ.obj.obj (op U)}
    {V : Over U.left} : Function.Injective (FiberPoint.asOverHom 𝒢 (b := b) (V := V)) := by
  intro x y h
  apply FiberPoint.ext
  have h' := congrArg (fun t : Over.mk (restrictSection b V) ⟶ 𝒢.X ↦
    (Scheme.fppfTopology.over S).yonedaEquiv t.left) h
  simpa [FiberPoint.asOverHom] using h'

/-- The Yoneda description respects multiplication. -/
@[simp]
theorem FiberPoint.asOverHom_mul {U : Over S} {b : ℬ.obj.obj (op U)}
    {V : Over U.left} (x y : FiberPoint 𝒢 b V) :
    (FiberPoint.mul 𝒢 x y).asOverHom = x.asOverHom * y.asOverHom := by
  apply Over.OverMorphism.ext
  exact (Scheme.fppfTopology.over S).yonedaEquiv.symm_apply_apply _

/-- The Yoneda description respects the identity. -/
@[simp]
theorem FiberPoint.asOverHom_one {U : Over S} {b : ℬ.obj.obj (op U)}
    (V : Over U.left) :
    (FiberPoint.one 𝒢 (b := b) V).asOverHom = 1 := by
  apply Over.OverMorphism.ext
  exact (Scheme.fppfTopology.over S).yonedaEquiv.symm_apply_apply _

/-- The Yoneda description respects inversion. -/
@[simp]
theorem FiberPoint.asOverHom_inv {U : Over S} {b : ℬ.obj.obj (op U)}
    {V : Over U.left} (x : FiberPoint 𝒢 b V) :
    (FiberPoint.inv 𝒢 x).asOverHom = x.asOverHom⁻¹ := by
  apply Over.OverMorphism.ext
  exact (Scheme.fppfTopology.over S).yonedaEquiv.symm_apply_apply _

/-- Multiplication of fibre points is associative. -/
theorem FiberPoint.mul_assoc {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x y z : FiberPoint 𝒢 b V) :
    FiberPoint.mul 𝒢 (FiberPoint.mul 𝒢 x y) z =
      FiberPoint.mul 𝒢 x (FiberPoint.mul 𝒢 y z) := by
  apply FiberPoint.asOverHom_injective 𝒢
  simp [_root_.mul_assoc]

/-- Left unit law for fibre points. -/
theorem FiberPoint.one_mul {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x : FiberPoint 𝒢 b V) :
    FiberPoint.mul 𝒢 (FiberPoint.one 𝒢 V) x = x := by
  apply FiberPoint.asOverHom_injective 𝒢
  simp

/-- Right unit law for fibre points. -/
theorem FiberPoint.mul_one {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x : FiberPoint 𝒢 b V) :
    FiberPoint.mul 𝒢 x (FiberPoint.one 𝒢 V) = x := by
  apply FiberPoint.asOverHom_injective 𝒢
  simp

/-- Left inverse law for fibre points. -/
theorem FiberPoint.inv_mul_cancel {U : Over S} {b : ℬ.obj.obj (op U)} {V : Over U.left}
    (x : FiberPoint 𝒢 b V) :
    FiberPoint.mul 𝒢 (FiberPoint.inv 𝒢 x) x = FiberPoint.one 𝒢 V := by
  apply FiberPoint.asOverHom_injective 𝒢
  simp

/-- The bundled group of fibre points of `𝒢` over `b`, with its internal group operations. -/
def fiberPointGroup {U : Over S} (b : ℬ.obj.obj (op U)) (V : Over U.left) :
    GrpCat.{u} where
  carrier := FiberPoint 𝒢 b V
  str :=
    { mul := FiberPoint.mul 𝒢
      one := FiberPoint.one 𝒢 V
      inv := FiberPoint.inv 𝒢
      mul_assoc := FiberPoint.mul_assoc 𝒢
      one_mul := FiberPoint.one_mul 𝒢
      mul_one := FiberPoint.mul_one 𝒢
      inv_mul_cancel := FiberPoint.inv_mul_cancel 𝒢 }

/-- Restriction of a fibre point along a morphism of schemes over `U`. -/
def FiberPoint.res {U : Over S} {b : ℬ.obj.obj (op U)} {V W : Over U.left} (f : W ⟶ V)
    (x : FiberPoint 𝒢 b V) : FiberPoint 𝒢 b W where
  val := 𝒢.X.left.obj.map ((Over.map U.hom).map f).op x.val
  over_b := by
    erw [NatTrans.naturality_apply 𝒢.X.hom.hom ((Over.map U.hom).map f).op x.val]
    rw [x.over_b, ← Functor.map_comp_apply]
    apply ConcreteCategory.congr_hom
    apply ℬ.obj.congr_map
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change f.left ≫ V.hom = W.hom
    exact Over.w f

/-- The section of `ℬ` commutes with restriction on schemes over `U`. -/
theorem restrictSection_naturality {U : Over S} (b : ℬ.obj.obj (op U))
    {V W : Over U.left} (f : W ⟶ V) :
    (Scheme.fppfTopology.over S).yoneda.map ((Over.map U.hom).map f) ≫
      restrictSection b V = restrictSection b W := by
  unfold restrictSection
  rw [GrothendieckTopology.yonedaEquiv_symm_naturality_left,
    ← Functor.map_comp_apply]
  apply congrArg (Scheme.fppfTopology.over S).yonedaEquiv.symm
  apply ConcreteCategory.congr_hom
  apply ℬ.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  exact Over.w f

/-- Restriction of fibre points is precomposition under Yoneda. -/
theorem FiberPoint.asOverHom_res {U : Over S} {b : ℬ.obj.obj (op U)}
    {V W : Over U.left} (f : W ⟶ V) (x : FiberPoint 𝒢 b V) :
    (FiberPoint.res 𝒢 f x).asOverHom =
      Over.homMk ((Scheme.fppfTopology.over S).yoneda.map ((Over.map U.hom).map f))
        (restrictSection_naturality b f) ≫ x.asOverHom := by
  apply Over.OverMorphism.ext
  exact (GrothendieckTopology.yonedaEquiv_symm_naturality_left _ _ _ _).symm

/-- Restriction of fibre points is a group homomorphism. -/
def FiberPoint.resHom {U : Over S} {b : ℬ.obj.obj (op U)} {V W : Over U.left} (f : W ⟶ V) :
    fiberPointGroup 𝒢 b V →* fiberPointGroup 𝒢 b W where
  toFun := FiberPoint.res 𝒢 f
  map_one' := by
    change FiberPoint.res 𝒢 f (FiberPoint.one 𝒢 V) = FiberPoint.one 𝒢 W
    apply FiberPoint.asOverHom_injective 𝒢
    rw [FiberPoint.asOverHom_res, FiberPoint.asOverHom_one, FiberPoint.asOverHom_one]
    exact MonObj.comp_one _
  map_mul' := by
    intro x y
    change FiberPoint.res 𝒢 f (FiberPoint.mul 𝒢 x y) =
      FiberPoint.mul 𝒢 (FiberPoint.res 𝒢 f x) (FiberPoint.res 𝒢 f y)
    apply FiberPoint.asOverHom_injective 𝒢
    rw [FiberPoint.asOverHom_res, FiberPoint.asOverHom_mul,
      FiberPoint.asOverHom_mul, FiberPoint.asOverHom_res, FiberPoint.asOverHom_res]
    exact MonObj.comp_mul _ _ _

/-- The group-valued presheaf of points of `U ×_{b,ℬ} 𝒢`. -/
def baseChangePresheaf {U : Over S} (b : ℬ.obj.obj (op U)) :
    (Over U.left)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := fiberPointGroup 𝒢 b V.unop
  map {V W} f := ConcreteCategory.ofHom (C := GrpCat) (FiberPoint.resHom 𝒢 f.unop)
  map_id := by
    intro V
    ext x
    apply FiberPoint.ext
    simp [FiberPoint.resHom, FiberPoint.res]
  map_comp := by
    intro V W Z f g
    ext x
    apply FiberPoint.ext
    simp [FiberPoint.resHom, FiberPoint.res]

/-- The group-valued presheaf of points of `U ×_{b,ℬ} 𝒢` is an fppf sheaf. -/
theorem baseChangePresheaf_isSheaf {U : Over S} (b : ℬ.obj.obj (op U)) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) (baseChangePresheaf 𝒢 b) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  let Q := (SheafTorsors.restrict U).obj 𝒢.X.left
  let B := (SheafTorsors.restrict U).obj ℬ
  have hQ := (isSheaf_iff_isSheaf_of_type _ Q.obj).1 Q.property
  have hB := (isSheaf_iff_isSheaf_of_type _ B.obj).1 B.property
  intro V R hR x hx
  let q : Presieve.FamilyOfElements Q.obj R.arrows := fun W a ha ↦ (x a ha).val
  have hq : q.Compatible := by
    intro W₁ W₂ Z a₁ a₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg FiberPoint.val (hx a₁ a₂ hf₁ hf₂ h)
  obtain ⟨t, ht, huniq⟩ := hQ R hR q hq
  have hb : 𝒢.X.hom.hom.app (op ((Over.map U.hom).obj V)) t =
      ℬ.obj.map (overMapHom V).op b := by
    apply (hB R hR).isSeparatedFor.ext
    intro W a ha
    change ℬ.obj.map ((Over.map U.hom).map a).op
        (𝒢.X.hom.hom.app (op ((Over.map U.hom).obj V)) t) =
      ℬ.obj.map ((Over.map U.hom).map a).op (ℬ.obj.map (overMapHom V).op b)
    calc
      _ = 𝒢.X.hom.hom.app (op ((Over.map U.hom).obj W))
          (𝒢.X.left.obj.map ((Over.map U.hom).map a).op t) :=
        (NatTrans.naturality_apply _ _ _).symm
      _ = 𝒢.X.hom.hom.app (op ((Over.map U.hom).obj W)) (x a ha).val :=
        congrArg _ (ht a ha)
      _ = ℬ.obj.map (overMapHom W).op b := (x a ha).over_b
      _ = _ := by
        rw [← Functor.map_comp_apply]
        apply ConcreteCategory.congr_hom
        apply ℬ.obj.congr_map
        apply Quiver.Hom.unop_inj
        apply Over.OverMorphism.ext
        exact (Over.w a).symm
  refine ⟨⟨t, hb⟩, ?_, ?_⟩
  · intro W a ha
    apply FiberPoint.ext
    exact ht a ha
  · intro y hy
    apply FiberPoint.ext
    apply huniq y.val
    intro W a ha
    exact congrArg FiberPoint.val (hy a ha)

/-- The fppf sheaf of groups `U ×_{b,ℬ} 𝒢` on `(Sch/U)_fppf`. -/
def baseChangeGroupSheaf {U : Over S} (b : ℬ.obj.obj (op U)) :
    Sheaf (Scheme.fppfTopology.over U.left) GrpCat.{u} where
  obj := baseChangePresheaf 𝒢 b
  property := baseChangePresheaf_isSheaf 𝒢 b

/-- The underlying group-valued presheaf of `baseChangeGroupSheaf` is
`baseChangePresheaf`. -/
theorem baseChangeGroupSheaf_obj {U : Over S} (b : ℬ.obj.obj (op U)) :
    (baseChangeGroupSheaf 𝒢 b).obj = baseChangePresheaf 𝒢 b := rfl

/-- A map of sections induced by Yoneda is precomposition in the slice. -/
theorem FiberPoint.asOverHom_naturality {U U' : Over S}
    {b : ℬ.obj.obj (op U)} {b' : ℬ.obj.obj (op U')}
    {V : Over U.left} {W : Over U'.left}
    (a : (Over.map U'.hom).obj W ⟶ (Over.map U.hom).obj V)
    (r : Over.mk (restrictSection b' W) ⟶ Over.mk (restrictSection b V))
    (hr : r.left = (Scheme.fppfTopology.over S).yoneda.map a)
    (x : FiberPoint 𝒢 b V) (y : FiberPoint 𝒢 b' W)
    (hy : y.val = 𝒢.X.left.obj.map a.op x.val) :
    y.asOverHom = r ≫ x.asOverHom := by
  apply Over.OverMorphism.ext
  change (Scheme.fppfTopology.over S).yonedaEquiv.symm y.val =
    r.left ≫ (Scheme.fppfTopology.over S).yonedaEquiv.symm x.val
  rw [hy, hr]
  exact (GrothendieckTopology.yonedaEquiv_symm_naturality_left _ _ _ _).symm

/-- Group sections of `U ×_{b,ℬ} 𝒢` and of `U' ×_{b',ℬ} 𝒢` agree after inverse
image along `f`. -/
def groupMulEquiv {U U' : Over S} (f : U ⟶ U') (b' : ℬ.obj.obj (op U'))
    (V : Over U.left) :
    fiberPointGroup 𝒢 (ℬ.obj.map f.op b') V ≃*
      fiberPointGroup 𝒢 b' ((Over.map f.left).obj V) where
  toEquiv :=
    { toFun x :=
        { val := 𝒢.X.left.obj.map (baseOverIso f V).symm.hom.op x.val
          over_b := by
            erw [NatTrans.naturality_apply]
            rw [x.over_b, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
            apply ConcreteCategory.congr_hom
            apply ℬ.obj.congr_map
            apply Quiver.Hom.unop_inj
            apply Over.OverMorphism.ext
            change (𝟙 V.left ≫ V.hom) ≫ f.left = V.hom ≫ f.left
            simp }
      invFun x :=
        { val := 𝒢.X.left.obj.map (baseOverIso f V).hom.op x.val
          over_b := by
            erw [NatTrans.naturality_apply]
            rw [x.over_b, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
            apply ConcreteCategory.congr_hom
            apply ℬ.obj.congr_map
            apply Quiver.Hom.unop_inj
            apply Over.OverMorphism.ext
            change 𝟙 V.left ≫ (V.hom ≫ f.left) = V.hom ≫ f.left
            simp }
      left_inv := by
        intro x
        apply FiberPoint.ext
        simp [← Functor.map_comp_apply]
      right_inv := by
        intro x
        apply FiberPoint.ext
        simp [← Functor.map_comp_apply] }
  map_mul' := by
    intro x y
    apply FiberPoint.asOverHom_injective 𝒢
    let a := (baseOverIso f V).inv
    have hbase :
        (Scheme.fppfTopology.over S).yoneda.map a ≫
            restrictSection (ℬ.obj.map f.op b') V =
          restrictSection b' ((Over.map f.left).obj V) := by
      unfold restrictSection
      rw [GrothendieckTopology.yonedaEquiv_symm_naturality_left,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      apply congrArg (Scheme.fppfTopology.over S).yonedaEquiv.symm
      apply ConcreteCategory.congr_hom
      apply ℬ.obj.congr_map
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      change (𝟙 V.left ≫ V.hom) ≫ f.left = V.hom ≫ f.left
      simp
    let r : Over.mk (restrictSection b' ((Over.map f.left).obj V)) ⟶
        Over.mk (restrictSection (ℬ.obj.map f.op b') V) :=
      Over.homMk ((Scheme.fppfTopology.over S).yoneda.map a) hbase
    calc
      _ = r ≫ (FiberPoint.mul 𝒢 x y).asOverHom :=
        FiberPoint.asOverHom_naturality 𝒢 a r rfl _ _ rfl
      _ = (r ≫ x.asOverHom) * (r ≫ y.asOverHom) := by
        rw [FiberPoint.asOverHom_mul, MonObj.comp_mul]
      _ = _ := by
        erw [FiberPoint.asOverHom_mul]
        congr 1
        · exact (FiberPoint.asOverHom_naturality 𝒢 a r rfl x _ rfl).symm
        · exact (FiberPoint.asOverHom_naturality 𝒢 a r rfl y _ rfl).symm

/-- Transport a fibre point along an equality of sections of `ℬ`. -/
def FiberPoint.transport {U : Over S} {b b' : ℬ.obj.obj (op U)} (h : b = b')
    {V : Over U.left} (x : FiberPoint 𝒢 b V) : FiberPoint 𝒢 b' V :=
  h ▸ x

/-- Transport of a fibre point does not change its underlying section. -/
@[simp]
theorem FiberPoint.transport_val {U : Over S} {b b' : ℬ.obj.obj (op U)} (h : b = b')
    {V : Over U.left} (x : FiberPoint 𝒢 b V) :
    (FiberPoint.transport 𝒢 h x).val = x.val := by
  cases h
  rfl

/-- Inverse image of the underlying group-valued presheaf of
`U' ×_{b',ℬ} 𝒢` along `f : U ⟶ U'` is the presheaf of
`U ×_{b'∘f,ℬ} 𝒢`. -/
def baseChangeIso_presheaf {U U' : Over S} (f : U ⟶ U') (b' : ℬ.obj.obj (op U')) :
    ((inverseImageGrp f).obj (baseChangeGroupSheaf 𝒢 b')).obj ≅
      (baseChangeGroupSheaf 𝒢 (ℬ.obj.map f.op b')).obj where
  hom :=
    { app := fun V ↦ ConcreteCategory.ofHom (C := GrpCat)
        (groupMulEquiv 𝒢 f b' V.unop).symm.toMonoidHom
      naturality := by
        intro V W a
        ext x
        apply FiberPoint.ext
        change 𝒢.X.left.obj.map _ (𝒢.X.left.obj.map _ x.val) =
          𝒢.X.left.obj.map _ (𝒢.X.left.obj.map _ x.val)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        apply ConcreteCategory.congr_hom
        apply 𝒢.X.left.obj.congr_map
        apply Quiver.Hom.unop_inj
        apply Over.OverMorphism.ext
        change 𝟙 W.unop.left ≫ a.unop.left = a.unop.left ≫ 𝟙 V.unop.left
        simp }
  inv :=
    { app := fun V ↦ ConcreteCategory.ofHom (C := GrpCat)
        (groupMulEquiv 𝒢 f b' V.unop).toMonoidHom
      naturality := by
        intro V W a
        ext x
        apply FiberPoint.ext
        change 𝒢.X.left.obj.map _ (𝒢.X.left.obj.map _ x.val) =
          𝒢.X.left.obj.map _ (𝒢.X.left.obj.map _ x.val)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        apply ConcreteCategory.congr_hom
        apply 𝒢.X.left.obj.congr_map
        apply Quiver.Hom.unop_inj
        apply Over.OverMorphism.ext
        change 𝟙 W.unop.left ≫ a.unop.left = a.unop.left ≫ 𝟙 V.unop.left
        simp }
  hom_inv_id := by
    ext V x
    exact (groupMulEquiv 𝒢 f b' V.unop).apply_symm_apply x
  inv_hom_id := by
    ext V x
    exact (groupMulEquiv 𝒢 f b' V.unop).symm_apply_apply x

/-- Inverse image of `U' ×_{b',ℬ} 𝒢` along `f : U ⟶ U'` is
`U ×_{b'∘f,ℬ} 𝒢`. -/
def baseChangeIso {U U' : Over S} (f : U ⟶ U') (b' : ℬ.obj.obj (op U')) :
    (inverseImageGrp f).obj (baseChangeGroupSheaf 𝒢 b') ≅
      baseChangeGroupSheaf 𝒢 (ℬ.obj.map f.op b') where
  hom := Sheaf.homEquiv.symm (baseChangeIso_presheaf 𝒢 f b').hom
  inv := Sheaf.homEquiv.symm (baseChangeIso_presheaf 𝒢 f b').inv
  hom_inv_id := by
    apply Sheaf.hom_ext
    exact (baseChangeIso_presheaf 𝒢 f b').hom_inv_id
  inv_hom_id := by
    apply Sheaf.hom_ext
    exact (baseChangeIso_presheaf 𝒢 f b').inv_hom_id

end AlgebraicGeometry.SheafTorsorsOver
