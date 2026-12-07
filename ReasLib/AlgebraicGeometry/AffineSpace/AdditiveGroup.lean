module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-!
# The additive group structure on affine space

Affine space over a scheme is a commutative group object under coordinatewise addition.
This module gives the structure maps explicitly and records their compatibility with base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

namespace AlgebraicGeometry.AffineSpace

universe u

/-- The underlying scheme map of the zero section of affine space. -/
def zeroLeft (n : Type u) (S : Scheme.{u}) :
    (𝟙_ (Over S)).left ⟶ 𝔸(n; S) :=
  homOfVector (𝟙 S) (fun _ ↦ 0)

/-- The zero section of affine space is a morphism over the base scheme. -/
theorem zeroHom_w (n : Type u) (S : Scheme.{u}) :
    zeroLeft n S ≫ 𝔸(n; S) ↘ S = (𝟙_ (Over S)).hom := by
  exact homOfVector_over _ _

/-- The zero section of affine space as a morphism over the base scheme. -/
def zeroHom (n : Type u) (S : Scheme.{u}) :
    𝟙_ (Over S) ⟶ Scheme.asOver (𝔸(n; S)) S :=
  Over.homMk (zeroLeft n S) (zeroHom_w n S)

/-- The underlying scheme map which adds the coordinates of two points of affine space. -/
def addLeft (n : Type u) (S : Scheme.{u}) :
    (Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S).left ⟶ 𝔸(n; S) :=
  homOfVector (Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S).hom
    (fun i ↦
      (fst (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i) +
        (snd (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i))

/-- Coordinatewise addition on affine space is a morphism over the base scheme. -/
theorem addHom_w (n : Type u) (S : Scheme.{u}) :
    addLeft n S ≫ 𝔸(n; S) ↘ S =
      (Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S).hom := by
  exact homOfVector_over _ _

/-- Coordinatewise addition on affine space as a morphism over the base scheme. -/
def addHom (n : Type u) (S : Scheme.{u}) :
    Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S ⟶
      Scheme.asOver (𝔸(n; S)) S :=
  Over.homMk (addLeft n S) (addHom_w n S)

/-- The underlying scheme map which negates every coordinate of affine space. -/
def negLeft (n : Type u) (S : Scheme.{u}) : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (fun i ↦ -(coord S i))

/-- Coordinatewise negation on affine space is a morphism over the base scheme. -/
theorem negHom_w (n : Type u) (S : Scheme.{u}) :
    negLeft n S ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S := by
  exact homOfVector_over _ _

/-- Coordinatewise negation on affine space as a morphism over the base scheme. -/
def negHom (n : Type u) (S : Scheme.{u}) :
    Scheme.asOver (𝔸(n; S)) S ⟶ Scheme.asOver (𝔸(n; S)) S :=
  Over.homMk (negLeft n S) (negHom_w n S)

private theorem over_hom_ext {n : Type u} {S : Scheme.{u}} {X : Over S}
    {f g : X ⟶ Scheme.asOver (𝔸(n; S)) S}
    (h : ∀ i, f.left.appTop (coord S i) = g.left.appTop (coord S i)) : f = g := by
  apply Over.OverMorphism.ext
  apply hom_ext
  · exact (Over.w f).trans (Over.w g).symm
  · exact h

private theorem comp_zeroHom_coord {n : Type u} {S : Scheme.{u}} {X : Over S}
    (f : X ⟶ 𝟙_ (Over S)) (i : n) :
    (f ≫ zeroHom n S).left.appTop (coord S i) = 0 := by
  change f.left.appTop ((homOfVector (𝟙 S) (fun _ : n ↦ 0)).appTop (coord S i)) = 0
  erw [homOfVector_appTop_coord]
  exact map_zero f.left.appTop.hom

private theorem comp_addHom_coord {n : Type u} {S : Scheme.{u}} {X : Over S}
    (f : X ⟶ Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S) (i : n) :
    (f ≫ addHom n S).left.appTop (coord S i) =
      (f ≫ fst _ _).left.appTop (coord S i) +
        (f ≫ snd _ _).left.appTop (coord S i) := by
  change f.left.appTop ((homOfVector _ _).appTop (coord S i)) = _
  erw [homOfVector_appTop_coord, map_add]
  rfl

/-- Zero is a left identity for coordinatewise addition on affine space. -/
theorem zero_add (n : Type u) (S : Scheme.{u}) :
    zeroHom n S ▷ Scheme.asOver (𝔸(n; S)) S ≫ addHom n S =
      (λ_ (Scheme.asOver (𝔸(n; S)) S)).hom := by
  apply over_hom_ext
  intro i
  rw [comp_addHom_coord]
  simp only [whiskerRight_fst, whiskerRight_snd, comp_zeroHom_coord, _root_.zero_add,
    CartesianMonoidalCategory.leftUnitor_hom]

/-- Zero is a right identity for coordinatewise addition on affine space. -/
theorem add_zero (n : Type u) (S : Scheme.{u}) :
    Scheme.asOver (𝔸(n; S)) S ◁ zeroHom n S ≫ addHom n S =
      (ρ_ (Scheme.asOver (𝔸(n; S)) S)).hom := by
  apply over_hom_ext
  intro i
  rw [comp_addHom_coord]
  simp only [whiskerLeft_fst, whiskerLeft_snd, comp_zeroHom_coord, _root_.add_zero,
    CartesianMonoidalCategory.rightUnitor_hom]

/-- Coordinatewise addition on affine space is associative. -/
theorem add_assoc (n : Type u) (S : Scheme.{u}) :
    (addHom n S ▷ Scheme.asOver (𝔸(n; S)) S) ≫ addHom n S =
      (α_ _ _ _).hom ≫ (Scheme.asOver (𝔸(n; S)) S ◁ addHom n S) ≫ addHom n S := by
  apply over_hom_ext
  intro i
  rw [← Category.assoc, comp_addHom_coord, comp_addHom_coord]
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
    whiskerLeft_snd, associator_hom_fst]
  rw [← Category.assoc, comp_addHom_coord, comp_addHom_coord]
  simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
  exact _root_.add_assoc _ _ _

/-- Coordinatewise negation is a left inverse for addition on affine space. -/
theorem neg_add (n : Type u) (S : Scheme.{u}) :
    lift (negHom n S) (𝟙 (Scheme.asOver (𝔸(n; S)) S)) ≫ addHom n S =
      toUnit _ ≫ zeroHom n S := by
  apply over_hom_ext
  intro i
  rw [comp_addHom_coord, comp_zeroHom_coord]
  rw [lift_fst, lift_snd]
  change (negLeft n S).appTop (coord S i) + coord S i = 0
  erw [negLeft, homOfVector_appTop_coord]
  exact neg_add_cancel _

/-- Coordinatewise negation is a right inverse for addition on affine space. -/
theorem add_neg (n : Type u) (S : Scheme.{u}) :
    lift (𝟙 (Scheme.asOver (𝔸(n; S)) S)) (negHom n S) ≫ addHom n S =
      toUnit _ ≫ zeroHom n S := by
  apply over_hom_ext
  intro i
  rw [comp_addHom_coord, comp_zeroHom_coord]
  rw [lift_fst, lift_snd]
  change coord S i + (negLeft n S).appTop (coord S i) = 0
  erw [negLeft, homOfVector_appTop_coord]
  exact add_neg_cancel _

/-- Affine space over a scheme is canonically a group object under coordinatewise addition. -/
instance instGrpObjAsOver (n : Type u) (S : Scheme.{u}) :
    GrpObj (Scheme.asOver (𝔸(n; S)) S) where
  one := zeroHom n S
  mul := addHom n S
  one_mul := zero_add n S
  mul_one := add_zero n S
  mul_assoc := add_assoc n S
  inv := negHom n S
  left_inv := neg_add n S
  right_inv := add_neg n S

/-- Coordinatewise addition on affine space is commutative. -/
theorem add_comm (n : Type u) (S : Scheme.{u}) :
    (β_ (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).hom ≫ addHom n S =
      addHom n S := by
  apply over_hom_ext
  intro i
  rw [comp_addHom_coord]
  change _ = (homOfVector _ _).appTop (coord S i)
  rw [homOfVector_appTop_coord]
  simp only [braiding_hom_fst, braiding_hom_snd]
  exact _root_.add_comm _ _

/-- Affine space is canonically a commutative monoid object under coordinatewise addition. -/
instance instIsCommMonObjAsOver (n : Type u) (S : Scheme.{u}) :
    IsCommMonObj (Scheme.asOver (𝔸(n; S)) S) where
  mul_comm := add_comm n S

/-- The pullback square for affine space gives the comparison over the new base. -/
def baseChangeSchemeIso (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    Scheme.asOver (𝔸(n; S)) S ≅
      Scheme.asOver (pullback (𝔸(n; T) ↘ T) f) S :=
  Over.isoMk (isPullback_map (n := n) f).isoPullback
    (isPullback_map (n := n) f).isoPullback_hom_snd

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem over_pullback_hom_ext {n : Type u} {S T : Scheme.{u}}
    {f : S ⟶ T} {X : Over S}
    {g h : X ⟶ Scheme.asOver (pullback (𝔸(n; T) ↘ T) f) S}
    (hcoord : ∀ i,
      (g.left ≫ pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i) =
        (h.left ≫ pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i)) : g = h := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply hom_ext
    · have hw : g.left ≫ pullback.snd (𝔸(n; T) ↘ T) f =
          h.left ≫ pullback.snd (𝔸(n; T) ↘ T) f :=
        (Over.w g).trans (Over.w h).symm
      simpa only [Category.assoc, pullback.condition] using congrArg (fun k ↦ k ≫ f) hw
    · exact hcoord
  · exact (Over.w g).trans (Over.w h).symm

/-- The affine-space base-change comparison preserves the group-object unit. -/
theorem baseChangeSchemeIso_hom_one (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    η[Scheme.asOver (𝔸(n; S)) S] ≫ (baseChangeSchemeIso n f).hom =
      η[Scheme.asOver (pullback (𝔸(n; T) ↘ T) f) S] := by
  apply over_pullback_hom_ext
  intro i
  change ((zeroLeft n S ≫ (isPullback_map (n := n) f).isoPullback.hom) ≫
      pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i) =
    (((Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
      ((Over.pullback f).map (zeroHom n T)).left) ≫
        pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i)
  simp only [Category.assoc, IsPullback.isoPullback_hom_fst, Over.pullback_map_left]
  erw [pullback.lift_fst]
  change (zeroLeft n S).appTop ((map n f).appTop (coord T i)) =
    (Functor.LaxMonoidal.ε (Over.pullback f)).left.appTop
      ((pullback.fst (𝟙 T) f).appTop ((zeroLeft n T).appTop (coord T i)))
  have hzS : (zeroLeft n S).appTop (coord S i) = 0 := homOfVector_appTop_coord _ _ _
  have hzT : (zeroLeft n T).appTop (coord T i) = 0 := homOfVector_appTop_coord _ _ _
  rw [map_appTop_coord, hzS, hzT]
  erw [map_zero, map_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The affine-space base-change comparison preserves the group-object multiplication. -/
theorem baseChangeSchemeIso_hom_mul (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    μ[Scheme.asOver (𝔸(n; S)) S] ≫ (baseChangeSchemeIso n f).hom =
      ((baseChangeSchemeIso n f).hom ⊗ₘ (baseChangeSchemeIso n f).hom) ≫
        μ[Scheme.asOver (pullback (𝔸(n; T) ↘ T) f) S] := by
  apply over_pullback_hom_ext
  intro i
  let A := Scheme.asOver (𝔸(n; T)) T
  let e := (baseChangeSchemeIso n f).hom
  change ((addLeft n S ≫ (isPullback_map (n := n) f).isoPullback.hom) ≫
      pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i) =
    (((e ⊗ₘ e).left ≫ (Functor.LaxMonoidal.μ (Over.pullback f) A A).left ≫
      ((Over.pullback f).map (addHom n T)).left) ≫
        pullback.fst (𝔸(n; T) ↘ T) f).appTop (coord T i)
  simp only [Category.assoc, IsPullback.isoPullback_hom_fst, Over.pullback_map_left]
  erw [pullback.lift_fst]
  change (addLeft n S).appTop ((map n f).appTop (coord T i)) =
    (e ⊗ₘ e).left.appTop ((Functor.LaxMonoidal.μ (Over.pullback f) A A).left.appTop
      ((pullback.fst (A ⊗ A).hom f).appTop ((addLeft n T).appTop (coord T i))))
  rw [map_appTop_coord]
  have hS : (addLeft n S).appTop (coord S i) =
      (pullback.fst (𝔸(n; S) ↘ S) (𝔸(n; S) ↘ S)).appTop (coord S i) +
        (pullback.snd (𝔸(n; S) ↘ S) (𝔸(n; S) ↘ S)).appTop (coord S i) :=
    homOfVector_appTop_coord _ _ _
  have hT : (addLeft n T).appTop (coord T i) =
      (pullback.fst A.hom A.hom).appTop (coord T i) +
        (pullback.snd A.hom A.hom).appTop (coord T i) :=
    homOfVector_appTop_coord _ _ _
  rw [hS, hT]
  erw [map_add, map_add, map_add]
  change _ =
    ((e ⊗ₘ e).left ≫ (Functor.LaxMonoidal.μ (Over.pullback f) A A).left ≫
      pullback.fst (A ⊗ A).hom f ≫ pullback.fst A.hom A.hom).appTop (coord T i) +
    ((e ⊗ₘ e).left ≫ (Functor.LaxMonoidal.μ (Over.pullback f) A A).left ≫
      pullback.fst (A ⊗ A).hom f ≫ pullback.snd A.hom A.hom).appTop (coord T i)
  erw [Over.μ_pullback_left_fst_fst, Over.μ_pullback_left_fst_snd]
  erw [← Category.assoc, Over.tensorHom_left_fst]
  erw [← Category.assoc, Over.tensorHom_left_snd]
  simp only [Category.assoc, e, baseChangeSchemeIso, Over.isoMk_hom_left]
  erw [(isPullback_map (n := n) f).isoPullback_hom_fst]
  change _ =
    (pullback.fst (𝔸(n; S) ↘ S) (𝔸(n; S) ↘ S)).appTop
        ((map n f).appTop (coord T i)) +
      (pullback.snd (𝔸(n; S) ↘ S) (𝔸(n; S) ↘ S)).appTop
        ((map n f).appTop (coord T i))
  rw [map_appTop_coord]

/-- The affine-space base-change comparison preserves the coordinatewise monoid structure. -/
instance baseChangeSchemeIso_hom_isMonHom (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    IsMonHom (baseChangeSchemeIso n f).hom where
  one_hom := baseChangeSchemeIso_hom_one n f
  mul_hom := baseChangeSchemeIso_hom_mul n f

/-- The coordinatewise commutative group on affine space agrees with its pullback. -/
def baseChangeCommGroupIso (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    CommGrp.mk (Scheme.asOver (𝔸(n; S)) S) ≅
      (Over.pullback f).mapCommGrp.obj
        (CommGrp.mk (Scheme.asOver (𝔸(n; T)) T)) :=
  CommGrp.mkIso (baseChangeSchemeIso n f) (baseChangeSchemeIso_hom_one n f)
    (baseChangeSchemeIso_hom_mul n f)

/-- The unit of the affine-space group object pulls every coordinate back to zero. -/
theorem zero_appTop_coord (n : Type u) (S : Scheme.{u}) (i : n) :
    η[Scheme.asOver (𝔸(n; S)) S].left.appTop (coord S i) = 0 := by
  exact homOfVector_appTop_coord _ _ _

/-- Addition on affine space pulls a coordinate back to the sum along the two projections. -/
theorem add_appTop_coord (n : Type u) (S : Scheme.{u}) (i : n) :
    μ[Scheme.asOver (𝔸(n; S)) S].left.appTop (coord S i) =
      (fst (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i) +
        (snd (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i) := by
  exact homOfVector_appTop_coord _ _ _

/-- Inversion on affine space pulls every coordinate back to its negative. -/
theorem neg_appTop_coord (n : Type u) (S : Scheme.{u}) (i : n) :
    ι[Scheme.asOver (𝔸(n; S)) S].left.appTop (coord S i) = -(coord S i) := by
  exact homOfVector_appTop_coord _ _ _

end AlgebraicGeometry.AffineSpace
