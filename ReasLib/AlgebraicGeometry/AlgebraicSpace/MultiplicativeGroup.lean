module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-! The multiplicative group over an algebraic space and its global-unit points. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup

/-- The multiplicative group scheme over `S`, viewed as an algebraic space. -/
def ofScheme (S : Scheme.{u}) : AlgebraicSpace S :=
  ofOver (AlgebraicGeometry.MultiplicativeGroup.baseChange S).X

/-- The multiplicative group space over a scheme is represented by its group scheme. -/
theorem ofScheme_eq (S : Scheme.{u}) :
    ofScheme S = ofOver (AlgebraicGeometry.MultiplicativeGroup.baseChange S).X := rfl

/-- The product of the functors of points of `B` and the multiplicative group is an fppf sheaf. -/
theorem space_isSheaf {S : Scheme.{u}} (B : AlgebraicSpace S) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S)
      (B.functorOfPoints ⨯ (ofScheme S).functorOfPoints) :=
  (product B (ofScheme S)).isSheaf

/-- The product of `B` with the multiplicative group has representable diagonal. -/
theorem space_representableDiagonal {S : Scheme.{u}} (B : AlgebraicSpace S) :
    yoneda.relativelyRepresentable
      (Limits.diag (B.functorOfPoints ⨯ (ofScheme S).functorOfPoints)) :=
  product_representableDiagonal B (ofScheme S) B.representableDiagonal
    (ofScheme S).representableDiagonal

/-- The product of `B` with the multiplicative group admits an étale locally-surjective atlas. -/
theorem space_atlas {S : Scheme.{u}} (B : AlgebraicSpace S) :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ B.functorOfPoints ⨯ (ofScheme S).functorOfPoints),
      MorphismProperty.presheaf (MorphismProperty.over (@Etale)) p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p :=
  productAtlas_exists B (ofScheme S)

/-- The multiplicative group space over `B` is the product `B ×_S 𝔾ₘ[S]`. -/
def space {S : Scheme.{u}} (B : AlgebraicSpace S) : AlgebraicSpace S :=
  product B (ofScheme S)

/-- The functor of points of the multiplicative group over `B` is the presheaf product. -/
theorem space_functorOfPoints {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (space B).functorOfPoints = (B.functorOfPoints ⨯ (ofScheme S).functorOfPoints) := rfl

/-- The structure morphism to `B` is the first presheaf-product projection. -/
def hom {S : Scheme.{u}} (B : AlgebraicSpace S) : space B ⟶ B :=
  (Limits.prod.fst : B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ B.functorOfPoints)

/-- The structure morphism of the multiplicative group is the first projection. -/
theorem hom_eq_fst {S : Scheme.{u}} (B : AlgebraicSpace S) :
    hom B = (Limits.prod.fst : B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶
      B.functorOfPoints) := rfl

/-- The multiplicative group over `B` as an object of the slice category. -/
def asOver {S : Scheme.{u}} (B : AlgebraicSpace S) : Over B :=
  Over.mk (hom B)

/-- The slice object of the multiplicative group is its first projection to the base. -/
theorem asOver_eq {S : Scheme.{u}} (B : AlgebraicSpace S) :
    asOver B = Over.mk (hom B) := rfl

/-- The structure map of the slice object is the first projection. -/
theorem asOver_hom {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (asOver B).hom = hom B := rfl

/-- Pairing a point of `B` with a global unit gives a map over `B`. -/
theorem ofUnit_w {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (unit : Γ(T.left, ⊤)ˣ) :
    Limits.prod.lift (X := B.functorOfPoints) t
        (yoneda.map ((AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm unit)) ≫
      hom B = t := by
  exact Limits.prod.lift_fst _ _

/-- The morphism to the multiplicative group over `B` associated with a global unit. -/
def ofUnit {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S} (t : ofOver T ⟶ B)
    (unit : Γ(T.left, ⊤)ˣ) : Over.mk t ⟶ asOver B :=
  Over.homMk (Limits.prod.lift (X := B.functorOfPoints) t
    (yoneda.map ((AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm unit)))
    (ofUnit_w t unit)

/-- The underlying map associated with a global unit pairs the base point with its Yoneda map. -/
theorem ofUnit_left {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (unit : Γ(T.left, ⊤)ˣ) :
    (ofUnit t unit).left = Limits.prod.lift (X := B.functorOfPoints) t
      (yoneda.map ((AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm unit)) := rfl

/-- The global unit extracted from the second projection of a morphism over `B`. -/
def toUnit {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S} (t : ofOver T ⟶ B)
    (point : Over.mk t ⟶ asOver B) : Γ(T.left, ⊤)ˣ :=
  AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T
    (yonedaEquiv (point.left ≫ Limits.prod.snd :
      yoneda.obj T ⟶ yoneda.obj (AlgebraicGeometry.MultiplicativeGroup.baseChange S).X))

/-- Constructing a point from its extracted unit recovers the original morphism over `B`. -/
theorem ofUnit_toUnit {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (point : Over.mk t ⟶ asOver B) :
    ofUnit t (toUnit t point) = point := by
  apply Over.OverMorphism.ext
  change Limits.prod.lift (X := B.functorOfPoints) t
    (yoneda.map ((AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm
      (toUnit t point))) = point.left
  apply Limits.prod.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · rw [Limits.prod.lift_fst (C := (Over S)ᵒᵖ ⥤ Type u)]
    exact point.w.symm
  · rw [Limits.prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u)]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
    exact (AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm_apply_apply _

/-- Extracting the unit of the point associated with a global unit recovers that unit. -/
theorem toUnit_ofUnit {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (unit : Γ(T.left, ⊤)ˣ) :
    toUnit t (ofUnit t unit) = unit := by
  change AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T
    (yonedaEquiv (Limits.prod.lift (X := B.functorOfPoints) t
      (yoneda.map ((AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T).symm unit)) ≫
      (Limits.prod.snd : B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶
        (ofScheme S).functorOfPoints))) = unit
  erw [Limits.prod.lift_snd, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]

/-- Morphisms over `B` to its multiplicative group are equivalent to global units. -/
def homOverEquiv {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S} (t : ofOver T ⟶ B) :
    (Over.mk t ⟶ asOver B) ≃ Γ(T.left, ⊤)ˣ :=
  Equiv.mk (toUnit t) (ofUnit t) (ofUnit_toUnit t) (toUnit_ofUnit t)

/-- The points-to-units equivalence extracts the unit from the second projection. -/
theorem homOverEquiv_apply {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (point : Over.mk t ⟶ asOver B) :
    homOverEquiv t point = toUnit t point := rfl

/-- Pointwise multiplication into the multiplicative group commutes with restriction. -/
theorem ofSchemeMul_naturality {S : Scheme.{u}} {E : AlgebraicSpace S}
    (first second : E ⟶ ofScheme S) {T T' : (Over S)ᵒᵖ} (map : T ⟶ T') :
    E.functorOfPoints.map map ≫
        (↾fun point ↦ lift (first.app T' point) (second.app T' point) ≫
          μ[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]) =
      (↾fun point ↦ lift (first.app T point) (second.app T point) ≫
        μ[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]) ≫
          (ofScheme S).functorOfPoints.map map := by
  apply ConcreteCategory.hom_ext
  intro point
  change lift (first.app T' (E.functorOfPoints.map map point))
      (second.app T' (E.functorOfPoints.map map point)) ≫ _ =
    map.unop ≫ (lift (first.app T point) (second.app T point) ≫ _)
  have hfirst := first.naturality_apply map point
  have hsecond := second.naturality_apply map point
  change first.app T' (E.functorOfPoints.map map point) =
    map.unop ≫ first.app T point at hfirst
  change second.app T' (E.functorOfPoints.map map point) =
    map.unop ≫ second.app T point at hsecond
  rw [hfirst, hsecond, ← CartesianMonoidalCategory.comp_lift, Category.assoc]

/-- Multiplication of morphisms into the multiplicative group, induced by scheme multiplication. -/
def ofSchemeMul {S : Scheme.{u}} {E : AlgebraicSpace S} (first second : E ⟶ ofScheme S) :
    E ⟶ ofScheme S where
  app T := ↾fun point ↦ lift (first.app T point) (second.app T point) ≫
    μ[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]
  naturality := fun _ _ map ↦ ofSchemeMul_naturality first second map

/-- Pointwise multiplication is Cartesian pairing followed by scheme multiplication. -/
theorem ofSchemeMul_app {S : Scheme.{u}} {E : AlgebraicSpace S}
    (first second : E ⟶ ofScheme S) (T : (Over S)ᵒᵖ) (point : E.functorOfPoints.obj T) :
    (ofSchemeMul first second).app T point = lift (first.app T point) (second.app T point) ≫
      μ[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X] := rfl

/-- The constant unit section commutes with restriction of scheme-valued points. -/
theorem ofSchemeOne_naturality {S : Scheme.{u}} (E : AlgebraicSpace S)
    {T T' : (Over S)ᵒᵖ} (map : T ⟶ T') :
    E.functorOfPoints.map map ≫
        (↾fun _ ↦ Over.homMk T'.unop.hom ≫
          η[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]) =
      (↾fun _ ↦ Over.homMk T.unop.hom ≫
        η[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]) ≫
          (ofScheme S).functorOfPoints.map map := by
  apply ConcreteCategory.hom_ext
  intro point
  change (Over.homMk T'.unop.hom : T'.unop ⟶ 𝟙_ (Over S)) ≫ _ =
    map.unop ≫ ((Over.homMk T.unop.hom : T.unop ⟶ 𝟙_ (Over S)) ≫ _)
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  exact map.unop.w.symm

/-- The constant unit morphism from an algebraic space to the multiplicative group scheme. -/
def ofSchemeOne {S : Scheme.{u}} (E : AlgebraicSpace S) : E ⟶ ofScheme S where
  app T := ↾fun _ ↦ Over.homMk T.unop.hom ≫
    η[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X]
  naturality := fun _ _ map ↦ ofSchemeOne_naturality E map

/-- Pairing the identity of `B` with the unit section gives a morphism over `B`. -/
theorem oneHom_w {S : Scheme.{u}} (B : AlgebraicSpace S) :
    Limits.prod.lift (X := B.functorOfPoints) (𝟙 B.functorOfPoints) (ofSchemeOne B) ≫ hom B = 𝟙 B := by
  exact Limits.prod.lift_fst _ _

/-- The unit of the multiplicative group over `B`. -/
def oneHom {S : Scheme.{u}} (B : AlgebraicSpace S) : 𝟙_ (Over B) ⟶ asOver B :=
  Over.homMk (Limits.prod.lift (X := B.functorOfPoints) (𝟙 B.functorOfPoints) (ofSchemeOne B)) (oneHom_w B)

/-- The underlying unit morphism pairs the identity with the constant unit section. -/
theorem oneHom_left {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (oneHom B).left = Limits.prod.lift (X := B.functorOfPoints) (𝟙 B.functorOfPoints) (ofSchemeOne B) := rfl

/-- Multiplying two multiplicative-group points preserves their common base point. -/
theorem mulHom_w {S : Scheme.{u}} (B : AlgebraicSpace S) :
    Limits.prod.lift (X := B.functorOfPoints) (asOver B ⊗ asOver B).hom
        (ofSchemeMul
          ((fst (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
            B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))
          ((snd (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
            B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))) ≫
      hom B = (asOver B ⊗ asOver B).hom := by
  exact Limits.prod.lift_fst _ _

/-- Multiplication of the multiplicative group over `B`. -/
def mulHom {S : Scheme.{u}} (B : AlgebraicSpace S) :
    asOver B ⊗ asOver B ⟶ asOver B :=
  Over.homMk (Limits.prod.lift (X := B.functorOfPoints) (asOver B ⊗ asOver B).hom
    (ofSchemeMul
      ((fst (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
        B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))
      ((snd (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
        B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))))
    (mulHom_w B)

/-- Multiplication pairs the tensor structure map with pointwise scheme multiplication. -/
theorem mulHom_left {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (mulHom B).left = Limits.prod.lift (X := B.functorOfPoints) (asOver B ⊗ asOver B).hom
      (ofSchemeMul
        ((fst (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
          B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))
        ((snd (asOver B) (asOver B)).left ≫ (Limits.prod.snd :
          B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints))) := rfl

/-- Scheme inversion on the second projection preserves the base point. -/
theorem invHom_w {S : Scheme.{u}} (B : AlgebraicSpace S) :
    Limits.prod.lift (X := B.functorOfPoints) (hom B)
        ((Limits.prod.snd :
        B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints) ≫
          yoneda.map (ι[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X])) ≫
      hom B = hom B := by
  exact Limits.prod.lift_fst _ _

/-- Inversion of the multiplicative group over `B`. -/
def invHom {S : Scheme.{u}} (B : AlgebraicSpace S) : asOver B ⟶ asOver B :=
  Over.homMk (Limits.prod.lift (X := B.functorOfPoints) (hom B)
    ((Limits.prod.snd :
        B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints) ≫
          yoneda.map (ι[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X])))
    (invHom_w B)

/-- The underlying inverse pairs the base map with scheme inversion on the second projection. -/
theorem invHom_left {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (invHom B).left = Limits.prod.lift (X := B.functorOfPoints) (hom B)
      ((Limits.prod.snd :
        B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶ (ofScheme S).functorOfPoints) ≫
          yoneda.map (ι[(AlgebraicGeometry.MultiplicativeGroup.baseChange S).X])) := rfl

private def sndPoint {S : Scheme.{u}} {B : AlgebraicSpace S} {E : Over B}
    (f : E ⟶ asOver B) (T : (Over S)ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    T.unop ⟶ (AlgebraicGeometry.MultiplicativeGroup.baseChange S).X :=
  (f.left ≫ (Limits.prod.snd : B.functorOfPoints ⨯ (ofScheme S).functorOfPoints ⟶
    (ofScheme S).functorOfPoints)).app T x

private theorem sndPoint_ext {S : Scheme.{u}} {B : AlgebraicSpace S} {E : Over B}
    {f g : E ⟶ asOver B} (h : ∀ T x, sndPoint f T x = sndPoint g T x) : f = g := by
  apply Over.OverMorphism.ext
  apply Limits.prod.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · exact f.w.trans g.w.symm
  · apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    exact h T x

private theorem sndPoint_one {S : Scheme.{u}} {B : AlgebraicSpace S} {E : Over B}
    (f : E ⟶ 𝟙_ (Over B)) (T : (Over S)ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    sndPoint (f ≫ oneHom B) T x = 1 := by
  simp only [sndPoint, Over.comp_left, oneHom_left, Category.assoc]
  erw [Limits.prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u)]
  rfl

private theorem sndPoint_mul {S : Scheme.{u}} {B : AlgebraicSpace S} {E : Over B}
    (f : E ⟶ asOver B ⊗ asOver B) (T : (Over S)ᵒᵖ)
    (x : E.left.functorOfPoints.obj T) :
    sndPoint (f ≫ mulHom B) T x =
      sndPoint (f ≫ fst _ _) T x * sndPoint (f ≫ snd _ _) T x := by
  simp only [sndPoint, Over.comp_left, mulHom_left, Category.assoc]
  erw [Limits.prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u)]
  rfl

private theorem sndPoint_inv {S : Scheme.{u}} {B : AlgebraicSpace S} {E : Over B}
    (f : E ⟶ asOver B) (T : (Over S)ᵒᵖ) (x : E.left.functorOfPoints.obj T) :
    sndPoint (f ≫ invHom B) T x = (sndPoint f T x)⁻¹ := by
  simp only [sndPoint, Over.comp_left, invHom_left, Category.assoc]
  erw [Limits.prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u)]
  rfl

/-- The unit followed by multiplication on the left is the left unitor. -/
theorem one_mul {S : Scheme.{u}} (B : AlgebraicSpace S) :
    oneHom B ▷ asOver B ≫ mulHom B = (λ_ (asOver B)).hom := by
  apply sndPoint_ext
  intro T x
  rw [sndPoint_mul]
  simp only [CartesianMonoidalCategory.whiskerRight_fst,
    CartesianMonoidalCategory.whiskerRight_snd, sndPoint_one, _root_.one_mul,
    CartesianMonoidalCategory.leftUnitor_hom]

/-- The unit followed by multiplication on the right is the right unitor. -/
theorem mul_one {S : Scheme.{u}} (B : AlgebraicSpace S) :
    asOver B ◁ oneHom B ≫ mulHom B = (ρ_ (asOver B)).hom := by
  apply sndPoint_ext
  intro T x
  rw [sndPoint_mul]
  simp only [CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd, sndPoint_one, _root_.mul_one,
    CartesianMonoidalCategory.rightUnitor_hom]

/-- Multiplication of the multiplicative group over an algebraic space is associative. -/
theorem mul_assoc {S : Scheme.{u}} (B : AlgebraicSpace S) :
    mulHom B ▷ asOver B ≫ mulHom B =
      (α_ (asOver B) (asOver B) (asOver B)).hom ≫ asOver B ◁ mulHom B ≫ mulHom B := by
  apply sndPoint_ext
  intro T x
  rw [sndPoint_mul, ← Category.assoc, sndPoint_mul]
  simp only [CartesianMonoidalCategory.whiskerRight_fst,
    CartesianMonoidalCategory.whiskerRight_snd, Category.assoc,
    CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd,
    CartesianMonoidalCategory.associator_hom_fst]
  rw [sndPoint_mul, ← Category.assoc, sndPoint_mul]
  simp only [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst,
    CartesianMonoidalCategory.associator_hom_snd_snd]
  exact _root_.mul_assoc _ _ _

/-- Multiplication of the inverse on the left with the original point gives the unit. -/
theorem left_inv {S : Scheme.{u}} (B : AlgebraicSpace S) :
    lift (invHom B) (𝟙 (asOver B)) ≫ mulHom B =
      CartesianMonoidalCategory.toUnit (asOver B) ≫ oneHom B := by
  apply sndPoint_ext
  intro T x
  rw [sndPoint_mul, sndPoint_one]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  rw [← Category.id_comp (invHom B), sndPoint_inv]
  exact inv_mul_cancel _

/-- Multiplication of the original point with its inverse on the right gives the unit. -/
theorem right_inv {S : Scheme.{u}} (B : AlgebraicSpace S) :
    lift (𝟙 (asOver B)) (invHom B) ≫ mulHom B =
      CartesianMonoidalCategory.toUnit (asOver B) ≫ oneHom B := by
  apply sndPoint_ext
  intro T x
  rw [sndPoint_mul, sndPoint_one]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  rw [← Category.id_comp (invHom B), sndPoint_inv]
  exact mul_inv_cancel _

/-- The canonical group-object structure on the multiplicative group over `B`. -/
instance instGrpObj_asOver {S : Scheme.{u}} (B : AlgebraicSpace S) :
    GrpObj (asOver B) where
  one := oneHom B
  mul := mulHom B
  inv := invHom B
  one_mul := one_mul B
  mul_one := mul_one B
  mul_assoc := mul_assoc B
  left_inv := left_inv B
  right_inv := right_inv B

/-- The multiplicative group as a bundled group algebraic space over `B`. -/
def groupSpace {S : Scheme.{u}} (B : AlgebraicSpace S) : GroupAlgebraicSpace B :=
  ⟨asOver B⟩

/-- The underlying slice object of the multiplicative group is its first projection. -/
theorem groupSpace_X {S : Scheme.{u}} (B : AlgebraicSpace S) :
    (groupSpace B).X = asOver B := rfl

/-- Extracting global units respects multiplication of morphisms over `B`. -/
theorem toUnit_mul {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (first second : Over.mk t ⟶ asOver B) :
    toUnit t (first * second) = toUnit t first * toUnit t second := by
  change AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T
    (sndPoint (lift first second ≫ mulHom B) (op T) (𝟙 T)) = _
  rw [sndPoint_mul]
  simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  exact (AlgebraicGeometry.MultiplicativeGroup.baseChangeHomMulEquiv S T).map_mul _ _

/-- Morphisms over `B` to the multiplicative group are multiplicatively equivalent to global units. -/
def homOverMulEquiv {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) : (Over.mk t ⟶ asOver B) ≃* Γ(T.left, ⊤)ˣ where
  toEquiv := homOverEquiv t
  map_mul' := toUnit_mul t

/-- The multiplicative equivalence extracts the global unit from the second projection. -/
theorem homOverMulEquiv_apply {S : Scheme.{u}} {B : AlgebraicSpace S} {T : Over S}
    (t : ofOver T ⟶ B) (point : Over.mk t ⟶ asOver B) :
    homOverMulEquiv t point = toUnit t point := rfl

/-- The equivalence with global units commutes with precomposition over `B` and pullback of units. -/
theorem homOverMulEquiv_comp {S : Scheme.{u}} {B : AlgebraicSpace S} {T T' : Over S}
    (map : T ⟶ T') (t : ofOver T ⟶ B) (t' : ofOver T' ⟶ B)
    (ht : yoneda.map map ≫ t' = t) (point : Over.mk t' ⟶ asOver B) :
    homOverMulEquiv t (Over.homMk (V := Over.mk t') (yoneda.map map) ht ≫ point) =
      (AlgebraicGeometry.MultiplicativeGroup.points S).map map.op
        (homOverMulEquiv t' point) := by
  change AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv S T
      (yonedaEquiv ((yoneda.map map ≫ point.left) ≫ Limits.prod.snd)) = _
  rw [Category.assoc, ← yonedaEquiv_naturality]
  exact AlgebraicGeometry.MultiplicativeGroup.baseChangeHomEquiv_comp S map
    (yonedaEquiv (point.left ≫ Limits.prod.snd))

end AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup
