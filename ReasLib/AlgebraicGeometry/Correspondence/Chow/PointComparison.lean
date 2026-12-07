module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.BivariantClass.OverField
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.BivariantClass.Rationalization
public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point
public import ReasLib.LinearAlgebra.BilinearMap

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- The field point is locally of finite type over itself. -/
theorem point_locallyOfFiniteType (k : Type u) [Field k] :
    LocallyOfFiniteType (⊤_ (SchemeOverField k)).hom :=
  SchemeOverField.instTerminalLocallyOfFiniteType

/-- The first product projection is proper when the second factor is proper over the field. -/
instance productFst_isProper (X Y : SchemeOverField k) [IsProper Y.hom] :
    IsProper (Limits.prod.fst : X ⨯ Y ⟶ X).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd)
      (prodIsProd X Y)).flip ‹IsProper Y.hom›

/-- The second product projection is proper when the first factor is proper over the field. -/
instance productSnd_isProper (X Y : SchemeOverField k) [IsProper X.hom] :
    IsProper (Limits.prod.snd : X ⨯ Y ⟶ Y).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd)
      (prodIsProd X Y)) ‹IsProper X.hom›

/-- Transport a bivariant class along equality of its underlying morphism. -/
def castHom {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {f g : X ⟶ Y} (h : f = g) (p : ℤ) :
    BivariantClass (fun _ ↦ 0) f p → BivariantClass (fun _ ↦ 0) g p :=
  fun c ↦ h ▸ c

/-- `castHom` is the direct transport along the supplied morphism equality. -/
theorem castHom_apply {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {f g : X ⟶ Y} (h : f = g) (p : ℤ)
    (c : BivariantClass (fun _ ↦ 0) f p) : castHom h p c = h ▸ c := rfl

/-- Equality of cap families determines the class, independently of its compatibility proofs. -/
private theorem capFamily_ext {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p : ℤ} {c d : BivariantClass (fun _ ↦ 0) f p}
    (h : @c.cap = @d.cap) : c = d := by
  cases c
  cases d
  cases h
  rfl

private theorem castHom_pointwiseAdd {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (h : f = g) (p : ℤ) (c d : BivariantClass (fun _ ↦ 0) f p) :
    castHom h p (BivariantClass.pointwiseAdd (fun _ ↦ 0) f p c d) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) g p (castHom h p c) (castHom h p d) := by
  cases h
  rfl

private theorem restrict_pointwiseAdd {X Y X' Y' : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    {f : X ⟶ Y} (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left f.left g.left) (p : ℤ)
    (c d : BivariantClass (fun _ ↦ 0) f p) :
    BivariantClass.restrict (fun _ ↦ 0) i f' g square p
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) f p c d) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) f' p
        (BivariantClass.restrict (fun _ ↦ 0) i f' g square p c)
        (BivariantClass.restrict (fun _ ↦ 0) i f' g square p d) := by
  apply capFamily_ext
  rfl

private theorem comp_pointwiseAdd_left {X Y Z : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c d : BivariantClass (fun _ ↦ 0) f p) (e : BivariantClass (fun _ ↦ 0) g q) :
    BivariantClass.comp (fun _ ↦ 0) f g
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) f p c d) e =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) (f ≫ g) (p + q)
        (BivariantClass.comp (fun _ ↦ 0) f g c e)
        (BivariantClass.comp (fun _ ↦ 0) f g d e) := by
  apply capFamily_ext
  funext X' Z' _ _ i fg' h _ square n
  apply AddMonoidHom.ext
  intro alpha
  simp [BivariantClass.comp, BivariantClass.compCap, BivariantClass.pointwiseAdd]

private theorem comp_pointwiseAdd_right {X Y Z : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass (fun _ ↦ 0) f p) (d e : BivariantClass (fun _ ↦ 0) g q) :
    BivariantClass.comp (fun _ ↦ 0) f g c
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) g q d e) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) (f ≫ g) (p + q)
        (BivariantClass.comp (fun _ ↦ 0) f g c d)
        (BivariantClass.comp (fun _ ↦ 0) f g c e) := by
  apply capFamily_ext
  funext X' Z' _ _ i fg' h _ square n
  apply AddMonoidHom.ext
  intro alpha
  simp [BivariantClass.comp, BivariantClass.compCap, BivariantClass.pointwiseAdd]

private theorem properPushforward_pointwiseAdd {X Y Z : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) [IsProper f.left] (g : Y ⟶ Z) (p : ℤ)
    (c d : BivariantClass (fun _ ↦ 0) (f ≫ g) p) :
    BivariantClass.properPushforward (fun _ ↦ 0) f g p
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) (f ≫ g) p c d) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) g p
        (BivariantClass.properPushforward (fun _ ↦ 0) f g p c)
        (BivariantClass.properPushforward (fun _ ↦ 0) f g p d) := by
  apply capFamily_ext
  funext Y' Z' _ _ i g' h _ square n
  apply AddMonoidHom.ext
  intro alpha
  simp [BivariantClass.properPushforward, BivariantClass.properPushforwardCap,
    BivariantClass.pointwiseAdd]

private theorem properPushforwardToTarget_pointwiseAdd {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (p : ℤ) (c d : BivariantClass (fun _ ↦ 0) f p) :
    BivariantClass.properPushforwardToTarget (fun _ ↦ 0) f p
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) f p c d) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 Y) p
        (BivariantClass.properPushforwardToTarget (fun _ ↦ 0) f p c)
        (BivariantClass.properPushforwardToTarget (fun _ ↦ 0) f p d) := by
  apply capFamily_ext
  funext Y' Z' _ _ i g' h _ square n
  apply AddMonoidHom.ext
  intro alpha
  simp [BivariantClass.properPushforwardToTarget, BivariantClass.properPushforward,
    BivariantClass.properPushforwardCap, BivariantClass.pointwiseAdd]

/-- The product projections over a field form a pullback square against maps to its point. -/
theorem pointProductIsPullback (X : SchemeOverField k) {Y : SchemeOverField k}
    (g : Y ⟶ SchemeOverField.point k) :
    IsPullback (Limits.prod.fst : X ⨯ Y ⟶ X).left
      (Limits.prod.snd : X ⨯ Y ⟶ Y).left (terminal.from X).left g.left :=
  SchemeOverField.productIsPullback X g

/-- The canonical pullback comparison with `X ⨯ Y` respects the structure maps. -/
theorem pointProductIso_hom_base
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    (square.isoIsPullback X.left Y.left (pointProductIsPullback X g)).hom ≫
        (X ⨯ Y).hom = X'.hom :=
  SchemeOverField.productIsoOfIsPullback_hom_base X i f' g square

/- The following complete Prop certificates preserve the names and binder lists
recorded by compiled clients of the former comparison implementation. They reuse the
chosen limits, and introduce neither product data nor competing instances. -/
theorem pointProductIso._proof_1 : HasTerminal (Over (Spec (CommRingCat.of k))) :=
  Over.instHasTerminal

theorem pointProductIso._proof_2 (X : SchemeOverField k) {Y : SchemeOverField k} :
    HasLimit (pair X Y) := hasLimitOfHasLimitsOfShape (pair X Y)

/-- The canonical isomorphism from a cartesian representative over the point to a product. -/
noncomputable def pointProductIso
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    X' ≅ X ⨯ Y :=
  SchemeOverField.productIsoOfIsPullback X i f' g square

/-- The point-product comparison followed by the first projection is the given map. -/
theorem pointProductIso_hom_fst
    (X : SchemeOverField k) {X' Y : SchemeOverField k}
    (i : X' ⟶ X) (f' : X' ⟶ Y) (g : Y ⟶ SchemeOverField.point k)
    (square : IsPullback i.left f'.left (terminal.from X).left g.left) :
    (pointProductIso X i f' g square).hom ≫ Limits.prod.fst = i := by
  apply Over.OverMorphism.ext
  change (SchemeOverField.productIsoOfIsPullback X i f' g square).hom.left ≫
    (Limits.prod.fst : X ⨯ Y ⟶ X).left = i.left
  rw [SchemeOverField.productIsoOfIsPullback_hom_left]
  exact square.isoIsPullback_hom_fst _ _ (pointProductIsPullback X g)

/-- The degree-zero fundamental Chow class of the spectrum of the ground field. -/
noncomputable def pointFundamentalClass (k : Type u) [Field k] :
    RelativeChow (fun _ ↦ 0) (SchemeOverField.point k) 0 :=
  ChowGroup.specFundamentalClass k

/-- The point fundamental class is represented by its degree-zero fundamental cycle. -/
theorem pointFundamentalClass_def (k : Type u) [Field k] :
    pointFundamentalClass k =
      @chowClass (SchemeOverField.point k).left
        (LocallyOfFiniteType.isLocallyNoetherian (SchemeOverField.point k).hom)
        ((SchemeOverField.point k).hom.relativeDimensionFunction (fun _ ↦ 0))
        inferInstance 0
        (@CycleGroup.fundamental (SchemeOverField.point k).left
          (LocallyOfFiniteType.isLocallyNoetherian (SchemeOverField.point k).hom)
          ((SchemeOverField.point k).hom.relativeDimensionFunction (fun _ ↦ 0)) 0) := rfl

/-! The point-Chow names below are compatibility facades for `BivariantClass.OverField`.
The field owner supplies all six maps, the product comparison, and the point fundamental
class. These aliases preserve the historical correspondence API without new instances. -/

/-- Compatibility facade for the field owner's exterior-product cap family. -/
noncomputable def ofChowCap (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass.CapFamily (fun _ ↦ 0) (terminal.from X) p :=
  BivariantClass.ofChowCap X p alpha

/-- Evaluation of the exterior-product cap family uses the point-product comparison. -/
theorem ofChowCap_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p))
    {X' Y' : SchemeOverField k} [LocallyOfFiniteType X'.hom]
    [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ SchemeOverField.point k)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (terminal.from X).left g.left)
    (n : ℤ) (beta : RelativeChow (fun _ ↦ 0) Y' n) :
    ofChowCap X p alpha i f' g square n beta =
      ChowGroup.map (fun _ ↦ 0) (X ⨯ Y') X'
        (pointProductIso X i f' g square).inv (n - p)
        (RelativeChow.castDegree (fun _ ↦ 0) (neg_add_eq_sub p n)
          (ChowGroup.exteriorProductPairing X Y' (-p) n alpha beta)) := rfl

/-- Exterior-product cap families commute with proper pushforward. -/
theorem ofChowCap_mapProper (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass.CompatibleWithProperPushforward (fun _ ↦ 0)
      (ofChowCap X p alpha) :=
  BivariantClass.ofChowCap_mapProper X p alpha

/-- Exterior-product cap families commute with flat pullback. -/
theorem ofChowCap_pullbackFlat (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass.CompatibleWithFlatPullback (fun _ ↦ 0)
      (ofChowCap X p alpha) :=
  BivariantClass.ofChowCap_pullbackFlat X p alpha

/-- Exterior-product cap families commute with effective-Cartier Gysin pullback. -/
theorem ofChowCap_gysinCartier (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass.CompatibleWithCartierGysin (fun _ ↦ 0)
      (ofChowCap X p alpha) :=
  BivariantClass.ofChowCap_gysinCartier X p alpha

/-- The bivariant class whose action is exterior product with a Chow class. -/
noncomputable def ofChowClass (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass (fun _ ↦ 0) (terminal.from X) p :=
  BivariantClass.ofChowClass X p alpha

/-- The cap field of `ofChowClass` is the exterior-product cap family. -/
theorem ofChowClass_cap (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p))
    {X' Y' : SchemeOverField k} [LocallyOfFiniteType X'.hom]
    [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ SchemeOverField.point k)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (terminal.from X).left g.left)
    (n : ℤ) (beta : RelativeChow (fun _ ↦ 0) Y' n) :
    (ofChowClass X p alpha).cap i f' g square n beta =
      ofChowCap X p alpha i f' g square n beta := rfl

section PointComparison

/-- Exterior product defines an additive map from Chow classes to bivariant classes. -/
noncomputable def ofChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :=
  BivariantClass.ofChow X p

/-- The additive map `ofChow` sends a class to its exterior-product bivariant class. -/
theorem ofChow_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    ofChow X p alpha = ofChowClass X p alpha := rfl

/-- Evaluation of a bivariant class on the fundamental class of the field point. -/
noncomputable def toChowValue (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    RelativeChow (fun _ ↦ 0) X (-p) :=
  BivariantClass.toChowValue X p c

/-- Evaluation on the field point is the formal cap product with its fundamental class. -/
theorem toChowValue_def (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    toChowValue X p c =
      RelativeChow.castDegree (fun _ ↦ 0) (zero_sub p)
        (c.cap (𝟙 X) (terminal.from X) (𝟙 (SchemeOverField.point k))
          IsPullback.of_id_fst 0 (pointFundamentalClass k)) := rfl

/-- Evaluation on the field point as an additive map. -/
noncomputable def toChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :=
  BivariantClass.toChow X p

/-- The additive map `toChow` evaluates on the field-point fundamental class. -/
theorem toChow_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    toChow X p c = toChowValue X p c := rfl

/-- The canonical additive identification of Chow classes with bivariant classes over
the field point. -/
noncomputable def pointChowEquiv (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :=
  BivariantClass.chowEquiv X p

/-- The forward map of `pointChowEquiv` is evaluation on the field point. -/
theorem pointChowEquiv_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    pointChowEquiv X p c = toChow X p c := rfl

end PointComparison

end AlgebraicGeometry.Correspondence
