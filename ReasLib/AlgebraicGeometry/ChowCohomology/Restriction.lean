module

public import ReasLib.AlgebraicGeometry.ChowCohomology
public import Mathlib.Algebra.Algebra.Hom

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

variable {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
variable {X Y Z : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
variable [LocallyOfFiniteType p] [LocallyOfFiniteType q]

/-- Restriction along an over-morphism sends the zero identity bivariant class to zero. -/
theorem restrictClass_zero (f : Over.mk p ⟶ Over.mk q) (n : ℤ) :
    BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n
        (0 : degree delta q n) = 0 := rfl

/-- Restriction along an over-morphism preserves addition of identity bivariant classes. -/
theorem restrictClass_add (f : Over.mk p ⟶ Over.mk q) (n : ℤ) (a b : degree delta q n) :
    BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n (a + b) =
      BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n a +
        BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n b := rfl

/-- Restriction of identity bivariant classes in degree `n` along an over-morphism. -/
def restrictDegree (f : Over.mk p ⟶ Over.mk q) (n : ℤ) :
    degree delta q n →+ degree delta p n where
  toFun := BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n
  map_zero' := restrictClass_zero delta f n
  map_add' := restrictClass_add delta f n

/-- Homogeneous restriction is the identity-square specialization of bivariant
restriction. -/
theorem restrictDegree_apply (f : Over.mk p ⟶ Over.mk q) (n : ℤ) (a : degree delta q n) :
    restrictDegree delta f n a =
      BivariantClass.restrict delta f (𝟙 (Over.mk p)) f IsPullback.of_id_snd n a := rfl

/-- Homogeneous restriction sends the graded unit to the unit of Chow cohomology. -/
theorem restrictOne (f : Over.mk p ⟶ Over.mk q) :
    ((DirectSum.of (degree delta p) 0).comp (restrictDegree delta f 0))
        (GradedMonoid.GOne.one : degree delta q 0) =
      (1 : ring delta p) := rfl

/-- Equality of cap families determines an identity bivariant class. -/
private theorem restriction_ext {n : ℤ} {a b : degree delta p n}
    (h : (a.cap : BivariantClass.CapFamily delta (𝟙 (Over.mk p)) n) =
      (b.cap : BivariantClass.CapFamily delta (𝟙 (Over.mk p)) n)) : a = b := by
  cases a with
  | mk capA properA flatA gysinA =>
    cases b with
    | mk capB properB flatB gysinB =>
      change @capA = @capB at h
      cases h
      rfl

/-- Homogeneous restriction preserves the product of identity bivariant classes. -/
theorem restrictMul (f : Over.mk p ⟶ Over.mk q) {i j : ℤ}
    (a : degree delta q i) (b : degree delta q j) :
    ((DirectSum.of (degree delta p) (i + j)).comp
        (restrictDegree delta f (i + j))) (GradedMonoid.GMul.mul a b) =
      ((DirectSum.of (degree delta p) i).comp (restrictDegree delta f i)) a *
        ((DirectSum.of (degree delta p) j).comp (restrictDegree delta f j)) b := by
  simp only [AddMonoidHom.comp_apply, DirectSum.of_mul_of]
  apply congrArg (DirectSum.of (degree delta p) (i + j))
  change restrictDegree delta f (i + j) (mul delta q a b) =
    mul delta p (restrictDegree delta f i a) (restrictDegree delta f j b)
  apply restriction_ext delta
  funext X' Y' hX' hY' l f' h hh square k
  change (mul delta q a b).cap (l ≫ f) f' (h ≫ f) _ k = _
  rw [mul_cap, mul_cap]
  rfl

/-- The canonical contravariant `ℤ`-algebra homomorphism on Chow cohomology induced by
an over-morphism. -/
def restrict (f : Over.mk p ⟶ Over.mk q) : ring delta q →ₐ[ℤ] ring delta p :=
  (DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (degree delta p) n).comp (restrictDegree delta f n))
    (restrictOne delta f) (restrictMul delta f)).toIntAlgHom

/-- The Chow-cohomology restriction map acts on a homogeneous class by homogeneous
restriction. -/
theorem restrict_of (f : Over.mk p ⟶ Over.mk q) (n : ℤ) (a : degree delta q n) :
    restrict delta f (DirectSum.of (degree delta q) n a) =
      DirectSum.of (degree delta p) n (restrictDegree delta f n a) := by
  simp only [restrict, RingHom.toIntAlgHom_apply, DirectSum.toSemiring_of,
    AddMonoidHom.comp_apply]

/-- Restriction along an identity over-morphism is the identity algebra homomorphism. -/
theorem restrict_id (p : X ⟶ S) [LocallyOfFiniteType p] :
    restrict delta (𝟙 (Over.mk p)) = AlgHom.id ℤ (ring delta p) := by
  apply AlgHom.coe_ringHom_injective
  apply DirectSum.ringHom_ext
  intro n a
  change restrict delta (𝟙 (Over.mk p)) (DirectSum.of (degree delta p) n a) =
    DirectSum.of (degree delta p) n a
  rw [restrict_of]
  apply congrArg (DirectSum.of (degree delta p) n)
  apply restriction_ext delta
  funext X' Y' hX' hY' l f' h hh square k
  change a.cap (l ≫ 𝟙 (Over.mk p)) f' (h ≫ 𝟙 (Over.mk p)) _ k =
    a.cap l f' h square k
  simp only [Category.comp_id]

/-- Chow-cohomology restriction is contravariantly functorial under composition. -/
theorem restrict_comp [LocallyOfFiniteType r]
    (f : Over.mk p ⟶ Over.mk q) (g : Over.mk q ⟶ Over.mk r) :
    restrict delta (f ≫ g) = (restrict delta f).comp (restrict delta g) := by
  apply AlgHom.coe_ringHom_injective
  apply DirectSum.ringHom_ext
  intro n a
  change restrict delta (f ≫ g) (DirectSum.of (degree delta r) n a) =
    restrict delta f (restrict delta g (DirectSum.of (degree delta r) n a))
  rw [restrict_of, restrict_of, restrict_of]
  apply congrArg (DirectSum.of (degree delta p) n)
  apply restriction_ext delta
  funext X' Y' hX' hY' l f' h hh square k
  change a.cap (l ≫ (f ≫ g)) f' (h ≫ (f ≫ g)) _ k =
    a.cap ((l ≫ f) ≫ g) f' ((h ≫ f) ≫ g) _ k
  simp only [Category.assoc]

end AlgebraicGeometry.ChowCohomology
