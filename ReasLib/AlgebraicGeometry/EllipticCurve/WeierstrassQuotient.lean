module

public import ReasLib.AlgebraicGeometry.EllipticCurve.WeierstrassAction
public import ReasLib.AlgebraicGeometry.EllipticCurve.WeierstrassCover
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell

/-!
# The Weierstrass quotient presentation of elliptic curves

The quotient of the discriminant-open Weierstrass scheme by admissible changes
of variables presents the moduli stack of elliptic curves. Its quotient atlas
agrees with the classifying morphism of the universal Weierstrass family.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

/-- The action groupoid of `H` acting on `W`. -/
def groupoid : GroupoidAlgebraicSpace terminalSpace :=
  GroupoidAlgebraicSpace.ofAction group action

/-- The object space of the action groupoid is the Weierstrass scheme. -/
theorem groupoid_U : groupoid.U = schemeAsOver :=
  rfl

/-- The arrow space of the action groupoid is `H × W`. -/
theorem groupoid_R : groupoid.R = (group.X ⊗ schemeAsOver) :=
  rfl

/-- The quotient stack `[W / H]` of the Weierstrass action. -/
def stack : GroupoidsOver EllipticCurve.Moduli.specInt :=
  GroupoidAlgebraicSpace.SmallQuotient.quotientStack groupoid

/-- `stack` is the quotient stack of the Weierstrass action groupoid. -/
theorem stack_eq : stack = GroupoidAlgebraicSpace.SmallQuotient.quotientStack groupoid :=
  rfl

/-- The atlas `W ⟶ [W / H]`. -/
def atlas : (AlgebraicSpace.ofOver WeierstrassScheme.overInt).toGroupoids ⟶ stack :=
  GroupoidAlgebraicSpace.SmallQuotient.atlas groupoid

/-- `atlas` is the atlas of the Weierstrass action groupoid. -/
theorem atlas_eq : atlas = GroupoidAlgebraicSpace.SmallQuotient.atlas groupoid :=
  rfl

end AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

namespace AlgebraicGeometry.WeierstrassScheme

/-- The actual universal family's classifying map is smooth in the shared model. -/
instance classifying_shared_smooth : Groupoids.Hom.Smooth classifying.{u} :=
  Groupoids.Hom.SmoothOnSchemes.toSmooth classifying

/-- The actual universal family's classifying map is surjective in the shared model. -/
instance classifying_shared_surjective : Groupoids.Hom.Surjective classifying.{u} :=
  EllipticCurve.Moduli.surjectiveOnSchemes.toSurjective classifying_surjective
    (Groupoids.Hom.SmoothOnSchemes.representable (f := classifying))

end AlgebraicGeometry.WeierstrassScheme

namespace AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

/-- Restrict fpqc locality to the fppf tests used by the shared property bridge. -/
private theorem fppf_le_fpqc (S : Scheme.{u}) :
    AlgebraicSpace.fppfPrecoverage S ≤ AlgebraicSpace.fpqcPrecoverage S := by
  intro X R hR
  obtain ⟨𝒰, rfl⟩ := R.exists_eq_preZeroHypercover
  exact (AlgebraicSpace.ofArrows_mem_fpqcPrecoverage_iff _).mpr
    (AlgebraicSpace.fpqcCovering_of_fppfCovering
      ((AlgebraicSpace.fppfCovering_iff_mem_precoverage _ _).mpr hR))

/-- A supplied quotient comparison transports the universal family's properties
to the same quotient atlas. The triangle retains both actual maps. -/
theorem atlas_properties_of_comparison
    (e : stack.{u} ≌ EllipticCurve.moduli.{u})
    (triangle : atlas.{u} ≫ e.hom ≅
      (AlgebraicSpace.ofOverSliceEquiv WeierstrassScheme.overInt).hom ≫
        WeierstrassScheme.classifying.{u}) :
    AlgebraicGeometry.AlgebraicStack stack.{u} ∧
      Groupoids.Hom.Smooth atlas.{u} ∧ Groupoids.Hom.Surjective atlas.{u} := by
  let c := AlgebraicSpace.ofOverSliceEquiv WeierstrassScheme.overInt
  letI : MorphismProperty.IsLocalAtTarget
      (@AlgebraicSpace.Smooth EllipticCurve.Moduli.specInt.{u})
      (AlgebraicSpace.fppfPrecoverage EllipticCurve.Moduli.specInt.{u}) :=
    MorphismProperty.IsLocalAtTarget.of_le (fppf_le_fpqc _)
  letI : MorphismProperty.IsLocalAtTarget
      (@AlgebraicSpace.Surjective EllipticCurve.Moduli.specInt.{u})
      (AlgebraicSpace.fppfPrecoverage EllipticCurve.Moduli.specInt.{u}) :=
    MorphismProperty.IsLocalAtTarget.of_le (fppf_le_fpqc _)
  have hr := Groupoids.Hom.Smooth.representable (f := WeierstrassScheme.classifying.{u})
  have hr' := (relativelyRepresentableByAlgebraicSpaces.iff_of_equivalence
    c e WeierstrassScheme.classifying atlas.{u} triangle.symm).mp hr
  refine ⟨(AlgebraicGeometry.AlgebraicStack.iff_of_equivalence e).mpr inferInstance,
    ⟨hr', ?_⟩, ⟨hr', ?_⟩⟩
  · change Groupoids.Hom.has _ atlas.{u}
    apply (Groupoids.Hom.has.iff_of_equivalence
      (@AlgebraicSpace.Smooth EllipticCurve.Moduli.specInt.{u})
      c e WeierstrassScheme.classifying atlas.{u} triangle.symm hr).mp
    exact Groupoids.Hom.Smooth.of_represents
  · change Groupoids.Hom.has _ atlas.{u}
    apply (Groupoids.Hom.has.iff_of_equivalence
      (@AlgebraicSpace.Surjective EllipticCurve.Moduli.specInt.{u})
      c e WeierstrassScheme.classifying atlas.{u} triangle.symm hr).mp
    exact Groupoids.Hom.Surjective.of_represents

end AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

namespace AlgebraicGeometry.EllipticCurve

/-- The quotient of the Weierstrass scheme by admissible changes of variables is equivalent
to the moduli stack of elliptic curves, compatibly with the universal family's classifying
morphism and the quotient atlas. -/
theorem equiv_weierstrassQuotient :
    ∃ e : AlgebraicStack.WeierstrassQuotient.stack ⟶ moduli.{u},
      (FiberedCategoryOver.Groupoids.toBasedFunctor e).IsEquivalence ∧
        Nonempty
          (AlgebraicStack.WeierstrassQuotient.atlas ≫ e ≅
            (AlgebraicSpace.ofOverSliceEquiv WeierstrassScheme.overInt).hom ≫
              WeierstrassScheme.classifying.{u}) :=
  sorry

end AlgebraicGeometry.EllipticCurve

namespace AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

/-- The existing quotient comparison yields algebraicity and the shared atlas
properties. Its existential witnesses are eliminated only into this proposition;
no chosen equivalence or inverse is exported as mathematical data. -/
theorem algebraicStack_and_atlas :
    AlgebraicGeometry.AlgebraicStack stack.{u} ∧
      Groupoids.Hom.Smooth atlas.{u} ∧ Groupoids.Hom.Surjective atlas.{u} := by
  obtain ⟨f, hf, ⟨triangle⟩⟩ := EllipticCurve.equiv_weierstrassQuotient.{u}
  obtain ⟨q⟩ := hf.nonempty
  let e := Bicategory.InducedBicategory.equivalenceMk q.toEquivalence
  exact atlas_properties_of_comparison e triangle

/-- The actual Weierstrass quotient is an algebraic stack in the shared model. -/
instance instAlgebraicStack : AlgebraicGeometry.AlgebraicStack stack.{u} :=
  algebraicStack_and_atlas.{u}.1

/-- The existing quotient atlas is smooth in the shared model. -/
instance atlas_smooth : Groupoids.Hom.Smooth atlas.{u} :=
  algebraicStack_and_atlas.{u}.2.1

/-- The existing quotient atlas is surjective in the shared model. -/
instance atlas_surjective : Groupoids.Hom.Surjective atlas.{u} :=
  algebraicStack_and_atlas.{u}.2.2

end AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient
