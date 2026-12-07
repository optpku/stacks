module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Limit.DirectedAffine

/-!
# Point comparison for diagrams of schemes over a base

These explicit maps transport compatible families in a scheme presentation to
algebraic-space points. They do not select representatives of algebraic spaces.
In particular this module is independent of DirectedAffine.Points and Topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine.PointPresentation

variable {J : Type v} [Category J] {S : Scheme.{u}} (U : J ⥤ Over S)

/-- Compatible families of underlying scheme points. -/
def SchemeFamilies :=
  { x : ∀ j, (U.obj j).left //
    ∀ ⦃i j⦄ (f : i ⟶ j), (U.map f).left (x i) = x j }

/-- Compatible families of points of the represented algebraic spaces. -/
def SpaceFamilies :=
  { x : ∀ j, Points (ofOver (U.obj j)) //
    ∀ ⦃i j⦄ (f : i ⟶ j), Points.map (ofOverMap (U.map f)) (x i) = x j }

/-- Naturality of the explicit inverse on points. -/
theorem pointsEquiv_symm_naturality {X Y : Over S} (f : X ⟶ Y)
    (x : Points (ofOver X)) :
    (ofOver.pointsEquiv Y).symm (Points.map (ofOverMap f) x) =
      f.left ((ofOver.pointsEquiv X).symm x) := by
  apply (ofOver.pointsEquiv Y).injective
  rw [Equiv.apply_symm_apply, ofOver.pointsEquiv_naturality,
    Equiv.apply_symm_apply]

/-- The comparison of compatible families uses the actual two directions of
`ofOver.pointsEquiv`, rather than an inverse chosen from bijectivity. -/
def familiesEquiv : SchemeFamilies U ≃ SpaceFamilies U where
  toFun x := ⟨fun j => ofOver.pointsEquiv (U.obj j) (x.val j), by
    intro i j f
    rw [← ofOver.pointsEquiv_naturality, x.property f]⟩
  invFun x := ⟨fun j => (ofOver.pointsEquiv (U.obj j)).symm (x.val j), by
    intro i j f
    rw [← pointsEquiv_symm_naturality, x.property f]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    exact Equiv.symm_apply_apply _ _
  right_inv x := by
    apply Subtype.ext
    funext j
    exact Equiv.apply_symm_apply _ _

/-- The comparison reads each component through the scheme point equivalence. -/
@[simp] theorem familiesEquiv_apply (x : SchemeFamilies U) (j : J) :
    (familiesEquiv U x).val j = ofOver.pointsEquiv (U.obj j) (x.val j) := rfl

/-- The inverse comparison has an explicit component formula as well. -/
@[simp] theorem familiesEquiv_symm_apply (x : SpaceFamilies U) (j : J) :
    ((familiesEquiv U).symm x).val j =
      (ofOver.pointsEquiv (U.obj j)).symm (x.val j) := rfl

/-- A scheme cone supplies its compatible family by evaluating its projections. -/
def schemeConePoints (c : Cone U) (x : c.pt.left) : SchemeFamilies U :=
  ⟨fun j => (c.π.app j).left x, by
    intro i j f
    have h := congrArg (fun g => g.left x) (c.w f)
    exact h⟩

/-- The represented cone supplies its compatible family by mapping points. -/
def spaceConePoints (c : Cone U) (x : Points (ofOver c.pt)) : SpaceFamilies U :=
  familiesEquiv U (schemeConePoints U c ((ofOver.pointsEquiv c.pt).symm x))

/-- The represented cone map is stagewise the actual map on algebraic-space points. -/
theorem spaceConePoints_apply (c : Cone U) (x : Points (ofOver c.pt)) (j : J) :
    (spaceConePoints U c x).val j = Points.map (ofOverMap (c.π.app j)) x := by
  change ofOver.pointsEquiv (U.obj j)
    ((c.π.app j).left ((ofOver.pointsEquiv c.pt).symm x)) = _
  rw [ofOver.pointsEquiv_naturality]
  change Points.map (ofOverMap (c.π.app j))
    (ofOver.pointsEquiv c.pt ((ofOver.pointsEquiv c.pt).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- The comparison square for any scheme cone commutes. -/
theorem conePoints_commutes (c : Cone U) (x : c.pt.left) :
    spaceConePoints U c (ofOver.pointsEquiv c.pt x) =
      familiesEquiv U (schemeConePoints U c x) := by
  simp only [spaceConePoints, Equiv.symm_apply_apply]

/-- A proven scheme point comparison bijection transports to represented spaces. -/
theorem bijective_spaceConePoints_of_scheme (c : Cone U)
    (h : Function.Bijective (schemeConePoints U c)) :
    Function.Bijective (spaceConePoints U c) :=
  (familiesEquiv U).bijective.comp (h.comp (ofOver.pointsEquiv c.pt).symm.bijective)

/-- A proven scheme point comparison surjection transports to represented spaces. -/
theorem surjective_spaceConePoints_of_scheme (c : Cone U)
    (h : Function.Surjective (schemeConePoints U c)) :
    Function.Surjective (spaceConePoints U c) :=
  (familiesEquiv U).surjective.comp (h.comp (ofOver.pointsEquiv c.pt).symm.surjective)


section Directed

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (V : OrderDual I ⥤ Over S)
variable [∀ {i j : OrderDual I} (f : i ⟶ j),
  IsAffineHom ((V.map f).left)]

/-- For an actual limiting scheme cone with affine transitions, the canonical
point map is bijective. No point-comparison hypothesis is required. -/
theorem bijective_schemeConePoints (c : Cone V) (hc : IsLimit c) :
    Function.Bijective (schemeConePoints V c) := by
  letI {i i' : I} (h : i ≤ i') :
      IsAffineHom ((V ⋙ Over.forget S).map (homOfLE h)) :=
    inferInstanceAs (IsAffineHom ((V.map (homOfLE h :
      OrderDual.toDual i' ⟶ OrderDual.toDual i)).left))
  exact Scheme.Limit.DirectedAffine.bijective_sectionOfCone
    (V ⋙ Over.forget S) ((Over.forget S).mapCone c)
    (isLimitOfPreserves (Over.forget S) hc)

/-- The comparison on represented-space points is bijective for the same
geometric cone, using the explicit directions of `ofOver.pointsEquiv`. -/
theorem bijective_spaceConePoints (c : Cone V) (hc : IsLimit c) :
    Function.Bijective (spaceConePoints V c) :=
  bijective_spaceConePoints_of_scheme V c (bijective_schemeConePoints V c hc)

/-- In particular the relation comparison is surjective whenever its actual
scheme cone is limiting and its transitions are affine. -/
theorem surjective_spaceConePoints (c : Cone V) (hc : IsLimit c) :
    Function.Surjective (spaceConePoints V c) :=
  (bijective_spaceConePoints V c hc).surjective

end Directed

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine.PointPresentation
