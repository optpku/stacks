module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Representability
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet.Representability
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching objects as matching tuples

For truncated simplicial sets, the canonical matching object is canonically isomorphic to the
explicit matching-tuple type. This file owns both the pointwise comparison and its natural
bundling over truncated simplicial sets.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple

namespace representableBy

/-- The universal face selected by the tuple representation is the corresponding tuple
projection. -/
@[simp, stacks 0189 "tuple representation on universal faces"]
theorem π {n : ℕ} (U : SSet.Truncated.{u} n) (i : Fin (n + 2)) :
    matching.FaceFamily.π (Tuple.representableBy U) i = Tuple.π U i := by
  rfl

/-- The universal degeneracy selected by the tuple representation is the explicit tuple
degeneracy. -/
@[simp, stacks 0189 "tuple representation on universal degeneracies"]
theorem σ {n : ℕ} (U : SSet.Truncated.{u} n) (j : Fin (n + 1)) :
    matching.FaceFamily.σ (Tuple.representableBy U) j = Tuple.σ U j := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Tuple.ext
  intro i
  rfl

end representableBy

end CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple

namespace CategoryTheory.SimplicialObject.Truncated.matching.object

/-- The canonical matching object of a truncated simplicial set is isomorphic to its explicit
type of compatible face tuples. -/
@[stacks 0189 "matching object as compatible tuples"]
noncomputable def tupleIso {n : ℕ} (U : SSet.Truncated.{u} n) :
    matching.object U ≅ matching.FaceFamily.Tuple U :=
  Functor.RepresentableBy.uniqueUpToIso
    (matching.object.representableBy U)
    (matching.FaceFamily.Tuple.representableBy U)

namespace tupleIso

/-- The forward matching-object/tuple comparison identifies every face projection. -/
@[reassoc (attr := simp), stacks 0189 "matching-object tuple comparison on faces"]
theorem hom_π {n : ℕ} (U : SSet.Truncated.{u} n) (i : Fin (n + 2)) :
    (tupleIso U).hom ≫ matching.FaceFamily.Tuple.π U i =
      matching.object.face U i := by
  change (𝟙 (matching.object U)) ≫ matching.object.face U i = _
  exact Category.id_comp _

/-- The canonical matching-object degeneracy becomes the explicit tuple degeneracy under the
matching-object/tuple comparison. -/
@[reassoc (attr := simp), stacks 0189 "matching-object tuple comparison on degeneracies"]
theorem σ_hom {n : ℕ} (U : SSet.Truncated.{u} n) (j : Fin (n + 1)) :
    matching.object.σ U j ≫ (tupleIso U).hom =
      matching.FaceFamily.Tuple.σ U j := by
  apply ConcreteCategory.hom_ext
  intro x
  apply matching.FaceFamily.Tuple.ext
  intro i
  change matching.FaceFamily.Tuple.π U i
      ((tupleIso U).hom (matching.object.σ U j x)) =
    matching.FaceFamily.Tuple.π U i (matching.FaceFamily.Tuple.σ U j x)
  rw [matching.FaceFamily.Tuple.σ.face]
  exact (ConcreteCategory.congr_hom (hom_π U i)
    (matching.object.σ U j x)).trans
      (ConcreteCategory.congr_hom (matching.object.σ.face U i j) x)

/-- The inverse matching-object/tuple comparison identifies every face projection. -/
@[reassoc (attr := simp), stacks 0189 "inverse matching-object tuple comparison on faces"]
theorem inv_face {n : ℕ} (U : SSet.Truncated.{u} n) (i : Fin (n + 2)) :
    (tupleIso U).inv ≫ matching.object.face U i =
      matching.FaceFamily.Tuple.π U i := by
  rw [← hom_π U i, Iso.inv_hom_id_assoc]

/-- The inverse matching-object/tuple comparison carries an explicit tuple degeneracy to the
canonical matching-object degeneracy. -/
@[reassoc (attr := simp), stacks 0189 "inverse matching-object tuple comparison on degeneracies"]
theorem σ_inv {n : ℕ} (U : SSet.Truncated.{u} n) (j : Fin (n + 1)) :
    matching.FaceFamily.Tuple.σ U j ≫ (tupleIso U).inv =
      matching.object.σ U j := by
  rw [← σ_hom U j, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The pointwise matching-object/tuple comparisons are natural in the truncated simplicial
set. -/
@[stacks 0189 "naturality of the matching-object tuple comparison"]
theorem hom_naturality {n : ℕ} {U V : SSet.Truncated.{u} n} (α : U ⟶ V) :
    matching.map α ≫ (tupleIso V).hom =
      (tupleIso U).hom ≫ matching.FaceFamily.Tuple.map α := by
  apply ConcreteCategory.hom_ext
  intro x
  apply matching.FaceFamily.Tuple.ext
  intro i
  have h := matching.map_face α i
  have h₁ := ConcreteCategory.congr_hom (hom_π V i) (matching.map α x)
  have h₂ := ConcreteCategory.congr_hom (hom_π U i) x
  simp only [ConcreteCategory.comp_apply, matching.FaceFamily.Tuple.π.apply] at h₂
  simpa only [ConcreteCategory.comp_apply, matching.FaceFamily.Tuple.π.apply,
    matching.FaceFamily.Tuple.map_face, h₂] using
    h₁.trans (ConcreteCategory.congr_hom h x)

end tupleIso

end CategoryTheory.SimplicialObject.Truncated.matching.object

namespace CategoryTheory.SimplicialObject.Truncated.matching.functor

/-- The canonical matching-object functor on truncated simplicial sets is naturally isomorphic
to the explicit matching-tuple functor. -/
@[stacks 0189 "matching-object functor as compatible tuples"]
noncomputable def tupleIso (n : ℕ) :
    matching.functor (C := Type u) n ≅ matching.FaceFamily.Tuple.functor n :=
  NatIso.ofComponents (fun U ↦ matching.object.tupleIso U)
    (fun {U V} α ↦ matching.object.tupleIso.hom_naturality (U := U) (V := V) α)

namespace tupleIso

/-- The component of the functorial matching-object/tuple comparison is the canonical pointwise
comparison. -/
@[simp, stacks 0189 "component of the matching-object tuple comparison"]
theorem app {n : ℕ} (U : SSet.Truncated.{u} n) :
    (matching.functor.tupleIso n).app U = matching.object.tupleIso U := by
  rfl

/-- The natural matching-object/tuple comparison carries canonical faces to tuple
projections. -/
@[reassoc (attr := simp), stacks 0189 "natural matching-object tuple comparison on faces"]
theorem hom_π {n : ℕ} (i : Fin (n + 2)) :
    (matching.functor.tupleIso n).hom ≫
        matching.FaceFamily.Tuple.functor.π i =
      matching.functor.face (C := Type u) i := by
  apply NatTrans.ext
  funext U
  exact matching.object.tupleIso.hom_π U i

/-- The inverse natural matching-object/tuple comparison carries tuple projections to
canonical faces. -/
@[reassoc (attr := simp), stacks 0189 "inverse natural matching-object tuple comparison on faces"]
theorem inv_face {n : ℕ} (i : Fin (n + 2)) :
    (matching.functor.tupleIso n).inv ≫
        matching.functor.face (C := Type u) i =
      matching.FaceFamily.Tuple.functor.π i := by
  apply NatTrans.ext
  funext U
  exact matching.object.tupleIso.inv_face U i

/-- The forward functorial comparison carries the canonical matching-object degeneracy at each
truncated simplicial set to the natural tuple degeneracy. -/
@[reassoc (attr := simp), stacks 0189 "functorial matching-object tuple comparison on degeneracies"]
theorem σ_hom_app {n : ℕ} (U : SSet.Truncated.{u} n) (j : Fin (n + 1)) :
    matching.object.σ U j ≫ (matching.functor.tupleIso n).hom.app U =
      (matching.FaceFamily.Tuple.functor.σ j).app U := by
  exact matching.object.tupleIso.σ_hom U j

/-- The inverse functorial comparison carries the natural tuple degeneracy at each truncated
simplicial set to the canonical matching-object degeneracy. -/
@[reassoc (attr := simp), stacks 0189 "inverse functorial matching-object tuple comparison on degeneracies"]
theorem σ_inv_app {n : ℕ} (U : SSet.Truncated.{u} n) (j : Fin (n + 1)) :
    (matching.FaceFamily.Tuple.functor.σ j).app U ≫
        (matching.functor.tupleIso n).inv.app U =
      matching.object.σ U j := by
  exact matching.object.tupleIso.σ_inv U j

end tupleIso

end CategoryTheory.SimplicialObject.Truncated.matching.functor
