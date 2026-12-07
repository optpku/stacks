module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Coproduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.CategoryTheory.Filtration.Sequential.Successive

/-!
# Property P for differential graded modules

Property P is the intrinsic cellular filtration of a right module over a differential graded
algebra.  Its cells are coproducts of shifts of the regular module.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DifferentialGradedModule
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace PropertyP

/-- A chosen coproduct presentation of a right DG `A`-module by shifts of the regular module.
The indexing type and the shift of every summand remain available to downstream constructions. -/
@[stacks 09KK "chosen coproduct of shifts of the regular differential graded module"]
structure Piece (P : DifferentialGradedModule.{u, v} A) where
  /-- The indexing type of regular-module summands. -/
  index : Type v
  /-- The shift of each regular-module summand. -/
  degree : index → ℤ
  /-- The selected identification with the coproduct of shifted regular modules, using
  the single-diagram witness supplied by the concrete direct-sum cofan. -/
  iso : letI := Coproduct.hasColimit (fun i : index ↦
      DifferentialGradedModule.shift A.regularModule (degree i))
    P ≅ ∐ fun i : index ↦ DifferentialGradedModule.shift A.regularModule (degree i)

/-- A right DG `A`-module is a coproduct of shifts of the regular module when it merely admits
such a concrete presentation. -/
@[stacks 09KK "coproducts of shifts of the regular differential graded module"]
def IsCoproductOfShifts : ObjectProperty (DifferentialGradedModule.{u, v} A) :=
  fun P ↦ Nonempty (Piece A P)

namespace Piece

/-- The shifted regular DG-module represented by one summand of a property-P piece. -/
@[stacks 09KK "summand of a property-P piece"]
abbrev summand {B : CochainDGAlgebra.{u, v} R}
    {P : DifferentialGradedModule.{u, v} B}
    (Q : Piece B P) (i : Q.index) : DifferentialGradedModule.{u, v} B :=
  DifferentialGradedModule.shift B.regularModule (Q.degree i)

/-- The coproduct injection of a chosen summand into a property-P piece. -/
@[stacks 09KK "injection of a property-P summand"]
noncomputable abbrev ι {B : CochainDGAlgebra.{u, v} R}
    {P : DifferentialGradedModule.{u, v} B}
    (Q : Piece B P) (i : Q.index) : Q.summand i ⟶ P := by
  letI := Coproduct.hasColimit (fun j : Q.index ↦ Q.summand j)
  exact Sigma.ι (fun j : Q.index ↦ Q.summand j) i ≫ Q.iso.inv

/-- The canonical map between property-P summands whose chosen shifts have equal degrees. -/
@[stacks 09KK "comparison of equal-degree property-P summands"]
abbrev summandEqToHom {B : CochainDGAlgebra.{u, v} R}
    {P Q : DifferentialGradedModule.{u, v} B}
    (D : Piece B P) (D' : Piece B Q) (i : D.index) (j : D'.index)
    (h : D.degree i = D'.degree j) : D.summand i ⟶ D'.summand j :=
  eqToHom (congrArg (DifferentialGradedModule.shift B.regularModule) h)

/-- The canonical projection from a chosen coproduct piece to one summand.

The component at the selected index is transported along the index equality, while every
other component is zero.  Thus the projection is defined from the actual coproduct colimit
and the chosen presentation isomorphism, rather than from an additional splitting datum.
-/
noncomputable def π {B : CochainDGAlgebra.{u, v} R}
    {P : DifferentialGradedModule.{u, v} B} (Q : Piece B P) (i : Q.index) :
    P ⟶ Q.summand i := by
  classical
  letI : HasColimit (Discrete.functor (fun j : Q.index ↦ Q.summand j)) :=
    DifferentialGradedModule.Coproduct.hasColimit (fun j : Q.index ↦ Q.summand j)
  exact Q.iso.hom ≫ Sigma.desc (fun j ↦
    if h : j = i then eqToHom (congrArg Q.summand h) else 0)

/-- The canonical projection is a retraction of the corresponding coproduct injection. -/
@[simp] theorem ι_π {B : CochainDGAlgebra.{u, v} R}
    {P : DifferentialGradedModule.{u, v} B} (Q : Piece B P) (i : Q.index) :
    Q.ι i ≫ Q.π i = 𝟙 (Q.summand i) := by
  classical
  letI : HasColimit (Discrete.functor (fun j : Q.index ↦ Q.summand j)) :=
    DifferentialGradedModule.Coproduct.hasColimit (fun j : Q.index ↦ Q.summand j)
  simp [π, PropertyP.Piece.ι, Category.assoc]

/-- A different coproduct injection has zero component under the selected projection. -/
@[simp] theorem ι_π_of_ne {B : CochainDGAlgebra.{u, v} R}
    {P : DifferentialGradedModule.{u, v} B} (Q : Piece B P) {i j : Q.index} (h : j ≠ i) :
    Q.ι j ≫ Q.π i = 0 := by
  classical
  letI : HasColimit (Discrete.functor (fun k : Q.index ↦ Q.summand k)) :=
    DifferentialGradedModule.Coproduct.hasColimit (fun k : Q.index ↦ Q.summand k)
  simp [π, PropertyP.Piece.ι, Category.assoc, h]

/-- A chosen piece presentation proves the corresponding coproduct-of-shifts property. -/
@[stacks 09KK "a property-P piece gives a coproduct-of-shifts presentation"]
theorem isCoproductOfShifts {P : DifferentialGradedModule.{u, v} A}
    (Q : Piece A P) : IsCoproductOfShifts A P := sorry

end Piece

/-- Section 22.20 (09KK): a property P filtration is a sequential filtration starting at zero,
with admissibly monic steps and explicitly presented successive coproducts of shifts of `A`. -/
@[stacks 09KK "property-P filtration"]
structure Filtration (P : DifferentialGradedModule.{u, v} A) extends
    SequentialFiltration P (admissibleMonomorphisms A) (IsCoproductOfShifts A) where
  /-- The concrete coproduct presentation of every successive piece. -/
  pieceData : ∀ n : ℕ, Piece A (piece n)

end PropertyP

/-- Section 22.20 (09KK): right DG `A`-modules admitting a property P filtration. -/
@[stacks 09KK "objects with property P"]
def HasPropertyP : ObjectProperty (DifferentialGradedModule.{u, v} A) :=
  fun P ↦ Nonempty (PropertyP.Filtration A P)

namespace PropertyP.Filtration

/-- A chosen property P filtration exhibits its ambient module as having property P. -/
@[stacks 09KK "a property-P filtration gives property P"]
theorem hasPropertyP {P : DifferentialGradedModule.{u, v} A}
    (F : Filtration A P) : HasPropertyP A P := sorry

end PropertyP.Filtration

namespace HasPropertyP

/-- Property P is invariant under isomorphism of differential graded modules. -/
@[stacks 09KK "property P is invariant under isomorphism"]
theorem of_iso {P Q : DifferentialGradedModule.{u, v} A}
    (hP : HasPropertyP A P) (e : P ≅ Q) : HasPropertyP A Q := sorry

/-- An isomorphism identifies property P on its source and target. -/
@[stacks 09KK "property P is equivalent across an isomorphism"]
theorem iff_of_iso {P Q : DifferentialGradedModule.{u, v} A} (e : P ≅ Q) :
    HasPropertyP A P ↔ HasPropertyP A Q := sorry

/-- Property P is closed under isomorphisms of differential graded modules. -/
@[stacks 09KK "property P is closed under isomorphisms"]
instance isClosedUnderIsomorphisms :
    (HasPropertyP A).IsClosedUnderIsomorphisms := sorry

end HasPropertyP

#synth (HasPropertyP A).IsClosedUnderIsomorphisms

end DifferentialGradedModule
