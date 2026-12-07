module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Separation axioms for morphisms of algebraic stacks

A morphism of algebraic stacks is DM, quasi-DM, separated, or quasi-separated
according as its relative 2-diagonal is unramified, locally quasi-finite,
proper, or both quasi-compact and quasi-separated, tested on scheme-slice
representing morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- A morphism of algebraic stacks is DM if its relative 2-diagonal is
unramified. Equivalently, the fibres of such a morphism are Deligne–Mumford
stacks. -/
@[mk_iff]
class DM {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The relative 2-diagonal is unramified. -/
  unramified_diagonal :
    Groupoids.Hom.has (@AlgebraicSpace.Unramified S)
      (Hom.diagonal.{u + 1, u, u + 1} f)

namespace DM

/-- A morphism of algebraic stacks representable by algebraic spaces is DM. -/
theorem of_relativelyRepresentableByAlgebraicSpaces
    {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y}
    (hf : relativelyRepresentableByAlgebraicSpaces f) : DM f :=
  sorry

/-- The identity morphism of an algebraic stack is DM. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    DM (𝟙 X) :=
  of_relativelyRepresentableByAlgebraicSpaces
    (Groupoids.Hom.relativelyRepresentable_toSpaces
      (FiberedCategoryOver.Groupoids.relativelyRepresentable.id_mem X))

/-- The relative 2-diagonal of a DM morphism of algebraic stacks is
unramified. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [DM f] :
    Groupoids.Hom.has (@AlgebraicSpace.Unramified S)
      (Hom.diagonal.{u + 1, u, u + 1} f) :=
  DM.unramified_diagonal

end DM

/-- A morphism of algebraic stacks is quasi-DM if its relative 2-diagonal is
locally quasi-finite. Equivalently, the fibres of such a morphism are
quasi-DM. -/
@[mk_iff]
class QuasiDM {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The relative 2-diagonal is locally quasi-finite. -/
  locallyQuasiFinite_diagonal :
    Groupoids.Hom.has (@AlgebraicSpace.LocallyQuasiFinite S)
      (Hom.diagonal.{u + 1, u, u + 1} f)

namespace QuasiDM

/-- A DM morphism of algebraic stacks is quasi-DM. -/
instance of_DM {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [DM f] :
    QuasiDM f :=
  { locallyQuasiFinite_diagonal :=
      fun U y Fy fy hfy ↦ by
        letI : AlgebraicSpace.Unramified fy := (DM.spec f) y Fy fy hfy
        infer_instance }

/-- The identity morphism of an algebraic stack is quasi-DM. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    QuasiDM (𝟙 X) :=
  QuasiDM.of_DM (𝟙 X)

/-- The relative 2-diagonal of a quasi-DM morphism of algebraic stacks is
locally quasi-finite. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [QuasiDM f] :
    Groupoids.Hom.has (@AlgebraicSpace.LocallyQuasiFinite S)
      (Hom.diagonal.{u + 1, u, u + 1} f) :=
  QuasiDM.locallyQuasiFinite_diagonal

end QuasiDM

/-- A morphism of algebraic stacks is separated if its relative 2-diagonal is
proper. -/
@[mk_iff]
class Separated {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The relative 2-diagonal is a proper morphism of algebraic spaces. -/
  proper_diagonal :
    Groupoids.Hom.has (@AlgebraicSpace.Proper S)
      (Hom.diagonal.{u + 1, u, u + 1} f)

namespace Separated

/-- The identity morphism of an algebraic stack is separated. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    Separated (𝟙 X) :=
  sorry

/-- The relative 2-diagonal of a separated morphism of algebraic stacks is
proper. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [Separated f] :
    Groupoids.Hom.has (@AlgebraicSpace.Proper S)
      (Hom.diagonal.{u + 1, u, u + 1} f) :=
  Separated.proper_diagonal

end Separated

/-- A morphism of algebraic stacks is quasi-separated if its relative
2-diagonal is both quasi-compact and quasi-separated. -/
@[mk_iff]
class QuasiSeparated {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The relative 2-diagonal is quasi-compact. -/
  quasiCompact_diagonal :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiCompact S)
      (Hom.diagonal.{u + 1, u, u + 1} f)
  /-- The relative 2-diagonal is quasi-separated. -/
  quasiSeparated_diagonal :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S)
      (Hom.diagonal.{u + 1, u, u + 1} f)

namespace QuasiSeparated

/-- A separated morphism of algebraic stacks is quasi-separated. -/
instance of_separated {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [Separated f] :
    QuasiSeparated f :=
  { quasiCompact_diagonal := by
      intro U y Fy fy hfy
      letI : AlgebraicSpace.Proper fy := (Separated.spec f) y Fy fy hfy
      exact inferInstance
    quasiSeparated_diagonal := by
      intro U y Fy fy hfy
      letI : AlgebraicSpace.Proper fy := (Separated.spec f) y Fy fy hfy
      exact inferInstance }

/-- The identity morphism of an algebraic stack is quasi-separated. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    QuasiSeparated (𝟙 X) :=
  QuasiSeparated.of_separated (𝟙 X)

/-- A morphism of algebraic stacks is quasi-separated if and only if its
relative 2-diagonal is quasi-compact and quasi-separated. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    QuasiSeparated f ↔
      Groupoids.Hom.has (@AlgebraicSpace.QuasiCompact S)
          (Hom.diagonal.{u + 1, u, u + 1} f) ∧
        Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S)
          (Hom.diagonal.{u + 1, u, u + 1} f) := by
    constructor
    · intro h
      exact ⟨h.quasiCompact_diagonal, h.quasiSeparated_diagonal⟩
    · rintro ⟨hqc, hqs⟩
      exact ⟨hqc, hqs⟩

/-- The relative 2-diagonal of a quasi-separated morphism of algebraic stacks
is quasi-compact and quasi-separated. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [QuasiSeparated f] :
    Groupoids.Hom.has (@AlgebraicSpace.QuasiCompact S)
        (Hom.diagonal.{u + 1, u, u + 1} f) ∧
      Groupoids.Hom.has (@AlgebraicSpace.QuasiSeparated S)
        (Hom.diagonal.{u + 1, u, u + 1} f) := by
    exact ⟨QuasiSeparated.quasiCompact_diagonal, QuasiSeparated.quasiSeparated_diagonal⟩

end QuasiSeparated

/-- The relative 2-diagonal of a morphism of algebraic stacks is representable
by algebraic spaces. -/
theorem relativelyRepresentable_diagonal {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    relativelyRepresentableByAlgebraicSpaces
      (Hom.diagonal.{u + 1, u, u + 1} f) :=
  sorry

end AlgebraicGeometry.AlgebraicStack
