module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Proper morphisms of algebraic spaces

A morphism of algebraic spaces is proper when it is separated, of finite type,
and universally closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is proper if it is separated, of finite type,
and universally closed. -/
@[mk_iff]
class Proper {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop
    extends Separated f, FiniteType f, UniversallyClosed f

namespace Proper

/-- A proper morphism of algebraic spaces is separated, of finite type, and
universally closed. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Proper f] :
    Separated f ∧ FiniteType f ∧ UniversallyClosed f :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The identity morphism of an algebraic space is proper. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Proper (𝟙 X) :=
  by constructor

/-- An isomorphism of algebraic spaces is proper. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [IsIso f] : Proper f :=
  letI : UniversallyClosed f :=
    { universally_isClosedMap := by
        intro X' Y' i₁ i₂ f' h
        letI : IsIso f' := h.isIso_fst_of_isIso
        change IsClosedMap (Points.map f')
        apply IsClosedMap.of_inverse (Points.continuous_map (inv f'))
        · intro x
          rw [← Points.map_comp]
          simp
        · intro y
          rw [← Points.map_comp]
          simp }
  by constructor

/-- A separated, finite type, and universally closed morphism of algebraic
spaces is proper. -/
instance instOfSeparatedFiniteTypeUniversallyClosed {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Separated f] [FiniteType f]
    [UniversallyClosed f] : Proper f :=
  by constructor

end Proper

end AlgebraicGeometry.AlgebraicSpace
