module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# Duality base-change maps

A base-change component induces a morphism between the corresponding values of a chosen
contravariant-covariant Hom functor by functoriality in its second argument.
Use `(rHom.obj (Opposite.op M)).map baseChange` directly; the morphism operation and its
functoriality API belong to `CategoryTheory.Functor`.
-/
