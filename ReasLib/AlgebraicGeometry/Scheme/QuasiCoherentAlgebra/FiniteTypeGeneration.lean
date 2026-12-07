module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.FiniteType

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- An algebra sheaf is of finite type if its structure map on every affine open is a
finite type ring homomorphism. For quasi-coherent algebra sheaves this is the affine-local
definition preceding Stacks, Tag 05JT. -/
def finiteTypeProperty (S : Scheme.{u}) :
    ObjectProperty (Under (schemeCommRingSheaf S)) :=
  fun B ↦ ∀ (U : S.Opens), IsAffineOpen U →
    ((InducedCategory.Hom.hom B.hom).app (Opposite.op U)).hom.FiniteType

/-- The subalgebras of a quasi-coherent algebra sheaf whose carrier algebras are
quasi-coherent and of finite type. -/
def finiteTypeQuasiCoherentSubalgebras {S : Scheme.{u}} (A : S.QcAlgebraUnder) :
    Set (Subobject A.obj) :=
  { B | qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
      finiteTypeProperty S (B : Under (schemeCommRingSheaf S)) }

/-- A subalgebra belongs to `finiteTypeQuasiCoherentSubalgebras A` exactly when its carrier
algebra is quasi-coherent and of finite type. -/
@[simp] theorem mem_finiteTypeQuasiCoherentSubalgebras
    {S : Scheme.{u}} (A : S.QcAlgebraUnder) (B : Subobject A.obj) :
    B ∈ finiteTypeQuasiCoherentSubalgebras A ↔
      qcAlgebraUnderProperty S (B : Under (schemeCommRingSheaf S)) ∧
        finiteTypeProperty S (B : Under (schemeCommRingSheaf S)) :=
  Iff.rfl

/-- On a quasi-compact quasi-separated scheme, the finite-type quasi-coherent subalgebras of
a quasi-coherent algebra sheaf are directed by inclusion and have supremum the whole algebra. -/
theorem finiteTypeQuasiCoherentSubalgebras_isDirectedColimit
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (A : S.QcAlgebraUnder) :
    DirectedOn (· ≤ ·) (finiteTypeQuasiCoherentSubalgebras A) ∧
      IsLUB (finiteTypeQuasiCoherentSubalgebras A) (⊤ : Subobject A.obj) := sorry

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
