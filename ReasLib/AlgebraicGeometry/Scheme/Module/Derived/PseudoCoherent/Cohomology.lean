module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

@[expose] public section

/-!
# Cohomology of pseudo-coherent derived modules on schemes

Pseudo-coherence of a derived module on a scheme controls the quasicoherence of its
cohomology sheaves.
-/

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent

variable {X : Scheme.{u}} {E : RingedSpace.ModuleDerived X.toRingedSpace} {m i : ℤ}

/-- The cohomology sheaves of an `m`-pseudo-coherent derived module in degrees strictly
above `m` are quasicoherent. -/
theorem higherCohomology_isQuasicoherent
    (hE : RingedSpace.ModuleDerived.IsMPseudoCoherent E m) (hi : m < i) :
    (RingedSpace.ModuleDerived.cohomologySheaf E i).IsQuasicoherent := sorry

/-- The degree-`m` cohomology sheaf of an `m`-pseudo-coherent derived module is a quotient
of a quasicoherent module. -/
theorem exists_quasicoherent_epi
    (hE : RingedSpace.ModuleDerived.IsMPseudoCoherent E m) :
    ∃ F : RingedSpace.QCoh X.toRingedSpace,
      ∃ f : F.obj ⟶ RingedSpace.ModuleDerived.cohomologySheaf E m, Epi f := sorry

/-- A pseudo-coherent derived module on a scheme has quasicoherent cohomology in every
degree. -/
theorem derivedQuasiCoherentModuleProperty
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) E := by
  intro i
  exact higherCohomology_isQuasicoherent
    ((RingedSpace.ModuleDerived.isPseudoCoherent_iff_forall_isMPseudoCoherent E).mp hE
      (i - 1)) (by omega)

/-- Regard a pseudo-coherent object as an object with quasicoherent cohomology.
The underlying derived object is unchanged; only its property proof is added. -/
def quasicoherentObject (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
  ⟨E, derivedQuasiCoherentModuleProperty hE⟩

@[simp] theorem quasicoherentObject_obj (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    (quasicoherentObject E hE).obj = E := rfl

end AlgebraicGeometry.Scheme.ModuleDerived.PseudoCoherent
