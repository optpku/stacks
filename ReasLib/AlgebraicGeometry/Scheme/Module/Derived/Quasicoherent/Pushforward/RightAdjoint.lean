module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Coproduct
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Derived pushforward between quasi-compact quasi-separated schemes has a right adjoint. -/
instance pushforwardIsLeftAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    (pushforwardCohomologyIn f).IsLeftAdjoint := by
  letI : Functor.RightDerived.EverywhereDefined
      (Functor.Homotopy.toDerived (RingedSpace.Hom.pushforward f.toShHom))
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (ComplexShape.up ℤ)) :=
    RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent X) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion X)
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent Y) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion Y)
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) := inferInstance
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) := inferInstance
  letI : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).IsStableUnderShift ℤ :=
    inferInstance
  letI : (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).IsStableUnderShift ℤ :=
    inferInstance
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion X).CommShift ℤ := inferInstance
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion Y).CommShift ℤ := inferInstance
  letI : ((Scheme.ModuleDerived.Quasicoherent.inclusion X) ⋙
      RingedSpace.moduleDerivedPushforward f.toShHom).CommShift ℤ :=
    Functor.CommShift.comp _ _
  letI : (pushforwardCohomologyIn f).CommShift ℤ :=
    Functor.CommShift.ofComp
      (pushforwardCohomologyIn.inclusionIso f) ℤ
  letI : NatTrans.CommShift (pushforwardCohomologyIn.inclusionIso f).hom ℤ :=
    Functor.CommShift.ofComp_compatibility _ _
  letI : ((Scheme.ModuleDerived.Quasicoherent.inclusion X) ⋙
      RingedSpace.moduleDerivedPushforward f.toShHom).IsTriangulated := inferInstance
  letI : (pushforwardCohomologyIn f ⋙
      Scheme.ModuleDerived.Quasicoherent.inclusion Y).IsTriangulated := by
    rw [Functor.isTriangulated_iff_of_iso
      (pushforwardCohomologyIn.inclusionIso f)]
    infer_instance
  letI : (pushforwardCohomologyIn f).IsTriangulated := by
    exact ObjectProperty.isTriangulated_lift _ _ _
  obtain ⟨I, E, hperfect, hcompact, hgen⟩ :=
    exists_small_compact_generatingFamily (X := X)
  let E' : ULift.{u + 1} I → Scheme.ModuleDerived.Quasicoherent X :=
    fun i ↦ E i.down
  letI : Small.{u} (ULift.{u + 1} I) := small_of_injective
    (Equiv.ulift : ULift.{u + 1} I ≃ I).injective
  have hgen' : IsGeneratingFamily E' := by
    have heq : ObjectProperty.ofObj E' = ObjectProperty.ofObj E := by
      ext K
      constructor
      · rintro ⟨i⟩
        exact ObjectProperty.ofObj_apply E i.down
      · rintro ⟨i⟩
        exact ObjectProperty.ofObj_apply E' (ULift.up i)
    simpa only [IsGeneratingFamily, heq] using hgen
  apply Functor.Brown.SmallSet.isLeftAdjoint_ofCompactGeneratingFamilyAt.{u, u + 1, u + 1, u + 1, u + 1}
    E' (fun i ↦ hcompact i.down) hgen' (pushforwardCohomologyIn f)
  intro K n Y'
  infer_instance

/-- Proper, flat, finitely presented pushforward has a right adjoint over an arbitrary
base scheme. Unlike the compact-generation instance above, this statement does not require
absolute quasi-compactness or quasi-separatedness of either scheme.

This is a propositional existence interface, not an instance choosing right-adjoint data.
In particular it can be used to state existence of a dualizing sheaf together with its
properties without defining data by selecting from this existence statement. -/
theorem pushforwardIsLeftAdjoint_of_proper_flat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] :
    (pushforwardCohomologyIn f).IsLeftAdjoint := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
