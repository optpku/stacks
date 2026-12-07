module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

set_option backward.isDefEq.respectTransparency false in
/-- The displayed cell models, their actual augmentations and pullback on maps between those
models supply source-definedness, rather than only existence of a Kan limit. -/
instance everywhereDefined_pullback
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Functor.LeftDerived.EverywhereDefined
      (Functor.Homotopy.toDerived (Modules.pullback f))
      (HomotopyCategory.quasiIso Y.Modules (up ℤ)) := by
  let q := HomotopyCategory.quotient Y.Modules (up ℤ)
  let P : ObjectProperty (HomotopyCategory Y.Modules (up ℤ)) :=
    fun K => ∃ M : CochainComplex Y.Modules ℤ,
      K = q.obj (SheafOfModules.CellReplacement.model M)
  apply Functor.LeftDerived.EverywhereDefined.of_subset
    (Functor.Homotopy.toDerived (Modules.pullback f))
    (HomotopyCategory.quasiIso Y.Modules (up ℤ)) P
  · intro K
    refine ⟨q.obj (SheafOfModules.CellReplacement.model K.as),
      q.map (SheafOfModules.CellReplacement.augmentation K.as), ⟨K.as, rfl⟩, ?_⟩
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    exact (HomologicalComplex.mem_quasiIso_iff _).2
      (SheafOfModules.CellReplacement.augmentation_quasiIso K.as)
  · intro K L s hK hL hs
    obtain ⟨K, rfl⟩ := hK
    obtain ⟨L, rfl⟩ := hL
    obtain ⟨a, rfl⟩ := q.map_surjective s
    have ha : QuasiIso a := (HomologicalComplex.mem_quasiIso_iff _).1
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 hs)
    haveI := Modules.CellModels.map_quasiIso_between_models f a ha
    dsimp only [Functor.Homotopy.toDerived, Functor.comp_map]
    rw [Functor.mapHomotopyCategory_map]
    apply Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (up ℤ))
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)

/-- Module pullback is pointwise left derivable at every homotopy complex. -/
instance hasPointwiseLeftDerivedFunctorAt_pullback
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (K : HomotopyCategory Y.Modules (up ℤ)) :
    (Functor.Homotopy.toDerived (Modules.pullback f)).HasPointwiseLeftDerivedFunctorAt
      (HomotopyCategory.quasiIso Y.Modules (up ℤ)) K := inferInstance

/-- Concrete derived pullback commutes with integer shifts through its canonical
comparison with total left derived pullback. -/
noncomputable instance pullback.commShift
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (pullback f).CommShift ℤ :=
  Functor.CommShift.ofIso (pullbackIsoTotalLeftDerived f).symm ℤ

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
