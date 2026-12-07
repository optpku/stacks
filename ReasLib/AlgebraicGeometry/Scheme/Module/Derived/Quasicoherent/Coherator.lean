module

public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Compact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-! The Brown construction below takes its generating family as data. In particular,
it does not select a global object from the geometric generator existence theorem.
The qcqs existence instance eliminates that theorem only into a proposition. -/

section GeneratingFamily

variable (X : Scheme.{u}) {I : Type u}
  (E : I → Scheme.ModuleDerived.Quasicoherent X)
  (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E)

/-- The telescope-valued Brown coherator for a specified small compact generating family.
No compactness or separation assumption on the scheme is needed once the family is given. -/
noncomputable def inclusionCoheratorOfGeneratingFamily :
    RingedSpace.ModuleDerived X.toRingedSpace ⥤ Scheme.ModuleDerived.Quasicoherent X :=
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent X) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion X)
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion X).CommShift ℤ := inferInstance
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion X).IsTriangulated := inferInstance
  letI : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (Scheme.ModuleDerived.Quasicoherent.inclusion X) := fun _ ↦ inferInstance
  let S := BrownRepresentability.SmallSet.shiftedGenerators E
  let hsmall : ∀ K : S, ∀ n : ℤ, ∀ Y : RingedSpace.ModuleDerived X.toRingedSpace,
      Small.{u} ((Scheme.ModuleDerived.Quasicoherent.inclusion X).obj (K.1⟦n⟧) ⟶ Y) :=
    fun _ _ _ ↦ inferInstance
  Functor.Brown.SmallSet.rightAdjointOfSet
    (Scheme.ModuleDerived.Quasicoherent.inclusion X) S hsmall
    (BrownRepresentability.SmallSet.shiftedGenerators_isSet E hcompact hgen)

/-- The specified Brown adjunction on the same telescope-valued coherator. -/
noncomputable def inclusionCoheratorAdjunctionOfGeneratingFamily :
    Scheme.ModuleDerived.Quasicoherent.inclusion X ⊣
      inclusionCoheratorOfGeneratingFamily X E hcompact hgen :=
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent X) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion X)
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion X).CommShift ℤ := inferInstance
  letI : (Scheme.ModuleDerived.Quasicoherent.inclusion X).IsTriangulated := inferInstance
  letI : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (Scheme.ModuleDerived.Quasicoherent.inclusion X) := fun _ ↦ inferInstance
  let S := BrownRepresentability.SmallSet.shiftedGenerators E
  let hsmall : ∀ K : S, ∀ n : ℤ, ∀ Y : RingedSpace.ModuleDerived X.toRingedSpace,
      Small.{u} ((Scheme.ModuleDerived.Quasicoherent.inclusion X).obj (K.1⟦n⟧) ⟶ Y) :=
    fun _ _ _ ↦ inferInstance
  Functor.Brown.SmallSet.adjunctionOfSet
    (Scheme.ModuleDerived.Quasicoherent.inclusion X) S hsmall
    (BrownRepresentability.SmallSet.shiftedGenerators_isSet E hcompact hgen)

end GeneratingFamily

/-- For a quasi-compact and quasi-separated scheme, the inclusion of derived modules with
quasi-coherent cohomology into all derived modules admits a right adjoint. The geometric
witness is eliminated only into `IsLeftAdjoint`, not selected as global generator data. -/
instance inclusionIsLeftAdjoint (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    (Scheme.ModuleDerived.Quasicoherent.inclusion X).IsLeftAdjoint := by
  obtain ⟨I, E, _hperfect, hcompact, hgen⟩ :=
    exists_small_compact_generatingFamily (X := X)
  exact (inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen).isLeftAdjoint

section Canonical

variable (X : Scheme.{u})
  [CompactSpace X] [QuasiSeparatedSpace X]

/-- The canonical coherator exposed by the inclusion's chosen right adjoint.

This is the single public owner used by source-facing constructions.  The Brown
construction above supplies a concrete comparison for every specified compact
generating family; uniqueness of right adjoints identifies it with this owner. -/
noncomputable def inclusionCoherator :
    RingedSpace.ModuleDerived X.toRingedSpace ⥤ Scheme.ModuleDerived.Quasicoherent X :=
  (Scheme.ModuleDerived.Quasicoherent.inclusion X).rightAdjoint

/-- The canonical inclusion--coherator adjunction. -/
noncomputable def inclusionCoheratorAdjunction :
    Scheme.ModuleDerived.Quasicoherent.inclusion X ⊣ inclusionCoherator X :=
  Adjunction.ofIsLeftAdjoint (Scheme.ModuleDerived.Quasicoherent.inclusion X)

end Canonical

section Explicit

variable (X : Scheme.{u})
  (hleft : (Scheme.ModuleDerived.Quasicoherent.inclusion X).IsLeftAdjoint)

/-- Explicit-proof form used at source-facing definitions whose geometric instances
are introduced only inside the body. -/
noncomputable def inclusionCoheratorOfIsLeftAdjoint :
    RingedSpace.ModuleDerived X.toRingedSpace ⥤ Scheme.ModuleDerived.Quasicoherent X :=
  (Scheme.ModuleDerived.Quasicoherent.inclusion X).rightAdjoint

noncomputable def inclusionCoheratorAdjunctionOfIsLeftAdjoint :
    Scheme.ModuleDerived.Quasicoherent.inclusion X ⊣
      inclusionCoheratorOfIsLeftAdjoint X hleft :=
  Adjunction.ofIsLeftAdjoint (Scheme.ModuleDerived.Quasicoherent.inclusion X)

end Explicit

section Comparison

variable (X : Scheme.{u}) [(Scheme.ModuleDerived.Quasicoherent.inclusion X).IsLeftAdjoint]
  {I : Type u} (E : I → Scheme.ModuleDerived.Quasicoherent X)
  (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E)

/-- The legacy chosen right adjoint is compared with the specified Brown construction
by uniqueness of right adjoints, with no isomorphism supplied as an extra input. -/
noncomputable def inclusionRightAdjointIsoOfGeneratingFamily :
    (Scheme.ModuleDerived.Quasicoherent.inclusion X).rightAdjoint ≅
      inclusionCoheratorOfGeneratingFamily X E hcompact hgen :=
  (Adjunction.ofIsLeftAdjoint (Scheme.ModuleDerived.Quasicoherent.inclusion X)).rightAdjointUniq
    (inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen)

/-- Transport of the legacy counit uses the counit of this same Brown adjunction. -/
theorem inclusionRightAdjointIsoOfGeneratingFamily_hom_counit
    (K : RingedSpace.ModuleDerived X.toRingedSpace) :
    (Scheme.ModuleDerived.Quasicoherent.inclusion X).map
        ((inclusionRightAdjointIsoOfGeneratingFamily X E hcompact hgen).hom.app K) ≫
      (inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen).counit.app K =
      (Adjunction.ofIsLeftAdjoint
        (Scheme.ModuleDerived.Quasicoherent.inclusion X)).counit.app K :=
  Adjunction.rightAdjointUniq_hom_app_counit
    (Adjunction.ofIsLeftAdjoint (Scheme.ModuleDerived.Quasicoherent.inclusion X))
    (inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen) K

/-- Morphisms transported to the Brown coherator commute with its actual functor map. -/
theorem inclusionRightAdjointIsoOfGeneratingFamily_naturality
    {K L : RingedSpace.ModuleDerived X.toRingedSpace} (f : K ⟶ L) :
    (Scheme.ModuleDerived.Quasicoherent.inclusion X).rightAdjoint.map f ≫
        (inclusionRightAdjointIsoOfGeneratingFamily X E hcompact hgen).hom.app L =
      (inclusionRightAdjointIsoOfGeneratingFamily X E hcompact hgen).hom.app K ≫
        (inclusionCoheratorOfGeneratingFamily X E hcompact hgen).map f :=
  (inclusionRightAdjointIsoOfGeneratingFamily X E hcompact hgen).hom.naturality f

set_option backward.isDefEq.respectTransparency false in
/-- Adjuncts are transported by the same uniqueness isomorphism and counit comparison. -/
theorem inclusionRightAdjointIsoOfGeneratingFamily_homEquiv
    (P : Scheme.ModuleDerived.Quasicoherent X)
    (K : RingedSpace.ModuleDerived X.toRingedSpace)
    (f : (Scheme.ModuleDerived.Quasicoherent.inclusion X).obj P ⟶ K) :
    (Adjunction.ofIsLeftAdjoint
        (Scheme.ModuleDerived.Quasicoherent.inclusion X)).homEquiv P K f ≫
        (inclusionRightAdjointIsoOfGeneratingFamily X E hcompact hgen).hom.app K =
      (inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen).homEquiv P K f := by
  apply ((inclusionCoheratorAdjunctionOfGeneratingFamily X E hcompact hgen).homEquiv
    P K).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, inclusionRightAdjointIsoOfGeneratingFamily_hom_counit,
    ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

end Comparison

end AlgebraicGeometry.Scheme.DerivedQCoh
