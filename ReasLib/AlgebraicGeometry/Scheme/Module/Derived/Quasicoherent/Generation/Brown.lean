module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Compact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Small
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.SmallSet

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Brown representability for an explicitly supplied compact generating family.
The family, its compactness, generation, and shifted-value smallness are all
arguments, so the representer is produced by the Brown construction rather than
selected from an existence proposition. -/
theorem brownRepresentability_of_compactGeneratingFamily
    {X : Scheme.{u}}
    (H : (Scheme.ModuleDerived.Quasicoherent X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (hH : H.rightOp.IsHomological)
    [∀ J : Type u, PreservesLimitsOfShape (Discrete J) H]
    {I : Type u} [Small.{u} I]
    (E : I → Scheme.ModuleDerived.Quasicoherent X)
    (hperfect : ∀ i, RingedSpace.ModuleDerived.IsPerfect (E i).obj)
    (hcompact : ∀ i, IsCompactObject (E i))
    (hgen : IsGeneratingFamily E)
    (hsmall : ∀ (P : Scheme.ModuleDerived.Quasicoherent X),
      RingedSpace.ModuleDerived.IsPerfect P.obj →
      ∀ n : ℤ, Small.{u} (H.obj (op (P⟦n⟧)))) :
    ∃ K : Scheme.ModuleDerived.Quasicoherent X,
      Nonempty (preadditiveYoneda.obj K ≅ H) := by
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent X) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion X)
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
  have hset := BrownRepresentability.SmallSet.shiftedGenerators_isSet.{u, u + 1, u + 1, u + 1}
    E' (fun i ↦ hcompact i.down) hgen'
  apply BrownRepresentability.SmallSet.existsRepresentation.{u, u + 1, u + 1}
    H hH (BrownRepresentability.SmallSet.shiftedGenerators E') hset
  intro K n
  obtain ⟨K, hK⟩ := K
  obtain ⟨⟨i, m⟩, rfl⟩ := hK
  let e := (shiftFunctorAdd (Scheme.ModuleDerived.Quasicoherent X) m n).app (E' i)
  letI := hsmall (E i.down) (hperfect i.down) (m + n)
  exact small_of_injective (H.mapIso e.op).addCommGroupIsoToAddEquiv.injective

end AlgebraicGeometry.Scheme.DerivedQCoh
