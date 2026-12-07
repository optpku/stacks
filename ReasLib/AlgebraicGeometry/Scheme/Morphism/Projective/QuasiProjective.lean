module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-projective scheme morphisms

This file owns quasi-projective, H-quasi-projective, and locally
quasi-projective morphism properties. H-quasi-projective morphisms are
presented by quasi-compact immersions into relative projective spaces, while
the relative-ample criterion lives with scheme modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A scheme morphism is quasi-projective when it is finite type and admits a relatively ample
module on its source. -/
@[stacks 01VW "quasi-projective morphism"]
class QuasiProjective (f : X ⟶ S) : Prop where
  /-- The morphism is of finite type. -/
  toFiniteType : Scheme.Hom.FiniteType f
  /-- A relatively ample module exists. -/
  exists_relativelyAmple :
    ∃ L : X.Modules, RelativelyAmple f L

/-- Characterize quasi-projectivity by finite type and the existence of a relatively ample
module. -/
@[stacks 01VW "quasi-projective characterization"]
theorem quasiProjective_iff :
    QuasiProjective f ↔
      Scheme.Hom.FiniteType f ∧
        ∃ L : X.Modules, RelativelyAmple f L := by
  constructor
  · intro h
    exact ⟨h.toFiniteType, h.exists_relativelyAmple⟩
  · rintro ⟨hft, hL⟩
    exact ⟨hft, hL⟩

/-- A quasi-projective morphism is separated. -/
theorem QuasiProjective.isSeparated [QuasiProjective f] :
    IsSeparated f := by
  exact isSeparated_of_exists_relativelyAmple f (QuasiProjective.exists_relativelyAmple (f := f))

/-- A quasi-projective morphism is of finite type. -/
theorem QuasiProjective.finiteType [QuasiProjective f] :
    Scheme.Hom.FiniteType f := by
  exact QuasiProjective.toFiniteType (f := f)

/-- An H-quasi-projective morphism admits a quasi-compact immersion into a finite-dimensional
relative projective space over its base. -/
@[stacks 01VW "H-quasi-projective morphism"]
class HQuasiProjective (f : X ⟶ S) : Prop where
  /-- A relative projective space and a quasi-compact immersion over the base exist. -/
  exists_presentation :
    ∃ (n : ℕ) (P : ProjectiveSpaceOver S n) (i : X ⟶ P.scheme),
      QuasiCompact i ∧ IsImmersion i ∧ i ≫ P.hom = f

/-- Extract the presentation carried by an H-quasi-projective morphism. -/
theorem HQuasiProjective.presentation
    (h : HQuasiProjective f) :
    ∃ (n : ℕ) (P : ProjectiveSpaceOver S n) (i : X ⟶ P.scheme),
      QuasiCompact i ∧ IsImmersion i ∧ i ≫ P.hom = f := by
  exact h.exists_presentation

/-- An H-quasi-projective morphism is locally of finite type. -/
theorem HQuasiProjective.locallyOfFiniteType
    (h : HQuasiProjective f) :
    LocallyOfFiniteType f := by
  obtain ⟨n, P, i, _, hi, hcomp⟩ := h.presentation
  letI := hi
  letI := P.isProjectiveBundle.isProperOfFiniteLocallyFree n
  rw [← hcomp]
  infer_instance

/-- Characterize H-quasi-projectivity by an immersion into a relative projective space. -/
theorem hQuasiProjective_iff :
    HQuasiProjective f ↔
      ∃ (n : ℕ) (P : ProjectiveSpaceOver S n) (i : X ⟶ P.scheme),
        QuasiCompact i ∧ IsImmersion i ∧ i ≫ P.hom = f := by
  constructor
  · exact HQuasiProjective.presentation
  · intro h
    exact ⟨h⟩

/-- H-quasi-projectivity implies quasi-projectivity. -/
theorem HQuasiProjective.toQuasiProjective
    (h : HQuasiProjective f) :
    QuasiProjective f := by
  have hft := h.locallyOfFiniteType
  obtain ⟨n, P, i, hqc, hi, hcomp⟩ := h.presentation
  letI := hqc
  letI := P.isProjectiveBundle.isProperOfFiniteLocallyFree n
  have hfqc : QuasiCompact f := by
    rw [← hcomp]
    infer_instance
  letI := hfqc
  let L := (Scheme.Modules.pullback i).obj P.tautologicalSheaf
  have hL : RelativelyVeryAmple f L :=
    { invertible :=
        Scheme.Modules.Invertible.pullback i P.tautologicalSheaf_isInvertible
      exists_presentation :=
        ⟨P.scheme, P.hom, ProjectiveSpaceOver.standardModule S n,
          P.isProjectiveBundle.quasicoherent, P.isProjectiveBundle, i,
          ⟨hi, hcomp, ⟨Iso.refl L⟩⟩⟩ }
  exact ⟨{ toQuasiCompact := hfqc, toLocallyOfFiniteType := hft },
    ⟨L, hL.relativelyAmple_of_quasiCompact⟩⟩

/-- An H-quasi-projective morphism is separated. -/
theorem HQuasiProjective.isSeparated [HQuasiProjective f] :
    IsSeparated f := by
  letI : QuasiProjective f := HQuasiProjective.toQuasiProjective (f := f) inferInstance
  exact QuasiProjective.isSeparated (f := f)

/-- An H-quasi-projective morphism is of finite type. -/
theorem HQuasiProjective.finiteType [HQuasiProjective f] :
    Scheme.Hom.FiniteType f := by
  letI : QuasiProjective f := HQuasiProjective.toQuasiProjective (f := f) inferInstance
  exact QuasiProjective.finiteType (f := f)

/-- A morphism is locally quasi-projective when it is quasi-projective after restricting to a
cover of the base. -/
@[stacks 01VW "locally quasi-projective morphism"]
class LocallyQuasiProjective (f : X ⟶ S) : Prop where
  /-- A target open cover on whose members the restricted morphisms are quasi-projective. -/
  exists_cover :
    ∃ 𝒰 : Scheme.OpenCover.{u} S, ∀ i : 𝒰.I₀,
      QuasiProjective (f ∣_ ((𝒰.f i).opensRange))

/-- Extract the target open cover carried by a locally quasi-projective morphism. -/
theorem LocallyQuasiProjective.openCover
    (h : LocallyQuasiProjective f) :
    ∃ 𝒰 : Scheme.OpenCover.{u} S, ∀ i : 𝒰.I₀,
      QuasiProjective (f ∣_ ((𝒰.f i).opensRange)) := by
  exact h.exists_cover

/-- A quasi-projective morphism is locally quasi-projective. -/
theorem QuasiProjective.toLocallyQuasiProjective
    (h : QuasiProjective f) :
    LocallyQuasiProjective f := by
  letI := h.toFiniteType
  obtain ⟨L, hL⟩ := h.exists_relativelyAmple
  refine ⟨S.affineCover, fun i ↦ ?_⟩
  let V := (S.affineCover.f i).opensRange
  exact
    { toFiniteType :=
        { toQuasiCompact := inferInstance
          toLocallyOfFiniteType := inferInstance }
      exists_relativelyAmple :=
        ⟨(Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj L,
          hL.of_isPullback (isPullback_morphismRestrict f V).flip⟩ }

/-- Characterize local quasi-projectivity by a target open cover. -/
theorem locallyQuasiProjective_iff :
    LocallyQuasiProjective f ↔
      ∃ 𝒰 : Scheme.OpenCover.{u} S, ∀ i : 𝒰.I₀,
        QuasiProjective (f ∣_ ((𝒰.f i).opensRange)) := by
  constructor
  · exact LocallyQuasiProjective.openCover
  · intro h
    exact ⟨h⟩

/-- A locally quasi-projective morphism is separated. -/
theorem LocallyQuasiProjective.isSeparated [LocallyQuasiProjective f] :
    IsSeparated f := by
  obtain ⟨𝒰, h𝒰⟩ := LocallyQuasiProjective.openCover (f := f) inferInstance
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := @IsSeparated) (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange
  intro i
  letI := h𝒰 i
  exact QuasiProjective.isSeparated

/-- A locally quasi-projective morphism is locally of finite type. -/
theorem LocallyQuasiProjective.locallyOfFiniteType [LocallyQuasiProjective f] :
    LocallyOfFiniteType f := by
  obtain ⟨𝒰, h𝒰⟩ := LocallyQuasiProjective.openCover (f := f) inferInstance
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := @LocallyOfFiniteType) (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange
  intro i
  exact (h𝒰 i).toFiniteType.toLocallyOfFiniteType

/-- A locally quasi-projective morphism is of finite type. -/
theorem LocallyQuasiProjective.finiteType [LocallyQuasiProjective f] :
    Scheme.Hom.FiniteType f := by
  obtain ⟨𝒰, h𝒰⟩ := LocallyQuasiProjective.openCover (f := f) inferInstance
  have hqc : QuasiCompact f := by
    apply IsZariskiLocalAtTarget.of_iSup_eq_top
      (P := @QuasiCompact) (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange
    intro i
    exact (h𝒰 i).toFiniteType.toQuasiCompact
  exact
    { toQuasiCompact := hqc
      toLocallyOfFiniteType := LocallyQuasiProjective.locallyOfFiniteType }

end

end AlgebraicGeometry
