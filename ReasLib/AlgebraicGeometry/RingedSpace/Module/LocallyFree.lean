module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.Neighborhood
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site

/-!
# Finite Locally Free Module Sheaves on Ringed Spaces

The canonical properties are `SheafOfModules.IsFiniteLocallyFree` and
`SheafOfModules.IsFiniteLocallyFreeOfRank`.  This file supplies their point-neighborhood and
module-stalk views on a ringed space; it does not introduce competing property owners.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : RingedSpace.{u}}

/-- Local freeness is equivalent to admitting a free
trivialization on a neighborhood of every point. -/
@[stacks 01C6 "(1), point-neighborhood characterization"]
theorem IsLocallyFree.iff_exists_neighborhood (ℱ : RingedSpace.Modules X) :
    ℱ.IsLocallyFree ↔
      ∀ x : X,
        ∃ (U : Opens X) (_ : x ∈ U) (I : Type u),
          Nonempty
            (ℱ.over U ≅
              (.free.{u} I :
              SheafOfModules ((RingedSpace.ringCatSheaf X).over U))) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_isLocallyFreeData
    letI := hq
    have hcov := (Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop
    intro x
    obtain ⟨i, hi⟩ := hcov.exists_mem x
    exact ⟨q.X i, hi, (q.generators i).I,
      ⟨(asIso (q.generators i).π).symm⟩⟩
  · rintro h
    choose U hU I hI using h
    let e (x : X) := (hI x).some
    let q : ℱ.LocalGeneratorsData.{u} := {
      I := X
      X := U
      coversTop := (Opens.coversTop_iff (X : Type u) U).mpr <|
        TopologicalSpace.IsOpenCover.of_sets (fun i ↦ (U i).2) <| by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨x, hU x⟩
      generators x :=
        { I := I x
          s := (ℱ.over (U x)).freeHomEquiv (e x).inv
          epi := by simpa using (inferInstance : Epi (e x).inv) }
    }
    refine ⟨q, ?_⟩
    refine ⟨fun x ↦ ?_⟩
    dsimp [q]
    change IsIso ((ℱ.over (U x)).freeHomEquiv.symm
      ((ℱ.over (U x)).freeHomEquiv (e x).inv))
    simpa only [Equiv.symm_apply_apply] using (e x).isIso_inv

/-- A locally free module sheaf admits a point-neighborhood trivialization by a free module
sheaf. -/
theorem IsLocallyFree.exists_neighborhood
    (ℱ : RingedSpace.Modules X)
    [ℱ.IsLocallyFree] (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (I : Type u),
      Nonempty
        (ℱ.over U ≅
          (.free.{u} I :
      SheafOfModules ((RingedSpace.ringCatSheaf X).over U))) :=
  (IsLocallyFree.iff_exists_neighborhood ℱ).mp inferInstance x

namespace IsLocallyFree

/-- Every stalk of a locally free module sheaf is projective over the corresponding stalk
ring. -/
@[stacks 01C6 "locally free stalks are projective", instance]
theorem moduleStalkProjective
    (ℱ : RingedSpace.Modules X) [ℱ.IsLocallyFree] (x : X) :
    Module.Projective (X.presheaf.stalk x) (RingedSpace.stalkModuleCat ℱ x) := sorry

end IsLocallyFree

/-- Finite local freeness is equivalent to
admitting a finite-free trivialization on a neighborhood of every point. -/
@[stacks 01C6 "(2), point-neighborhood characterization"]
theorem IsFiniteLocallyFree.iff_exists_neighborhood (ℱ : RingedSpace.Modules X) :
    IsFiniteLocallyFree ℱ ↔
      ∀ x : X,
        ∃ (U : Opens X) (_ : x ∈ U) (I : Type u), Finite I ∧
          Nonempty
            (ℱ.over U ≅
              (.free.{u} I :
                SheafOfModules ((RingedSpace.ringCatSheaf X).over U))) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq, hfin⟩ := h.exists_data
    letI := hq
    have hcov := (Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop
    intro x
    obtain ⟨i, hi⟩ := hcov.exists_mem x
    letI := hfin.isFiniteType i
    exact ⟨q.X i, hi, (q.generators i).I, inferInstance,
      ⟨(asIso (q.generators i).π).symm⟩⟩
  · rintro h
    choose U hU I hIF using h
    choose hfin hI using hIF
    let e (x : X) := (hI x).some
    let q : ℱ.LocalGeneratorsData.{u} := {
      I := X
      X := U
      coversTop := (Opens.coversTop_iff (X : Type u) U).mpr <|
        TopologicalSpace.IsOpenCover.of_sets (fun i ↦ (U i).2) <| by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨x, hU x⟩
      generators x :=
        { I := I x
          s := (ℱ.over (U x)).freeHomEquiv (e x).inv
          epi := by simpa using (inferInstance : Epi (e x).inv) }
    }
    refine ⟨q, ?_, ?_⟩
    · refine ⟨fun x ↦ ?_⟩
      dsimp [q]
      change IsIso ((ℱ.over (U x)).freeHomEquiv.symm
        ((ℱ.over (U x)).freeHomEquiv (e x).inv))
      simpa only [Equiv.symm_apply_apply] using (e x).isIso_inv
    · exact ⟨fun x ↦ ⟨hfin x⟩⟩

/-- A finite locally free module sheaf admits a finite-free trivialization on a neighborhood of
every point. -/
theorem IsFiniteLocallyFree.exists_neighborhood
    (ℱ : RingedSpace.Modules X) [IsFiniteLocallyFree ℱ] (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (I : Type u), Finite I ∧
      Nonempty
        (ℱ.over U ≅
          (.free.{u} I :
        SheafOfModules ((RingedSpace.ringCatSheaf X).over U))) :=
  (IsFiniteLocallyFree.iff_exists_neighborhood ℱ).mp inferInstance x

/-- Finite local freeness of rank `r` is equivalent to a rank-`r` free
trivialization on a neighborhood of every point. -/
@[stacks 01C6 "(3), point-neighborhood characterization"]
theorem IsFiniteLocallyFreeOfRank.iff_exists_neighborhood
    (r : ℕ) (ℱ : RingedSpace.Modules X) :
    IsFiniteLocallyFreeOfRank r ℱ ↔
      ∀ x : X,
        ∃ (U : Opens X) (_ : x ∈ U),
          Nonempty (ℱ.over U ≅ SheafOfModules.freeFin r) := by
  classical
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_rank_data
    letI := hq
    have hcov := (Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop
    intro x
    obtain ⟨i, hi⟩ := hcov.exists_mem x
    let e := (LocalGeneratorsData.IsFreeOfRank.equivFin (q := q) (r := r) i).some
    exact ⟨q.X i, hi, ⟨(asIso (q.generators i).π).symm ≪≫
      freeFunctor.mapIso (e.trans Equiv.ulift.symm).toIso⟩⟩
  · intro h
    choose U hU hI using h
    let e (x : X) := (hI x).some
    let q : ℱ.LocalGeneratorsData.{u} := {
      I := X
      X := U
      coversTop := (Opens.coversTop_iff (X : Type u) U).mpr <|
        TopologicalSpace.IsOpenCover.of_sets (fun i ↦ (U i).2) <| by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨x, hU x⟩
      generators x :=
        { I := ULift.{u} (Fin r)
          s := (ℱ.over (U x)).freeHomEquiv (e x).inv
          epi := by simpa using (inferInstance : Epi (e x).inv) }
    }
    have hfree : q.IsLocallyFreeData := by
      refine ⟨fun x ↦ ?_⟩
      dsimp [q]
      change IsIso ((ℱ.over (U x)).freeHomEquiv.symm
        ((ℱ.over (U x)).freeHomEquiv (e x).inv))
      simpa only [Equiv.symm_apply_apply] using (e x).isIso_inv
    exact {
      toIsFiniteLocallyFree := ⟨q, hfree, ⟨fun _ ↦ ⟨inferInstance⟩⟩⟩
      exists_rank_data := ⟨q, {
        toIsLocallyFreeData := hfree
        equivFin := fun _ ↦ ⟨Equiv.ulift⟩ }⟩
    }

/-- A finite locally free module sheaf of rank `r` admits a rank-`r` free trivialization on a
neighborhood of every point. -/
theorem IsFiniteLocallyFreeOfRank.exists_neighborhood
    (r : ℕ) (ℱ : RingedSpace.Modules X) [IsFiniteLocallyFreeOfRank r ℱ] (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U),
      Nonempty
        (ℱ.over U ≅ SheafOfModules.freeFin r) :=
  (IsFiniteLocallyFreeOfRank.iff_exists_neighborhood r ℱ).mp inferInstance x

/-- A globally finite free module sheaf is finite locally free. -/
@[stacks 01C6 "finite free implies finite locally free", instance]
theorem isFiniteLocallyFree_of_isFiniteFree
    (ℱ : RingedSpace.Modules X) [ℱ.IsFiniteFree] :
    IsFiniteLocallyFree ℱ := by
  obtain ⟨I, hI, ⟨e⟩⟩ := (inferInstance : ℱ.IsFiniteFree).exists_iso_free
  letI : IsFiniteLocallyFree
      (SheafOfModules.free (R := RingedSpace.ringCatSheaf X) I) :=
    inferInstance
  exact SheafOfModules.IsFiniteLocallyFree.of_iso e.symm

namespace IsFiniteLocallyFree

/-- Every stalk of a finite locally free module sheaf is a finite module over the stalk ring. -/
instance moduleStalkFinite
    (ℱ : RingedSpace.Modules X) [IsFiniteLocallyFree ℱ] (x : X) :
    Module.Finite (X.presheaf.stalk x) (RingedSpace.stalkModuleCat ℱ x) := sorry

/-- Every stalk of a finite locally free module sheaf is projective over the stalk ring. -/
instance moduleStalkProjective
    (ℱ : RingedSpace.Modules X) [IsFiniteLocallyFree ℱ] (x : X) :
    Module.Projective (X.presheaf.stalk x) (RingedSpace.stalkModuleCat ℱ x) := by
  obtain ⟨q, hq, _⟩ := (inferInstance : IsFiniteLocallyFree ℱ).exists_data
  letI : ℱ.IsLocallyFree := ⟨q, hq⟩
  exact IsLocallyFree.moduleStalkProjective ℱ x

end IsFiniteLocallyFree

namespace IsFiniteLocallyFreeOfRank

/-- The stalk of a finite locally free module sheaf of rank `r` is a standard free module of
rank `r`.  The isomorphism is noncanonical, so the public statement records its existence. -/
theorem moduleStalkIsoFree
    (r : ℕ) (ℱ : RingedSpace.Modules X) [IsFiniteLocallyFreeOfRank r ℱ] (x : X) :
    Nonempty
      (RingedSpace.stalkModuleCat ℱ x ≅ ModuleCat.freeFin (X.presheaf.stalk x) r) := sorry

end IsFiniteLocallyFreeOfRank

end SheafOfModules
