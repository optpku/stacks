module

public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Krull Dimension under Maps

Dimension comparison along surjective maps that lift either direction of the
specialization relation.
-/

@[expose] public section

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [QuasiSober Y] [T0Space Y] {f : X → Y}

/-- Lift a finite sequence from its last point backwards. All choices are made inside
this existence proof, from the supplied, proved lifting property. -/
private theorem exists_lift_sequence {A : Type*} {B : Type*}
    {r : A → A → Prop} {s : B → B → Prop} {f : A → B}
    (hsurj : Function.Surjective f) (hlift : Relation.Fibration r s f)
    {n : ℕ} (y : Fin (n + 1) → B)
    (hy : ∀ i : Fin n, s (y i.castSucc) (y i.succ)) :
    ∃ x : Fin (n + 1) → A,
      (∀ i, f (x i) = y i) ∧ ∀ i : Fin n, r (x i.castSucc) (x i.succ) := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hsurj (y 0)
    exact ⟨fun _ ↦ a, fun i ↦ by rw [show i = 0 from Fin.ext (by omega)]; exact ha, Fin.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, hstep⟩ := ih (fun i ↦ y i.succ) (fun i ↦ hy i.succ)
    obtain ⟨a, ha, hfa⟩ := hlift (a := x 0) (b := y 0) (by rw [hx]; exact hy 0)
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hfa
      · exact hx j
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ha
      · exact hstep j

/-- Closure of a point, as a closed irreducible subset. -/
private def pointClosure (x : X) : TopologicalSpace.IrreducibleCloseds X :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

omit [QuasiSober Y] [T0Space Y] in
private theorem pointClosure_map (hf : Continuous f) (x : X) :
    TopologicalSpace.IrreducibleCloseds.map f hf (pointClosure x) = pointClosure (f x) := by
  apply TopologicalSpace.IrreducibleCloseds.ext
  exact by
    change closure (f '' closure {x}) = closure {f x}
    rw [closure_image_closure hf, Set.image_singleton]

namespace Continuous

/-- A continuous surjective map lifting specializations does not increase topological Krull
dimension of a quasi-sober `T₀` target. -/
@[stacks 02JF]
theorem topologicalKrullDim_le_of_surjective_of_specializingMap
    (hf : Continuous f) (hsurj : Function.Surjective f) (hlift : SpecializingMap f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  classical
  letI := specializationOrder Y
  let e := irreducibleSetEquivPoints (α := Y)
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds Y) ≤ _
  refine iSup_le fun p ↦ ?_
  obtain ⟨x, hx, hstep⟩ := exists_lift_sequence hsurj hlift
    (fun i ↦ e (p i)) (fun i ↦ (e.monotone (p.step i).le))
  let q : LTSeries (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨p.length, fun i ↦ pointClosure (x i), fun i ↦ ?_⟩
  · exact Order.LTSeries.length_le_krullDim q
  · apply lt_of_le_of_ne (show pointClosure (x i.castSucc) ≤ pointClosure (x i.succ) from
      (hstep i).closure_subset)
    intro heq
    have hm := congrArg (TopologicalSpace.IrreducibleCloseds.map f hf) heq
    simp only [pointClosure_map hf, hx] at hm
    have hc (Z : TopologicalSpace.IrreducibleCloseds Y) : pointClosure (e Z) = Z :=
      e.symm_apply_apply Z
    rw [hc, hc] at hm
    exact (p.step i).ne hm

/-- A continuous surjective map lifting generalizations does not increase topological Krull
dimension of a quasi-sober `T₀` target. -/
@[stacks 02JF]
theorem topologicalKrullDim_le_of_surjective_of_generalizingMap
    (hf : Continuous f) (hsurj : Function.Surjective f) (hlift : GeneralizingMap f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  classical
  letI := specializationOrder Y
  let e := irreducibleSetEquivPoints (α := Y)
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds Y) ≤ _
  refine iSup_le fun p ↦ ?_
  let t := (p.map e e.strictMono).reverse
  obtain ⟨x, hx, hstep⟩ := exists_lift_sequence hsurj hlift
    t (fun i ↦ (t.step i).le)
  let q : LTSeries (TopologicalSpace.IrreducibleCloseds X)ᵒᵈ :=
    ⟨t.length, fun i ↦ pointClosure (x i), fun i ↦ ?_⟩
  · have h := Order.LTSeries.length_le_krullDim q
    change (p.length : WithBot ℕ∞) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds X)ᵒᵈ at h
    rw [Order.krullDim_orderDual] at h
    exact h
  · apply lt_of_le_of_ne (show pointClosure (x i.succ) ≤ pointClosure (x i.castSucc) from
      (hstep i).closure_subset)
    intro heq
    have hm := congrArg (TopologicalSpace.IrreducibleCloseds.map f hf) heq
    simp only [pointClosure_map hf, hx] at hm
    have hc (Z : TopologicalSpace.IrreducibleCloseds Y) : pointClosure (e Z) = Z :=
      e.symm_apply_apply Z
    change pointClosure (e (p i.succ.rev)) = pointClosure (e (p i.castSucc.rev)) at hm
    rw [hc, hc] at hm
    have ht : e (p i.succ.rev) < e (p i.castSucc.rev) := t.step i
    exact ht.ne (congrArg e hm)

/-- A continuous surjective map lifting either specializations or generalizations does not
increase topological Krull dimension. -/
@[stacks 02JF]
theorem topologicalKrullDim_le_of_surjective_of_specializing_or_generalizingMap
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hlift : SpecializingMap f ∨ GeneralizingMap f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rcases hlift with h | h
  · exact hf.topologicalKrullDim_le_of_surjective_of_specializingMap hsurj h
  · exact hf.topologicalKrullDim_le_of_surjective_of_generalizingMap hsurj h

end Continuous
