module

public import ReasLib.CategoryTheory.Iso.Explicit
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Total.Basic

/-!
# Componentwise Isomorphisms in the Total Postnikov-System Category

This file constructs explicit inverses and isomorphisms from invertibility of
the finite-row map and every auxiliary-object component.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Total

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {n : ℕ} {P Q : Total D n}

/-- Compatibility of componentwise inverses with the maps from auxiliary objects to row
objects. -/
@[stacks 0D7Z]
theorem inverse_comm_toX (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) (i : Fin (n + 1)) :
    CommSq (Q.system.toX i) (hy i).toIso.inv
      (hbase.toIso.inv.app i) (P.system.toX i) := by
  letI : IsIso f.base := hbase
  letI : IsIso (f.systemMap.yMap i) := hy i
  refine ⟨?_⟩
  apply (cancel_mono (hbase.toIso.hom.app i)).1
  simp only [Category.assoc]
  rw [hbase.toIso.inv_hom_id_app, Category.comp_id]
  have hhom : hbase.toIso.hom = f.base := CategoryTheory.IsIso.toIso_hom hbase
  simp only [hhom]
  rw [f.systemMap.comm_toX_w i]
  have hyid : (hy i).toIso.inv ≫ f.systemMap.yMap i = 𝟙 _ := by
    simpa only [CategoryTheory.IsIso.toIso_hom] using (hy i).toIso.inv_hom_id
  rw [← Category.assoc, hyid, Category.id_comp]

/-- Compatibility of componentwise inverses with the second maps of stage triangles. -/
@[stacks 0D7Z]
theorem inverse_comm_toNext (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) (i : Fin n) :
    CommSq (Q.system.toNext i) (hbase.toIso.inv.app i.castSucc)
      (hy i.succ).toIso.inv
      (P.system.toNext i) := by
  letI : IsIso f.base := hbase
  letI : IsIso (f.systemMap.yMap i.succ) := hy i.succ
  refine ⟨?_⟩
  apply (cancel_mono (f.systemMap.yMap i.succ)).1
  have hbasehom : hbase.toIso.hom = f.base := CategoryTheory.IsIso.toIso_hom hbase
  have hbaseid : hbase.toIso.inv.app i.castSucc ≫ f.base.app i.castSucc = 𝟙 _ := by
    simpa only [hbasehom] using hbase.toIso.inv_hom_id_app i.castSucc
  have hyid : (hy i.succ).toIso.inv ≫ f.systemMap.yMap i.succ = 𝟙 _ := by
    simpa only [CategoryTheory.IsIso.toIso_hom] using (hy i.succ).toIso.inv_hom_id
  have hcomm := f.systemMap.comm_toNext_w i
  calc
    (Q.system.toNext i ≫ (hy i.succ).toIso.inv) ≫ f.systemMap.yMap i.succ =
        Q.system.toNext i := by rw [Category.assoc, hyid, Category.comp_id]
    _ = hbase.toIso.inv.app i.castSucc ≫ f.base.app i.castSucc ≫
        Q.system.toNext i := by rw [← Category.assoc, hbaseid, Category.id_comp]
    _ = (hbase.toIso.inv.app i.castSucc ≫ P.system.toNext i) ≫
        f.systemMap.yMap i.succ := by
      rw [← hcomm]
      simp only [Category.assoc]

/-- Compatibility of componentwise inverses with the connecting maps of stage triangles. -/
@[stacks 0D7Z]
theorem inverse_comm_connecting (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) (i : Fin n) :
    CommSq (Q.system.connecting i)
      (hy i.succ).toIso.inv
      (((hy i.castSucc).toIso.inv)⟦(1 : ℤ)⟧')
      (P.system.connecting i) := by
  letI : IsIso (f.systemMap.yMap i.succ) := hy i.succ
  letI : IsIso (f.systemMap.yMap i.castSucc) := hy i.castSucc
  refine ⟨?_⟩
  apply (cancel_mono (((hy i.castSucc).toIso.hom)⟦(1 : ℤ)⟧')).1
  simp only [Category.assoc]
  have hcast : (hy i.castSucc).toIso.hom = f.systemMap.yMap i.castSucc :=
    CategoryTheory.IsIso.toIso_hom (hy i.castSucc)
  have hsucc : (hy i.succ).toIso.hom = f.systemMap.yMap i.succ :=
    CategoryTheory.IsIso.toIso_hom (hy i.succ)
  simp only [hcast]
  rw [f.systemMap.comm_connecting_w i]
  have hshift :
      ((hy i.castSucc).toIso.inv)⟦(1 : ℤ)⟧' ≫
          (f.systemMap.yMap i.castSucc)⟦(1 : ℤ)⟧' = 𝟙 _ := by
    simpa only [CategoryTheory.IsIso.toIso_hom, ← Functor.map_comp,
      Functor.map_id] using
      congrArg (fun k => (shiftFunctor D (1 : ℤ)).map k)
        ((hy i.castSucc).toIso.inv_hom_id)
  have hsucc' : (hy i.succ).toIso.inv ≫ f.systemMap.yMap i.succ = 𝟙 _ := by
    simpa only [CategoryTheory.IsIso.toIso_hom] using (hy i.succ).toIso.inv_hom_id
  rw [hshift, Category.comp_id, ← Category.assoc, hsucc', Category.id_comp]

/-- The componentwise inverse of a morphism in the total category. Invertibility certificates
are explicit inputs, so this construction does not require downstream `letI` declarations. -/
@[stacks 0D7Z "componentwise inverse of a total Postnikov-system morphism"]
noncomputable def inverse (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) : Q ⟶ P where
  base := hbase.toIso.inv
  displayed :=
    { yMap := fun i ↦ (hy i).toIso.inv
      comm_toX := inverse_comm_toX f hbase hy
      comm_toNext := inverse_comm_toNext f hbase hy
      comm_connecting := inverse_comm_connecting f hbase hy }

/-- The base component of the componentwise inverse is the inverse finite-row map. -/
@[simp, stacks 0D7Z]
theorem inverse_base (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) :
    (inverse f hbase hy).base = hbase.toIso.inv := rfl

/-- Each auxiliary component of the componentwise inverse is the corresponding inverse map. -/
@[simp, stacks 0D7Z]
theorem inverse_yMap (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) (i : Fin (n + 1)) :
    (inverse f hbase hy).systemMap.yMap i =
      (hy i).toIso.inv := rfl

/-- A total morphism followed by its componentwise inverse is the identity. -/
@[simp, stacks 0D7Z]
theorem hom_inverse_id (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) :
    f ≫ inverse f hbase hy = 𝟙 P := by
  apply Hom.ext
  · simp [comp_base, inverse_base, CategoryTheory.IsIso.toIso_hom]
  · intro i
    simp [comp_yMap, inverse_yMap, id_yMap, CategoryTheory.IsIso.toIso_hom]

/-- The componentwise inverse followed by the original total morphism is the identity. -/
@[simp, stacks 0D7Z]
theorem inverse_hom_id (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) :
    inverse f hbase hy ≫ f = 𝟙 Q := by
  apply Hom.ext
  · simp [comp_base, inverse_base, CategoryTheory.IsIso.toIso_hom]
  · intro i
    simp [comp_yMap, inverse_yMap, id_yMap, CategoryTheory.IsIso.toIso_hom]

/-- Assemble an isomorphism in the total category from invertibility of the base and all
auxiliary-object components. -/
@[stacks 0D7Z "componentwise isomorphism in the total Postnikov-system category"]
noncomputable def isoOfComponents (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) : P ≅ Q where
  hom := f
  inv := inverse f hbase hy
  hom_inv_id := hom_inverse_id f hbase hy
  inv_hom_id := inverse_hom_id f hbase hy

/-- The forward map of `isoOfComponents` is the original total morphism. -/
@[simp, stacks 0D7Z]
theorem isoOfComponents_hom (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) :
    (isoOfComponents f hbase hy).hom = f := rfl

/-- The inverse map of `isoOfComponents` is the explicit componentwise inverse. -/
@[simp, stacks 0D7Z]
theorem isoOfComponents_inv (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) :
    (isoOfComponents f hbase hy).inv = inverse f hbase hy := rfl

/-- Componentwise invertibility implies invertibility in the total category. This is a theorem,
not a global instance, to avoid a typeclass loop with functors mapping total isomorphisms to their
components. -/
@[stacks 0D7Z]
theorem isIso_of_components (f : P ⟶ Q) (hbase : IsIso f.base)
    (hy : ∀ i, IsIso (f.systemMap.yMap i)) : IsIso f := by
  exact ⟨⟨inverse f hbase hy, hom_inverse_id f hbase hy, inverse_hom_id f hbase hy⟩⟩

/-- A total morphism is invertible exactly when its base and all auxiliary-object components are
invertible. -/
@[stacks 0D7Z "componentwise criterion for total Postnikov-system isomorphisms"]
theorem isIso_iff (f : P ⟶ Q) :
    IsIso f ↔ IsIso f.base ∧ ∀ i, IsIso (f.systemMap.yMap i) := by
  constructor
  · intro hf
    letI : IsIso f := hf
    constructor
    · refine ⟨⟨(inv f).base, ?_, ?_⟩⟩
      · have h := congrArg (fun k : P ⟶ P => k.base) (IsIso.hom_inv_id f)
        simpa only [comp_base, id_base] using h
      · have h := congrArg (fun k : Q ⟶ Q => k.base) (IsIso.inv_hom_id f)
        simpa only [comp_base, id_base] using h
    · intro i
      refine ⟨⟨(inv f).systemMap.yMap i, ?_, ?_⟩⟩
      · have h := congrArg (fun k : P ⟶ P => k.systemMap.yMap i) (IsIso.hom_inv_id f)
        simpa only [comp_yMap, id_yMap] using h
      · have h := congrArg (fun k : Q ⟶ Q => k.systemMap.yMap i) (IsIso.inv_hom_id f)
        simpa only [comp_yMap, id_yMap] using h
  · rintro ⟨hbase, hy⟩
    exact isIso_of_components f hbase hy

/-- An isomorphism in the total category is invertible on every auxiliary-object component. -/
@[stacks 0D7Z]
instance yMapIsIso (f : P ⟶ Q) [IsIso f] (i : Fin (n + 1)) :
    IsIso (f.systemMap.yMap i) := by
  have h : IsIso f.base ∧ ∀ i, IsIso (f.systemMap.yMap i) :=
    Iff.mp (isIso_iff f) (inferInstance : IsIso f)
  exact h.2 i

/-- The base component of an invertible total morphism is invertible. -/
@[stacks 0D7Z]
instance baseIsIso (f : P ⟶ Q) [IsIso f] : IsIso f.base := by
  have h : IsIso f.base ∧ ∀ i, IsIso (f.systemMap.yMap i) :=
    Iff.mp (isIso_iff f) (inferInstance : IsIso f)
  exact h.1

end CategoryTheory.PostnikovSystem.Total
