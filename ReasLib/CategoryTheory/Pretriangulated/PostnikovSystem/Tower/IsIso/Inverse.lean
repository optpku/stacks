module

public import ReasLib.CategoryTheory.Iso.Explicit
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.IsIso.Basic

/-!
# Explicit Inverses of Sequential Postnikov-Tower Morphisms

This file constructs an inverse and an isomorphism from explicit componentwise
invertibility certificates, without local instance installation.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {T T' : Tower D}

/-- Compatibility of the inverse row-object components with the tower differential. -/
@[stacks 0D8Z]
theorem inverse_comm_d (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n)) (n : ℕ) :
    CommSq (T'.d n) (hx (n + 1)).toIso.inv
      (hx n).toIso.inv (T.d n) := by
  exact (f.comm_d n).vert_inv (g := (hx (n + 1)).toIso) (h := (hx n).toIso)

/-- Compatibility of the inverse components with the comparison to the row object. -/
@[stacks 0D8Z]
theorem inverse_comm_toX (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) (n : ℕ) :
    CommSq (T'.toX n) (hy n).toIso.inv
      (hx n).toIso.inv (T.toX n) := by
  exact (f.comm_toX n).vert_inv (g := (hy n).toIso) (h := (hx n).toIso)

/-- Compatibility of the inverse components with the second map of a stage triangle. -/
@[stacks 0D8Z]
theorem inverse_comm_toNext (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) (n : ℕ) :
    CommSq (T'.toNext n) (hx (n + 1)).toIso.inv
      (hy n).toIso.inv (T.toNext n) := by
  exact (f.comm_toNext n).vert_inv (g := (hx (n + 1)).toIso) (h := (hy n).toIso)

/-- Compatibility of the inverse auxiliary components with the connecting map. -/
@[stacks 0D8Z]
theorem inverse_comm_connecting (f : T ⟶ T') (hy : ∀ n, IsIso (f.yMap n)) (n : ℕ) :
    CommSq (T'.connecting n) (hy n).toIso.inv
      (((hy (n + 1)).toIso.inv)⟦(1 : ℤ)⟧')
      (T.connecting n) := by
  exact (f.comm_connecting n).vert_inv (g := (hy n).toIso)
    (h := (shiftFunctor D (1 : ℤ)).mapIso (hy (n + 1)).toIso)

/-- The componentwise inverse of a sequential Postnikov-tower morphism. Invertibility
certificates are explicit inputs, so callers do not need local instance plumbing. -/
@[stacks 0D8Z "componentwise inverse of a Postnikov-tower morphism"]
noncomputable def inverse (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : T' ⟶ T where
  xMap n := (hx n).toIso.inv
  yMap n := (hy n).toIso.inv
  comm_d := inverse_comm_d f hx
  comm_toX := inverse_comm_toX f hx hy
  comm_toNext := inverse_comm_toNext f hx hy
  comm_connecting := inverse_comm_connecting f hy

/-- A row-object component of the componentwise inverse is the corresponding inverse map. -/
@[simp, stacks 0D8Z]
theorem inverse_xMap (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) (n : ℕ) :
    (inverse f hx hy).xMap n = (hx n).toIso.inv := rfl

/-- An auxiliary-object component of the componentwise inverse is the corresponding inverse map. -/
@[simp, stacks 0D8Z]
theorem inverse_yMap (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) (n : ℕ) :
    (inverse f hx hy).yMap n = (hy n).toIso.inv := rfl

/-- A tower morphism followed by its componentwise inverse is the identity. -/
@[simp, stacks 0D8Z]
theorem hom_inverse_id (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : f ≫ inverse f hx hy = 𝟙 T := by
  apply Hom.ext
  · intro n
    change f.xMap n ≫ (hx n).toIso.inv = 𝟙 _
    exact (hx n).toIso.hom_inv_id
  · intro n
    change f.yMap n ≫ (hy n).toIso.inv = 𝟙 _
    exact (hy n).toIso.hom_inv_id

/-- The componentwise inverse followed by the original tower morphism is the identity. -/
@[simp, stacks 0D8Z]
theorem inverse_hom_id (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : inverse f hx hy ≫ f = 𝟙 T' := by
  apply Hom.ext
  · intro n
    change (hx n).toIso.inv ≫ f.xMap n = 𝟙 _
    exact (hx n).toIso.inv_hom_id
  · intro n
    change (hy n).toIso.inv ≫ f.yMap n = 𝟙 _
    exact (hy n).toIso.inv_hom_id

/-- Assemble an isomorphism of sequential Postnikov towers from componentwise invertibility. -/
@[stacks 0D8Z "componentwise isomorphism of sequential Postnikov towers"]
noncomputable def isoOfComponents (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : T ≅ T' where
  hom := f
  inv := inverse f hx hy
  hom_inv_id := hom_inverse_id f hx hy
  inv_hom_id := inverse_hom_id f hx hy

/-- The forward map of `isoOfComponents` is the supplied tower morphism. -/
@[simp, stacks 0D8Z]
theorem isoOfComponents_hom (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : (isoOfComponents f hx hy).hom = f := rfl

/-- The inverse map of `isoOfComponents` is the explicit componentwise inverse. -/
@[simp, stacks 0D8Z]
theorem isoOfComponents_inv (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) :
    (isoOfComponents f hx hy).inv = inverse f hx hy := rfl

/-- Componentwise invertibility implies invertibility in the category of sequential Postnikov
towers. This is a theorem rather than a global instance, avoiding a typeclass loop. -/
@[stacks 0D8Z]
theorem isIso_of_components (f : T ⟶ T') (hx : ∀ n, IsIso (f.xMap n))
    (hy : ∀ n, IsIso (f.yMap n)) : IsIso f := by
  exact (isoOfComponents f hx hy).isIso_hom

/-- Levelwise invertibility implies invertibility in the category of sequential Postnikov
towers. -/
@[stacks 0D8Z]
theorem isIso_of_levelwise (f : T ⟶ T') (hf : f.IsLevelwiseIso) : IsIso f := by
  apply isIso_of_components f _ hf
  intro n
  cases n with
  | zero =>
    letI : IsIso (T.toX 0) := T.base
    letI : IsIso (T'.toX 0) := T'.base
    letI : IsIso (f.yMap 0) := hf 0
    have h : f.xMap 0 = inv (T.toX 0) ≫ f.yMap 0 ≫ T'.toX 0 := by
      apply (cancel_epi (T.toX 0)).1
      simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using (f.comm_toX 0).w
    rw [h]
    infer_instance
  | succ n =>
    exact isIso₂_of_isIso₁₃
      (Triangle.homMk
        (Triangle.mk (T.toX (n + 1)) (T.toNext n) (T.connecting n))
        (Triangle.mk (T'.toX (n + 1)) (T'.toNext n) (T'.connecting n))
        (f.yMap (n + 1)) (f.xMap (n + 1)) (f.yMap n)
        (f.comm_toX (n + 1)).w (f.comm_toNext n).w (f.comm_connecting n).w)
      (T.distinguished n) (T'.distinguished n) (hf (n + 1)) (hf n)

end CategoryTheory.PostnikovSystem.Tower
