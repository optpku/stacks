module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Evaluation
public import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Extra codegeneracies on evaluated monad resolutions

A chosen retraction of the monad unit supplies the zeroth-coface extra codegeneracy on the
evaluated canonical resolution. The core API therefore takes a `SplitMono` for the unit; a monad
algebra is exposed only as a canonical source of that minimal datum.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe u v u' v'

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] {T : Monad C}

namespace Realizes

/-- Transport an extra codegeneracy from any functorial image of the canonical augmented monad
resolution to the same image of an arbitrary realization. -/
@[stacks 0FKS "extra codegeneracy transported to a monad realization"]
noncomputable def extraCodegeneracy
    {D : Type u'} [Category.{v'} D] {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U)
    (F : CosimplicialObject.Augmented (C ⥤ C) ⥤
      CosimplicialObject.Augmented D)
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy
      (F.obj (cosimplicialResolution.augmented T))) :
    CosimplicialObject.Augmented.ExtraCodegeneracy (F.obj hU.augmented) :=
  CosimplicialObject.Augmented.ExtraCodegeneracy.ofIso
    (Realizes.augmentedIso.map hU F).symm ed

/-- The degree-zero retraction of a transported extra codegeneracy is conjugated by the point
and cosimplicial components of the mapped realization isomorphism. -/
@[simp, stacks 0FKS "zero-retraction transported to a monad realization"]
theorem extraCodegeneracy.s'
    {D : Type u'} [Category.{v'} D] {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U)
    (F : CosimplicialObject.Augmented (C ⥤ C) ⥤
      CosimplicialObject.Augmented D)
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy
      (F.obj (cosimplicialResolution.augmented T))) :
    (Realizes.extraCodegeneracy hU F ed).s' =
      (CosimplicialObject.Augmented.drop.mapIso
        (Realizes.augmentedIso.map hU F).symm).inv.app ⦋0⦌ ≫ ed.s' ≫
      (CosimplicialObject.Augmented.point.mapIso
        (Realizes.augmentedIso.map hU F).symm).hom := by
  rfl

/-- Each map of a transported extra codegeneracy is conjugated by the corresponding degree
components of the mapped realization isomorphism. -/
@[simp, stacks 0FKS "extra-codegeneracy maps transported to a monad realization"]
theorem extraCodegeneracy.s
    {D : Type u'} [Category.{v'} D] {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U)
    (F : CosimplicialObject.Augmented (C ⥤ C) ⥤
      CosimplicialObject.Augmented D)
    (ed : CosimplicialObject.Augmented.ExtraCodegeneracy
      (F.obj (cosimplicialResolution.augmented T))) (n : ℕ) :
    (Realizes.extraCodegeneracy hU F ed).s n =
      (CosimplicialObject.Augmented.drop.mapIso
        (Realizes.augmentedIso.map hU F).symm).inv.app ⦋n + 1⦌ ≫ ed.s n ≫
      (CosimplicialObject.Augmented.drop.mapIso
        (Realizes.augmentedIso.map hU F).symm).hom.app ⦋n⦌ := by
  rfl

end Realizes

namespace Algebra

/-- The structure map of a monad algebra exhibits the monad unit at its underlying object as a
split monomorphism. -/
@[stacks 0FKS "algebra splitting of a monad unit"]
def unitSplitMono (A : Algebra T) : SplitMono (T.η.app A.A) where
  retraction := A.a
  id := A.unit

/-- The chosen retraction in the unit splitting of a monad algebra is its structure map. -/
@[simp, stacks 0FKS "retraction of the algebra unit splitting"]
theorem unitSplitMono.retraction (A : Algebra T) : A.unitSplitMono.retraction = A.a := by
  rfl

end Algebra

namespace cosimplicialResolution.eval

namespace splitUnit

variable {X : C} (h : SplitMono (T.η.app X))

/-- The clean degreewise map underlying the extra codegeneracy from a split unit. It first
separates the leading monad factor and then applies the positive iterate to the chosen
retraction. -/
@[stacks 0FKS "iterated retraction from a split monad unit"]
def iteratedRetraction (n : ℕ) :
    (T.toFunctor ⁺⦋n + 1⦌).obj X ⟶ (T.toFunctor ⁺⦋n⦌).obj X :=
  (IteratedEndofunctor.prependIso T.toFunctor n).inv.app X ≫
    (T.toFunctor ⁺⦋n⦌).map h.retraction

/-- The degree-zero retraction of the evaluated monad resolution supplied by a split unit. -/
@[stacks 0FKS "split-unit retraction of a monad resolution"]
noncomputable def zeroRetraction :
    ((cosimplicialResolution.eval T).obj X).right ^⦋0⦌ ⟶
      ((cosimplicialResolution.eval T).obj X).left :=
  h.retraction

/-- In degree `n`, a split unit supplies the extra codegeneracy obtained by separating the
leading monad factor and applying the positive iterate to its chosen retraction. -/
@[stacks 0FKS "split-unit extra codegeneracy of a monad resolution"]
noncomputable def codegeneracy (n : ℕ) :
    ((cosimplicialResolution.eval T).obj X).right ^⦋n + 1⦌ ⟶
      ((cosimplicialResolution.eval T).obj X).right ^⦋n⦌ :=
  iteratedRetraction h n

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The initial iterated retraction applies the monad to the chosen retraction. -/
private theorem iteratedRetraction_zero :
    iteratedRetraction h 0 = T.map h.retraction := by
  simp [iteratedRetraction, IteratedEndofunctor.prependIso,
    Endofunctor.iterate.oneIso, Endofunctor.iterate.addIso,
    Endofunctor.iterate.indexIso, Endofunctor.iterate, IteratedEndofunctor.obj,
    Functor.map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Appending a monad factor applies the monad to the preceding retraction. -/
private theorem iteratedRetraction_succ (n : ℕ) :
    iteratedRetraction h (n + 1) = T.map (iteratedRetraction h n) := by
  simp [iteratedRetraction, IteratedEndofunctor.prependIso,
    Endofunctor.iterate.oneIso, Endofunctor.iterate.addIso,
    Endofunctor.iterate.indexIso, Endofunctor.iterate, IteratedEndofunctor.obj,
    eqToHom_map, Category.assoc, Functor.map_id, Category.id_comp, Category.comp_id]

/-- The evaluated extra-codegeneracy map is the clean iterated-retraction map on the underlying
positive iterates. -/
@[simp, stacks 0FKS "evaluated split-unit codegeneracy formula"]
theorem codegeneracy_eq_iteratedRetraction (n : ℕ) :
    codegeneracy h n = iteratedRetraction h n := by
  rfl

/-- The split-unit retraction splits the resolution coaugmentation in degree zero. -/
@[stacks 0FKS "split-unit retraction and resolution coaugmentation"]
theorem η_comp_s' :
    ((cosimplicialResolution.eval T).obj X).hom.app ⦋0⦌ ≫ zeroRetraction h =
      𝟙 _ := by
  change ((cosimplicialResolution.coaugmentation T).app ⦋0⦌).app X ≫
    h.retraction = 𝟙 X
  rw [cosimplicialResolution.coaugmentation.app_zero]
  exact h.id

set_option backward.isDefEq.respectTransparency false in
/-- The first coface followed by the first split-unit extra codegeneracy factors through the
coaugmentation and its retraction. -/
@[stacks 0FKS "initial split-unit extra-codegeneracy relation"]
theorem δ₁_comp_s₀ :
    ((cosimplicialResolution.eval T).obj X).right.δ 1 ≫ codegeneracy h 0 =
      zeroRetraction h ≫
        ((cosimplicialResolution.eval T).obj X).hom.app ⦋0⦌ := by
  change (T.cosimplicialResolution.δ 1).app X ≫ iteratedRetraction h 0 =
    h.retraction ≫ ((cosimplicialResolution.coaugmentation T).app ⦋0⦌).app X
  rw [cosimplicialResolution.δ, IteratedEndofunctor.coface.zero_one,
    cosimplicialResolution.coaugmentation.app_zero, iteratedRetraction_zero]
  change (𝟙 _ ≫ T.η.app (T.obj X)) ≫ T.map h.retraction = _
  simpa only [Category.id_comp, Functor.id_map, Functor.id_obj, Functor.comp_map,
    IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp_obj] using
    (T.η.naturality h.retraction).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every split-unit extra codegeneracy retracts the zeroth coface. -/
@[stacks 0FKS "split-unit extra codegeneracy and zeroth coface"]
theorem δ₀_comp_s (n : ℕ) :
    ((cosimplicialResolution.eval T).obj X).right.δ 0 ≫ codegeneracy h n =
      𝟙 _ := by
  change (T.cosimplicialResolution.δ (0 : Fin (n + 2))).app X ≫
    iteratedRetraction h n = 𝟙 _
  rw [cosimplicialResolution.δ]
  change (IteratedEndofunctor.coface T.η n 0).app X ≫ iteratedRetraction h n =
    𝟙 ((T.toFunctor ⁺⦋n⦌).obj X)
  induction n with
  | zero =>
      rw [IteratedEndofunctor.coface.zero_zero, iteratedRetraction_zero]
      change (𝟙 _ ≫ T.map (T.η.app X)) ≫ T.map h.retraction = 𝟙 _
      rw [Category.id_comp, ← T.map_comp, h.id, T.map_id]
  | succ n ih =>
      rw [show (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc from rfl,
        IteratedEndofunctor.coface.succ_castSucc, iteratedRetraction_succ]
      change T.map ((IteratedEndofunctor.coface T.η n 0).app X) ≫
        T.map (iteratedRetraction h n) = 𝟙 _
      rw [← T.map_comp, ih, T.map_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Split-unit extra codegeneracies commute with all positive cofaces. -/
@[stacks 0FKS "split-unit extra codegeneracy and cofaces"]
theorem δ_comp_s (n : ℕ) (i : Fin (n + 2)) :
    ((cosimplicialResolution.eval T).obj X).right.δ i.succ ≫
        codegeneracy h (n + 1) =
      codegeneracy h n ≫
        ((cosimplicialResolution.eval T).obj X).right.δ i := by
  change (T.cosimplicialResolution.δ i.succ).app X ≫ iteratedRetraction h (n + 1) =
    iteratedRetraction h n ≫ (T.cosimplicialResolution.δ i).app X
  rw [cosimplicialResolution.δ, cosimplicialResolution.δ]
  change (IteratedEndofunctor.coface T.η (n + 1) i.succ).app X ≫
    iteratedRetraction h (n + 1) =
      iteratedRetraction h n ≫ (IteratedEndofunctor.coface T.η n i).app X
  induction n with
  | zero =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, IteratedEndofunctor.coface.succ_last,
          iteratedRetraction_succ]
        change (𝟙 _ ≫ T.η.app _) ≫ T.map (iteratedRetraction h 0) =
          iteratedRetraction h 0 ≫ (𝟙 _ ≫ T.η.app _)
        simp only [Category.id_comp]
        convert (T.η.naturality (iteratedRetraction h 0)).symm using 1
        rfl
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rw [Fin.succ_castSucc, IteratedEndofunctor.coface.succ_castSucc,
          iteratedRetraction_succ, iteratedRetraction_zero]
        change T.map (𝟙 _ ≫ T.η.app (T.obj X)) ≫ T.map (T.map h.retraction) =
          T.map h.retraction ≫ (𝟙 _ ≫ T.map (T.η.app X))
        simpa only [Category.id_comp, Functor.id_map, Functor.id_obj, ← T.map_comp] using
          congrArg (fun f => T.map f) (T.η.naturality h.retraction).symm
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, IteratedEndofunctor.coface.succ_last,
          IteratedEndofunctor.coface.succ_last, iteratedRetraction_succ h (n + 1)]
        change (𝟙 _ ≫ T.η.app _) ≫ T.map (iteratedRetraction h (n + 1)) =
          iteratedRetraction h (n + 1) ≫ (𝟙 _ ≫ T.η.app _)
        simp only [Category.id_comp]
        convert (T.η.naturality (iteratedRetraction h (n + 1))).symm using 1
        rfl
      · rw [Fin.succ_castSucc, IteratedEndofunctor.coface.succ_castSucc,
          IteratedEndofunctor.coface.succ_castSucc, iteratedRetraction_succ h (n + 1)]
        conv_rhs => rw [iteratedRetraction_succ h n]
        change T.map ((IteratedEndofunctor.coface T.η (n + 1) j.succ).app X) ≫
          T.map (iteratedRetraction h (n + 1)) =
          T.map (iteratedRetraction h n) ≫ T.map ((IteratedEndofunctor.coface T.η n j).app X)
        simpa only [← T.map_comp] using congrArg (fun f => T.map f) (ih j)

set_option backward.isDefEq.respectTransparency false in
/-- Split-unit extra codegeneracies commute with all positive codegeneracies. -/
@[stacks 0FKS "split-unit extra codegeneracy and codegeneracies"]
theorem σ_comp_s (n : ℕ) (i : Fin (n + 1)) :
    ((cosimplicialResolution.eval T).obj X).right.σ i.succ ≫ codegeneracy h n =
      codegeneracy h (n + 1) ≫
        ((cosimplicialResolution.eval T).obj X).right.σ i := by
  change (T.cosimplicialResolution.σ i.succ).app X ≫ iteratedRetraction h n =
    iteratedRetraction h (n + 1) ≫ (T.cosimplicialResolution.σ i).app X
  rw [cosimplicialResolution.σ, cosimplicialResolution.σ]
  change (IteratedEndofunctor.codegeneracy T.μ (n + 1) i.succ).app X ≫
    iteratedRetraction h n =
      iteratedRetraction h (n + 1) ≫ (IteratedEndofunctor.codegeneracy T.μ n i).app X
  induction n with
  | zero =>
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl,
        IteratedEndofunctor.codegeneracy.succ_last,
        IteratedEndofunctor.codegeneracy.zero, iteratedRetraction_succ, iteratedRetraction_zero]
      change (𝟙 _ ≫ T.μ.app (T.obj X)) ≫ T.map h.retraction =
        T.map (T.map h.retraction) ≫ T.μ.app X
      simpa only [Category.id_comp, Functor.id_map, Functor.id_obj, Functor.comp_map,
        IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp_obj] using
        (T.μ.naturality h.retraction).symm
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, IteratedEndofunctor.codegeneracy.succ_last,
          IteratedEndofunctor.codegeneracy.succ_last,
          iteratedRetraction_succ h (n + 1), iteratedRetraction_succ h n]
        change (𝟙 _ ≫ T.μ.app _) ≫ T.map (iteratedRetraction h n) =
          T.map (T.map (iteratedRetraction h n)) ≫ (𝟙 _ ≫ T.μ.app _)
        simpa only [Category.id_comp, Functor.id_map, Functor.id_obj, Functor.comp_map,
          IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp_obj] using
          (T.μ.naturality (iteratedRetraction h n)).symm
      · rw [Fin.succ_castSucc, IteratedEndofunctor.codegeneracy.succ_castSucc,
          IteratedEndofunctor.codegeneracy.succ_castSucc,
          iteratedRetraction_succ h (n + 1)]
        conv_lhs => rw [iteratedRetraction_succ h n]
        change T.map ((IteratedEndofunctor.codegeneracy T.μ (n + 1) j.succ).app X) ≫
          T.map (iteratedRetraction h n) = T.map (iteratedRetraction h (n + 1)) ≫
            T.map ((IteratedEndofunctor.codegeneracy T.μ n j).app X)
        simpa only [← T.map_comp] using congrArg (fun f => T.map f) (ih j)

/-- A split monad unit equips the evaluated canonical resolution with an extra
codegeneracy. -/
@[stacks 0FKS "extra codegeneracy from a split monad unit"]
noncomputable def extraCodegeneracy :
    CosimplicialObject.Augmented.ExtraCodegeneracy
      ((cosimplicialResolution.eval T).obj X) where
  s' := zeroRetraction h
  s := codegeneracy h
  η_comp_s' := η_comp_s' h
  δ₁_comp_s₀ := δ₁_comp_s₀ h
  δ₀_comp_s := δ₀_comp_s h
  δ_comp_s := δ_comp_s h
  σ_comp_s := σ_comp_s h

/-- The retraction stored by the split-unit extra codegeneracy is the chosen unit
retraction. -/
@[simp, stacks 0FKS "retraction of the split-unit extra codegeneracy"]
theorem extraCodegeneracy.s' : (extraCodegeneracy h).s' = h.retraction := by
  rfl

/-- The degreewise maps stored by the split-unit extra codegeneracy are the iterated chosen
retractions. -/
@[simp, stacks 0FKS "maps of the split-unit extra codegeneracy"]
theorem extraCodegeneracy.s (n : ℕ) :
    (extraCodegeneracy h).s n = codegeneracy h n := by
  rfl

end splitUnit

/-- A monad algebra supplies the canonical extra codegeneracy on the resolution of its
underlying object. -/
@[stacks 0FKS "extra codegeneracy on a monad algebra resolution"]
noncomputable def extraCodegeneracy (A : Algebra T) :
    CosimplicialObject.Augmented.ExtraCodegeneracy
      ((cosimplicialResolution.eval T).obj A.A) :=
  splitUnit.extraCodegeneracy A.unitSplitMono

/-- The algebra extra codegeneracy is obtained solely from the algebra's split unit. -/
@[stacks 0FKS "algebra extra codegeneracy as a split-unit construction"]
theorem extraCodegeneracy.eq_splitUnit (A : Algebra T) :
    extraCodegeneracy A = splitUnit.extraCodegeneracy A.unitSplitMono := by
  rfl

/-- The retraction stored by the algebra extra codegeneracy is the algebra structure map. -/
@[simp, stacks 0FKS "retraction of the algebra extra codegeneracy"]
theorem extraCodegeneracy.s' (A : Algebra T) : (extraCodegeneracy A).s' = A.a := by
  rfl

/-- The degreewise maps stored by the algebra extra codegeneracy separate the leading monad
factor and apply the remaining iterate to the algebra structure map. -/
@[simp, stacks 0FKS "maps of the algebra extra codegeneracy"]
theorem extraCodegeneracy.s (A : Algebra T) (n : ℕ) :
    (extraCodegeneracy A).s n =
      (IteratedEndofunctor.prependIso T.toFunctor n).inv.app A.A ≫
        (T.toFunctor ⁺⦋n⦌).map A.a := by
  rfl

end cosimplicialResolution.eval

end CategoryTheory.Monad
