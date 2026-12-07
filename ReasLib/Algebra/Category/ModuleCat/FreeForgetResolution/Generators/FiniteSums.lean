module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Generators

public import Mathlib.AlgebraicTopology.SimplicialObject.Op

/-!
@stack 0G5U

# Finite-sum formulas for free-forgetful resolution generators

This leaf records the coefficientwise face and degeneracy formulas for finite families, `Finset`
supports, and `Finsupp` supports. The generator-level owners live in `Generators`.
-/

@[expose] public section

open CategoryTheory

universe u uι uκ

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

/-!
## Stacks indexing

Stacks counts the comonad factors from the outermost bracket (Tag 0G5M). The canonical
Lean `face` and `degeneracy` count in the opposite direction: on source degree `m`,
Stacks index `i` is Lean index `m - i`. In particular, the two maps in source degree one
are interchanged. The `.zero` and `.one` names below refer to **Stacks** indices.

We use Mathlib's canonical `SimplicialObject.opFunctor` to reverse the simplicial indexing.
The following abbreviations expose its maps on the existing iterated endofunctors; the
comparison lemmas identify them with the faces and degeneracies of that reindexed object.
This does not assert an isomorphism between a simplicial object and its reversal.
-/

/-- Stacks face `j` from degree `n + 1`, i.e. Lean face `j.rev`. -/
noncomputable abbrev stacksFace (n : ℕ) (j : Fin (n + 2)) :=
  face R n j.rev

/-- Stacks degeneracy `j` from degree `n`, i.e. Lean degeneracy `j.rev`. -/
noncomputable abbrev stacksDegeneracy (n : ℕ) (j : Fin (n + 1)) :=
  degeneracy R n j.rev

/-- The Stacks-indexed face is the face of the canonical resolution with reversed indexing. -/
theorem stacksFace_eq_opFunctor_δ (n : ℕ) (j : Fin (n + 2)) :
    stacksFace R n j =
      (SimplicialObject.opFunctor.obj (comonad R).simplicialResolution).δ j := by
  set_option backward.isDefEq.respectTransparency false in
    rw [SimplicialObject.opFunctor_obj_δ]
    change stacksFace R n j =
      𝟙 _ ≫ (comonad R).simplicialResolution.δ j.rev ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Comonad.simplicialResolution.face (comonad R) j.rev).symm

/-- The Stacks-indexed degeneracy is the degeneracy of the resolution with reversed indexing. -/
theorem stacksDegeneracy_eq_opFunctor_σ (n : ℕ) (j : Fin (n + 1)) :
    stacksDegeneracy R n j =
      (SimplicialObject.opFunctor.obj (comonad R).simplicialResolution).σ j := by
  set_option backward.isDefEq.respectTransparency false in
    rw [SimplicialObject.opFunctor_obj_σ]
    change stacksDegeneracy R n j =
      𝟙 _ ≫ (comonad R).simplicialResolution.σ j.rev ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Comonad.simplicialResolution.degeneracy (comonad R) j.rev).symm

/-- The counit evaluates a finite weighted sum of free generators coefficientwise. -/
@[stacks 0G5U "free-module counit on finite sums"]
theorem counit.sum.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} [Fintype κ]
    (s : κ → R) (m : κ → M) :
    ((counit R).app M) (∑ j, s j • ModuleCat.freeMk (m j)) =
      ∑ j, s j • m j := by
  classical
  change ((counit R).app M).hom (∑ j, s j • ModuleCat.freeMk (m j)) = _
  rw [map_sum]
  change (∑ j, ((counit R).app M).hom (s j • ModuleCat.freeMk (m j))) = ∑ j, s j • m j
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((counit R).app M).hom (ModuleCat.freeMk (m j)) = m j :=
    counit.freeMk M (m j)
  exact (((counit R).app M).hom.map_smul (s j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => s j • z) hfree)

/-- The comultiplication brackets a finite weighted sum of free generators coefficientwise. -/
@[stacks 0G5U "free-module comultiplication on finite sums"]
theorem comultiplication.sum.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} [Fintype κ]
    (s : κ → R) (m : κ → M) :
    ((comultiplication R).app M) (∑ j, s j • ModuleCat.freeMk (m j)) =
      ∑ j, s j • ModuleCat.freeMk (ModuleCat.freeMk (m j)) := by
  classical
  change ((comultiplication R).app M).hom
      (∑ j, s j • ModuleCat.freeMk (m j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((comultiplication R).app M).hom (ModuleCat.freeMk (m j)) =
      ModuleCat.freeMk (ModuleCat.freeMk (m j)) := comultiplication.freeMk M (m j)
  exact (((comultiplication R).app M).hom.map_smul (s j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => s j • z) hfree)

/-- Stacks face `d₀` flattens a nested finite sum of free generators. -/
@[stacks 0G5U "Stacks d_0 on nested free-module sums"]
theorem face.zero.nestedSum {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} [Fintype ι] [∀ i, Fintype (κ i)]
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksFace R 0 (0 : Fin 2)).app M
        (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i, ∑ j, (r i * s i j) • ModuleCat.freeMk (m i j) := by
  classical
  change ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i, ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.zero.freeMk (R := R) M (∑ j, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))
  calc
    _ = r i • ((stacksFace R 0 (0 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • (∑ j, s i j • ModuleCat.freeMk (m i j)) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • (∑ j ∈ (Finset.univ : Finset (κ i)),
        s i j • ModuleCat.freeMk (m i j)) := rfl
    _ = ∑ j ∈ (Finset.univ : Finset (κ i)),
        r i • (s i j • ModuleCat.freeMk (m i j)) :=
      (Finset.smul_sum (r := r i) (s := Finset.univ)
        (f := fun j => s i j • ModuleCat.freeMk (m i j)))
    _ = _ := by simp [smul_smul]

/-- Stacks face `d₁` evaluates the inner finite sum inside every outer free generator. -/
@[stacks 0G5U "Stacks d_1 on nested free-module sums"]
theorem face.one.nestedSum {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} [Fintype ι] [∀ i, Fintype (κ i)]
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksFace R 0 (1 : Fin 2)).app M
        (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i, r i • ModuleCat.freeMk (∑ j, s i j • m i j) := by
  classical
  change ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i, ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.one.freeMk (R := R) M (∑ j, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))
  have hinner := counit.sum.freeMk (R := R) M (fun j => s i j) (fun j => m i j)
  calc
    _ = r i • ((stacksFace R 0 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((counit R).app M (∑ j, s i j • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • ModuleCat.freeMk (∑ j, s i j • m i j) :=
          congrArg (fun z => r i • ModuleCat.freeMk z) hinner

/-- Stacks degeneracy `s₀` adds one outer bracket to a nested finite sum. -/
@[stacks 0G5U "Stacks s_0 on nested free-module sums"]
theorem degeneracy.zero.nestedSum {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} [Fintype ι] [∀ i, Fintype (κ i)]
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (0 : Fin 2)).app M
        (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i, r i • ModuleCat.freeMk
        (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i, ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.zero.freeMk (R := R) M (∑ j, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))
  exact hsmul.trans (congrArg (fun z => r i • z) hfree)

/-- Stacks degeneracy `s₁` brackets each inner generator in a nested finite sum. -/
@[stacks 0G5U "Stacks s_1 on nested free-module sums"]
theorem degeneracy.one.nestedSum {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} [Fintype ι] [∀ i, Fintype (κ i)]
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (1 : Fin 2)).app M
        (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i, r i • ModuleCat.freeMk
        (∑ j, s i j • ModuleCat.freeMk (ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (∑ i, r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i, ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.one.freeMk (R := R) M (∑ j, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j)))
  calc
    _ = r i • ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((comultiplication R).app M (∑ j, s i j • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = _ := congrArg (fun z => r i • ModuleCat.freeMk z)
      (comultiplication.sum.freeMk (R := R) M (fun j => s i j) (fun j => m i j))

/-!
The statements below are the finite-support core of the coefficientwise formulas. The
ambient-`Fintype` versions above remain the source-facing entry points; downstream arguments
should use these `Finset`/`Finsupp` forms whenever only a local finite support is available.
-/

/-- The counit evaluates a weighted sum over an arbitrary finite index set. -/
@[stacks 0G5U "free-module counit on Finset-supported sums"]
theorem counit.finset.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} (t : Finset κ)
    (s : κ → R) (m : κ → M) :
    ((counit R).app M) (∑ j ∈ t, s j • ModuleCat.freeMk (m j)) =
      ∑ j ∈ t, s j • m j := by
  classical
  change ((counit R).app M).hom (∑ j ∈ t, s j • ModuleCat.freeMk (m j)) = _
  rw [map_sum]
  change (∑ j ∈ t, ((counit R).app M).hom (s j • ModuleCat.freeMk (m j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((counit R).app M).hom (ModuleCat.freeMk (m j)) = m j := counit.freeMk M (m j)
  exact (((counit R).app M).hom.map_smul (s j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => s j • z) hfree)

/-- The comultiplication brackets a weighted sum over an arbitrary finite index set. -/
@[stacks 0G5U "free-module comultiplication on Finset-supported sums"]
theorem comultiplication.finset.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} (t : Finset κ)
    (s : κ → R) (m : κ → M) :
    ((comultiplication R).app M) (∑ j ∈ t, s j • ModuleCat.freeMk (m j)) =
      ∑ j ∈ t, s j • ModuleCat.freeMk (ModuleCat.freeMk (m j)) := by
  classical
  change ((comultiplication R).app M).hom (∑ j ∈ t, s j • ModuleCat.freeMk (m j)) = _
  rw [map_sum]
  change (∑ j ∈ t, ((comultiplication R).app M).hom (s j • ModuleCat.freeMk (m j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((comultiplication R).app M).hom (ModuleCat.freeMk (m j)) =
      ModuleCat.freeMk (ModuleCat.freeMk (m j)) := comultiplication.freeMk M (m j)
  exact (((comultiplication R).app M).hom.map_smul (s j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => s j • z) hfree)

/-- The counit evaluates a finitely supported weighted sum of free generators. -/
@[stacks 0G5U "free-module counit on Finsupp-supported sums"]
theorem counit.finsupp.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} (v : κ →₀ R)
    (m : κ → M) :
    ((counit R).app M) (v.sum fun j a => a • ModuleCat.freeMk (m j)) =
      v.sum fun j a => a • m j := by
  classical
  change ((counit R).app M).hom (v.sum fun j a => a • ModuleCat.freeMk (m j)) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ j ∈ v.support, ((counit R).app M).hom
      (v j • ModuleCat.freeMk (m j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((counit R).app M).hom (ModuleCat.freeMk (m j)) = m j := counit.freeMk M (m j)
  exact (((counit R).app M).hom.map_smul (v j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => v j • z) hfree)

/-- The comultiplication brackets a finitely supported weighted sum of free generators. -/
@[stacks 0G5U "free-module comultiplication on Finsupp-supported sums"]
theorem comultiplication.finsupp.freeMk {R : Type u} [Ring R]
    (M : ModuleCat R) {κ : Type uκ} (v : κ →₀ R)
    (m : κ → M) :
    ((comultiplication R).app M) (v.sum fun j a => a • ModuleCat.freeMk (m j)) =
      v.sum fun j a => a • ModuleCat.freeMk (ModuleCat.freeMk (m j)) := by
  classical
  change ((comultiplication R).app M).hom (v.sum fun j a => a • ModuleCat.freeMk (m j)) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ j ∈ v.support, ((comultiplication R).app M).hom
      (v j • ModuleCat.freeMk (m j))) = _
  apply Finset.sum_congr rfl
  intro j hj
  have hfree : ((comultiplication R).app M).hom (ModuleCat.freeMk (m j)) =
      ModuleCat.freeMk (ModuleCat.freeMk (m j)) := comultiplication.freeMk M (m j)
  exact (((comultiplication R).app M).hom.map_smul (v j) (ModuleCat.freeMk (m j))).trans
    (congrArg (fun z => v j • z) hfree)

/-- Stacks face `d₀` flattens a nested sum over arbitrary finite index sets. -/
@[stacks 0G5U "Stacks d_0 on nested Finset-supported sums"]
theorem face.zero.nestedFinset {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (t : Finset ι) (u : ∀ i, Finset (κ i))
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksFace R 0 (0 : Fin 2)).app M
        (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i ∈ t, ∑ j ∈ u i, (r i * s i j) • ModuleCat.freeMk (m i j) := by
  classical
  change ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i ∈ t, ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.zero.freeMk (R := R) M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))
  calc
    _ = r i • ((stacksFace R 0 (0 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)) :=
          congrArg (fun z => r i • z) hfree
    _ = ∑ j ∈ u i, r i • (s i j • ModuleCat.freeMk (m i j)) :=
      (Finset.smul_sum (r := r i) (s := u i)
        (f := fun j => s i j • ModuleCat.freeMk (m i j)))
    _ = _ := by simp [smul_smul]

/-- Stacks face `d₁` evaluates each inner sum in a nested finite-support expression. -/
@[stacks 0G5U "Stacks d_1 on nested Finset-supported sums"]
theorem face.one.nestedFinset {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (t : Finset ι) (u : ∀ i, Finset (κ i))
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksFace R 0 (1 : Fin 2)).app M
        (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • m i j) := by
  classical
  change ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i ∈ t, ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.one.freeMk (R := R) M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))
  have hinner := counit.finset.freeMk (R := R) M (u i) (fun j => s i j) (fun j => m i j)
  calc
    _ = r i • ((stacksFace R 0 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((counit R).app M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • m i j) :=
          congrArg (fun z => r i • ModuleCat.freeMk z) hinner

/-- Stacks degeneracy `s₀` adds an outer bracket to a nested finite-support expression. -/
@[stacks 0G5U "Stacks s_0 on nested Finset-supported sums"]
theorem degeneracy.zero.nestedFinset {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (t : Finset ι) (u : ∀ i, Finset (κ i))
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (0 : Fin 2)).app M
        (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i ∈ t, r i • ModuleCat.freeMk
        (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i ∈ t, ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.zero.freeMk (R := R) M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))
  exact hsmul.trans (congrArg (fun z => r i • z) hfree)

/-- Stacks degeneracy `s₁` brackets every inner generator in a nested finite-support expression. -/
@[stacks 0G5U "Stacks s_1 on nested Finset-supported sums"]
theorem degeneracy.one.nestedFinset {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (t : Finset ι) (u : ∀ i, Finset (κ i))
    (r : ι → R) (s : ∀ i, κ i → R) (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (1 : Fin 2)).app M
        (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) =
      ∑ i ∈ t, r i • ModuleCat.freeMk
        (∑ j ∈ u i, s i j • ModuleCat.freeMk (ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (∑ i ∈ t, r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) = _
  rw [map_sum]
  change (∑ i ∈ t, ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.one.freeMk (R := R) M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j)))
  have hcomp := comultiplication.finset.freeMk (R := R) M (u i) (fun j => s i j) (fun j => m i j)
  calc
    _ = r i • ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((comultiplication R).app M (∑ j ∈ u i, s i j • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • ModuleCat.freeMk
        (∑ j ∈ u i, s i j • ModuleCat.freeMk (ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • ModuleCat.freeMk z) hcomp

/-- Stacks face `d₀` flattens a nested finitely supported coefficient expression. -/
@[stacks 0G5U "Stacks d_0 on nested Finsupp-supported sums"]
theorem face.zero.nestedFinsupp {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (r : ι →₀ R) (s : ∀ i, κ i →₀ R)
    (m : ∀ i, κ i → M) :
    (stacksFace R 0 (0 : Fin 2)).app M
        (r.sum fun i a => a • ModuleCat.freeMk
          ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) =
      r.sum fun i a => (s i).sum fun j b =>
        (a * b) • ModuleCat.freeMk (m i j) := by
  classical
  change ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (r.sum (fun i a => a • ModuleCat.freeMk
        ((s i).sum (fun j b => b • ModuleCat.freeMk (m i j))))) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ i ∈ r.support, ((stacksFace R 0 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.zero.freeMk (R := R) M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))
  calc
    _ = r i • ((stacksFace R 0 (0 : Fin 2)).app M).hom
        (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)) :=
          congrArg (fun z => r i • z) hfree
    _ = ∑ j ∈ (s i).support, r i • ((s i) j • ModuleCat.freeMk (m i j)) := by
      change r i • (∑ j ∈ (s i).support, (s i) j • ModuleCat.freeMk (m i j)) = _
      exact Finset.smul_sum
    _ = _ := by simp [smul_smul]

/-- Stacks face `d₁` evaluates each inner finitely supported coefficient expression. -/
@[stacks 0G5U "Stacks d_1 on nested Finsupp-supported sums"]
theorem face.one.nestedFinsupp {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (r : ι →₀ R) (s : ∀ i, κ i →₀ R)
    (m : ∀ i, κ i → M) :
    (stacksFace R 0 (1 : Fin 2)).app M
        (r.sum fun i a => a • ModuleCat.freeMk
          ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) =
      r.sum fun i a => a • ModuleCat.freeMk
        ((s i).sum fun j b => b • m i j) := by
  classical
  change ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (r.sum (fun i a => a • ModuleCat.freeMk
        ((s i).sum (fun j b => b • ModuleCat.freeMk (m i j))))) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ i ∈ r.support, ((stacksFace R 0 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := face.one.freeMk (R := R) M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksFace R 0 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))
  have hinner := counit.finsupp.freeMk (R := R) M (s i) (fun j => m i j)
  calc
    _ = r i • ((stacksFace R 0 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((counit R).app M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • ModuleCat.freeMk ((s i).sum fun j b => b • m i j) :=
          congrArg (fun z => r i • ModuleCat.freeMk z) hinner

/-- Stacks degeneracy `s₀` adds an outer bracket to a nested finitely supported expression. -/
@[stacks 0G5U "Stacks s_0 on nested Finsupp-supported sums"]
theorem degeneracy.zero.nestedFinsupp {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (r : ι →₀ R) (s : ∀ i, κ i →₀ R)
    (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (0 : Fin 2)).app M
        (r.sum fun i a => a • ModuleCat.freeMk
          ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) =
      r.sum fun i a => a • ModuleCat.freeMk
        (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (r.sum (fun i a => a • ModuleCat.freeMk
        ((s i).sum (fun j b => b • ModuleCat.freeMk (m i j))))) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ i ∈ r.support, ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.zero.freeMk (R := R) M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (0 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))
  exact hsmul.trans (congrArg (fun z => r i • z) hfree)

/-- Stacks degeneracy `s₁` brackets every inner generator in a nested finitely supported expression. -/
@[stacks 0G5U "Stacks s_1 on nested Finsupp-supported sums"]
theorem degeneracy.one.nestedFinsupp {R : Type u} [Ring R] (M : ModuleCat R)
    {ι : Type uι} {κ : ι → Type uκ} (r : ι →₀ R) (s : ∀ i, κ i →₀ R)
    (m : ∀ i, κ i → M) :
    (stacksDegeneracy R 1 (1 : Fin 2)).app M
        (r.sum fun i a => a • ModuleCat.freeMk
          ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) =
      r.sum fun i a => a • ModuleCat.freeMk
        ((s i).sum fun j b => b • ModuleCat.freeMk (ModuleCat.freeMk (m i j))) := by
  classical
  change ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (r.sum (fun i a => a • ModuleCat.freeMk
        ((s i).sum (fun j b => b • ModuleCat.freeMk (m i j))))) = _
  simp only [Finsupp.sum]
  rw [map_sum]
  change (∑ i ∈ r.support, ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
      (r i • ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hfree := degeneracy.one.freeMk (R := R) M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))
  have hsmul := ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom.map_smul
    (r i) (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j)))
  have hcomp := comultiplication.finsupp.freeMk (R := R) M (s i) (fun j => m i j)
  calc
    _ = r i • ((stacksDegeneracy R 1 (1 : Fin 2)).app M).hom
        (ModuleCat.freeMk ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) := hsmul
    _ = r i • ModuleCat.freeMk
        ((comultiplication R).app M ((s i).sum fun j b => b • ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • z) hfree
    _ = r i • ModuleCat.freeMk
        ((s i).sum fun j b => b • ModuleCat.freeMk (ModuleCat.freeMk (m i j))) :=
          congrArg (fun z => r i • ModuleCat.freeMk z) hcomp

end CategoryTheory.ModuleCat.FreeForgetResolution
