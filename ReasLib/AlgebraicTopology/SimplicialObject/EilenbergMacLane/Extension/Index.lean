module

public import ReasLib.Algebra.Homology.ChainComplex.Disk
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Functor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Eilenberg-MacLane extension objects and summand indices

This file owns the Dold-Kan image of the disk complex together with the two-family summand index
and its partial pullback along simplex operators.  The index and pull use Mathlib's initial-face
(`d₀`) convention; the source final-face convention is transported in the separate
`Extension.SourceIndex` leaf.  The degreewise coproduct and short-complex APIs are separate
downstream leaves.

@stack 0192
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]

section

variable [HasFiniteCoproducts 𝒜]

/-- The Dold-Kan image of the two-term identity complex, functorial in the coefficient object. -/
@[stacks 0192 "Eilenberg-MacLane extension object functor"]
noncomputable abbrev functor (k : ℕ) : 𝒜 ⥤ SimplicialObject 𝒜 :=
  ChainComplex.disk.functor 𝒜 k ⋙ AlgebraicTopology.DoldKan.Γ₀

/-- The Dold-Kan image of the two-term identity complex. -/
@[stacks 0192 "Eilenberg-MacLane extension object"]
noncomputable abbrev object (A : 𝒜) (k : ℕ) : SimplicialObject 𝒜 :=
  (functor (𝒜 := 𝒜) k).obj A

/-- Evaluating the extension functor gives the Dold-Kan image `object A k`. -/
@[simp, stacks 0192 "Eilenberg-MacLane extension functor object formula"]
theorem functor_obj (k : ℕ) (A : 𝒜) :
    (functor (𝒜 := 𝒜) k).obj A = object A k := rfl

/-- The extension functor maps a coefficient morphism by applying `Γ₀` to the corresponding
map of two-term identity complexes. -/
@[simp, stacks 0192 "Eilenberg-MacLane extension functor map formula"]
theorem functor_map (k : ℕ) {A B : 𝒜} (f : A ⟶ B) :
    (functor (𝒜 := 𝒜) k).map f =
      AlgebraicTopology.DoldKan.Γ₀.map (ChainComplex.disk.map k f) := rfl

/-- Degree-`n` summands of the Eilenberg-MacLane extension: epimorphisms to degree `k` or to
degree `k + 1`. -/
@[stacks 0192 "Eilenberg-MacLane extension summand index"]
abbrev Index (k n : ℕ) :=
  SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌ ⊕
    SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌

namespace Index

/-- A degree-`k` epimorphism, viewed as a lower summand of the extension. -/
@[stacks 0192 "lower Eilenberg-MacLane extension summand"]
abbrev lower {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌) : Index k n :=
  .inl a

/-- A degree-`k + 1` epimorphism, viewed as an upper summand of the extension. -/
@[stacks 0192 "upper Eilenberg-MacLane extension summand"]
abbrev upper {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌) : Index k n :=
  .inr a

/-- The common map `[n] ⟶ [k + 1]` represented by an extension index. -/
@[stacks 0192 "d₀-oriented Eilenberg-MacLane extension index map"]
def hom {k n : ℕ} : Index k n → (⦋n⦌ ⟶ ⦋k + 1⦌)
  | .inl a => a.hom ≫ SimplexCategory.δ 0
  | .inr a => a.hom

/-- The common map represented by a lower extension summand. -/
@[simp, stacks 0192 "lower extension summand map formula"]
theorem hom_lower {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌) :
    (lower a).hom = a.hom ≫ SimplexCategory.δ 0 := rfl

/-- The common map represented by an upper extension summand. -/
@[simp, stacks 0192 "upper extension summand map formula"]
theorem hom_upper {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌) :
    (upper a).hom = a.hom := rfl

/-- An extension summand is determined by its common map to `[k + 1]`. -/
@[stacks 0192 "extension summand index injectivity"]
theorem hom_injective {k n : ℕ} :
    Function.Injective (hom (k := k) (n := n)) := by
  rintro (a | a) (b | b) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    change a.hom ≫ SimplexCategory.δ (n := k) 0 = b.hom ≫ SimplexCategory.δ (n := k) 0 at h
    exact (cancel_mono (SimplexCategory.δ (n := k) 0)).1 h
  · exfalso
    change a.hom ≫ SimplexCategory.δ (n := k) 0 = b.hom at h
    haveI : Epi (a.hom ≫ SimplexCategory.δ (n := k) 0) := by
      rw [h]
      infer_instance
    haveI : Epi (SimplexCategory.δ (n := k) 0) :=
      CategoryTheory.epi_of_epi a.hom (SimplexCategory.δ (n := k) 0)
    have hle : k + 1 ≤ k := by
      simpa using SimplexCategory.len_le_of_epi (SimplexCategory.δ (n := k) 0)
    omega
  · exfalso
    change a.hom = b.hom ≫ SimplexCategory.δ (n := k) 0 at h
    haveI : Epi (b.hom ≫ SimplexCategory.δ (n := k) 0) := by
      rw [← h]
      infer_instance
    haveI : Epi (SimplexCategory.δ (n := k) 0) :=
      CategoryTheory.epi_of_epi b.hom (SimplexCategory.δ (n := k) 0)
    have hle : k + 1 ≤ k := by
      simpa using SimplexCategory.len_le_of_epi (SimplexCategory.δ (n := k) 0)
    omega
  · apply congrArg Sum.inr
    apply Subtype.ext
    exact h

/-- The extension index viewed as an index in the canonical Dold-Kan splitting. -/
@[stacks 0192 "Eilenberg-MacLane extension splitting index"]
def toSplitIndex {k n : ℕ} :
    Index k n → SimplicialObject.Splitting.IndexSet (Opposite.op ⦋n⦌)
  | .inl a => ⟨Opposite.op ⦋k⦌, ⟨a.hom, a.property⟩⟩
  | .inr a => ⟨Opposite.op ⦋k + 1⦌, ⟨a.hom, a.property⟩⟩

/-- A lower extension summand selects the corresponding degree-`k` Dold-Kan summand. -/
@[simp, stacks 0192 "lower extension splitting-index formula"]
theorem toSplitIndex_lower {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k⦌) :
    (lower a).toSplitIndex = ⟨Opposite.op ⦋k⦌, ⟨a.hom, a.property⟩⟩ := rfl

/-- An upper extension summand selects the corresponding degree-`k + 1` Dold-Kan summand. -/
@[simp, stacks 0192 "upper extension splitting-index formula"]
theorem toSplitIndex_upper {k n : ℕ}
    (a : SimplexCategory.EpiHom ⦋n⦌ ⦋k + 1⦌) :
    (upper a).toSplitIndex = ⟨Opposite.op ⦋k + 1⦌, ⟨a.hom, a.property⟩⟩ := rfl

/-- Pull an extension index along `[m] ⟶ [n]`. A result of `none` means that the corresponding
summand is mapped to zero. -/
@[stacks 0192 "d₀-oriented partial reindexing of Eilenberg-MacLane extension summands"]
noncomputable def pull {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) : Option (Index k m) :=
  if hfull : Function.Surjective ((φ ≫ hom a).toOrderHom) then
    some (.inr
      ⟨φ ≫ hom a, (SimplexCategory.epi_iff_surjective).2 hfull⟩)
  else if hlen : (⦋k + 1⦌ : SimplexCategory).len =
      (image (φ ≫ hom a)).len + 1 then
    if _ : (image.ι (φ ≫ hom a)).toOrderHom 0 ≠ 0 then
      some (.inl
        ⟨factorThruImage (φ ≫ hom a) ≫
            eqToHom
              (SimplexCategory.ext
                (Nat.add_right_cancel hlen.symm)),
          inferInstance⟩)
    else
      none
  else
    none

private theorem mono_eq_delta_zero {k : ℕ}
    (i : ⦋k⦌ ⟶ ⦋k + 1⦌) [Mono i]
    (hi : i.toOrderHom 0 ≠ 0) : i = SimplexCategory.δ 0 := by
  obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono i
  by_cases hj : j = 0
  · rw [hj]
  · exact False.elim (hi (by
      simpa [SimplexCategory.δ] using Fin.succAbove_ne_zero_zero hj))

private theorem image_ι_eq_delta_zero {k m : ℕ}
    (f : ⦋m⦌ ⟶ ⦋k + 1⦌)
    (hlen : (⦋k + 1⦌ : SimplexCategory).len = (image f).len + 1)
    (hzero : (image.ι f).toOrderHom 0 ≠ 0) :
    eqToHom (SimplexCategory.ext (Nat.add_right_cancel hlen.symm)) ≫
      SimplexCategory.δ 0 = image.ι f := by
  let e : image f = ⦋k⦌ := SimplexCategory.ext (Nat.add_right_cancel hlen.symm)
  have hi : (eqToHom e.symm ≫ image.ι f).toOrderHom 0 ≠ 0 := by
    simpa [SimplexCategory.eqToHom_toOrderHom] using hzero
  have h := mono_eq_delta_zero (eqToHom e.symm ≫ image.ι f) hi
  rw [← h]
  simp

/-- A successful pull represents the composite simplex operator. -/
@[stacks 0192 "successful extension-index pull formula"]
theorem pull.hom {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) {b : Index k m}
    (h : a.pull φ = some b) :
    b.hom = φ ≫ a.hom := by
  classical
  unfold pull at h
  split at h
  · cases h
    rfl
  · split at h
    · split at h
      · cases h
        dsimp [hom]
        rw [Category.assoc, image_ι_eq_delta_zero _ ‹_› ‹_›, image.fac]
      · cases h
    · cases h

private theorem pull_exists_of_hom {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (b : Index k m)
    (h : b.hom = φ ≫ a.hom) : ∃ c, a.pull φ = some c := by
  classical
  cases b with
  | inl b =>
    have himg : image (φ ≫ a.hom) = ⦋k⦌ :=
      SimplexCategory.image_eq (e := b.hom) (i := SimplexCategory.δ 0) h
    have hι : image.ι (φ ≫ a.hom) = eqToHom himg ≫ SimplexCategory.δ 0 := by
      apply SimplexCategory.image_ι_eq
        (e := b.hom ≫ eqToHom himg.symm)
      simpa using h
    have hlen : (⦋k + 1⦌ : SimplexCategory).len =
        (image (φ ≫ a.hom)).len + 1 := by rw [himg]
    have hzero : (image.ι (φ ≫ a.hom)).toOrderHom 0 ≠ 0 := by
      simp [hι, SimplexCategory.eqToHom_toOrderHom, SimplexCategory.δ]
    unfold pull
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | inr b =>
    have hfull : Function.Surjective (φ ≫ a.hom).toOrderHom := by
      rw [← h]
      exact SimplexCategory.epi_iff_surjective.mp b.property
    unfold pull
    rw [dif_pos hfull]
    exact ⟨_, rfl⟩

/-- Pulling succeeds with `b` exactly when `b` represents the composite simplex operator. -/
@[stacks 0192 "successful extension summand pull criterion"]
theorem pull_eq_some_iff {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (b : Index k m) :
    a.pull φ = some b ↔ b.hom = φ ≫ a.hom := by
  constructor
  · exact pull.hom a φ
  · intro h
    obtain ⟨c, hc⟩ := pull_exists_of_hom a φ b h
    have hcb : c = b := hom_injective ((pull.hom a φ hc).trans h.symm)
    simpa only [hcb] using hc

/-- Pulling returns `none` exactly when no extension summand represents the composite simplex
operator. -/
@[stacks 0192 "zero extension summand pull criterion"]
theorem pull_eq_none_iff {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    a.pull φ = none ↔
      ¬ ∃ b : Index k m, b.hom = φ ≫ a.hom := by
  constructor
  · intro hn ⟨b, hb⟩
    have hs := (pull_eq_some_iff a φ b).2 hb
    rw [hn] at hs
    cases hs
  · intro hn
    cases hp : a.pull φ with
    | none => rfl
    | some b => exact False.elim (hn ⟨b, pull.hom a φ hp⟩)

/-- A successful pull has a unique resulting extension summand. -/
@[stacks 0192 "uniqueness of an extension-index pull"]
theorem pull_unique {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) {b c : Index k m}
    (hb : a.pull φ = some b) (hc : a.pull φ = some c) :
    b = c := by
  exact Option.some.inj (hb.symm.trans hc)

/-- Pulling an extension index along the identity leaves it unchanged. -/
@[simp, stacks 0192 "identity extension-index pull"]
theorem pull.id {k n : ℕ} (a : Index k n) :
    a.pull (𝟙 _) = some a := by
  apply (pull_eq_some_iff a _ a).2
  exact (Category.id_comp _).symm

private theorem exists_index_of_comp {k l m : ℕ}
    (f : ⦋m⦌ ⟶ ⦋k + 1⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) (b : Index k l)
    (h : b.hom = ψ ≫ f) : ∃ c : Index k m, c.hom = f := by
  classical
  cases b with
  | inr b =>
    haveI : Epi (ψ ≫ f) := by rw [← h]; exact b.property
    exact ⟨upper ⟨f, CategoryTheory.epi_of_epi ψ f⟩, rfl⟩
  | inl b =>
    have hpos : ∀ i : Fin (k + 1), ∃ x, f.toOrderHom x = i.succ := by
      intro i
      obtain ⟨x, hx⟩ := SimplexCategory.epi_iff_surjective.mp b.property i
      refine ⟨ψ.toOrderHom x, ?_⟩
      have hh := SimplexCategory.congr_toOrderHom_apply h x
      simpa [hom, SimplexCategory.δ, hx] using hh.symm
    by_cases hz : ∃ x, f.toOrderHom x = 0
    · have hf : Function.Surjective f.toOrderHom := by
        intro i
        exact Fin.cases hz hpos i
      exact ⟨upper ⟨f, SimplexCategory.epi_iff_surjective.mpr hf⟩, rfl⟩
    · have hfac : SimplexCategory.factor_δ f 0 ≫ SimplexCategory.δ 0 = f :=
        SimplexCategory.factor_δ_spec f 0 (by simpa using hz)
      have he : ψ ≫ SimplexCategory.factor_δ f 0 = b.hom := by
        apply (cancel_mono (SimplexCategory.δ 0)).1
        rw [Category.assoc, hfac]
        exact h.symm
      haveI : Epi (ψ ≫ SimplexCategory.factor_δ f 0) := by
        rw [he]
        exact b.property
      exact ⟨lower ⟨SimplexCategory.factor_δ f 0,
        CategoryTheory.epi_of_epi ψ _⟩, hfac⟩

/-- Pulling extension indices is compatible with composition of simplex operators. -/
@[stacks 0192 "composition of extension-index pulls"]
theorem pull.comp {k l m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (ψ : ⦋l⦌ ⟶ ⦋m⦌) :
    a.pull (ψ ≫ φ) =
      (a.pull φ).bind fun b => b.pull ψ := by
  cases hp : a.pull φ with
  | none =>
    simp only [Option.bind_none]
    apply (pull_eq_none_iff a (ψ ≫ φ)).2
    rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := exists_index_of_comp (φ ≫ a.hom) ψ c
      (by simpa only [Category.assoc] using hc)
    have hs := (pull_eq_some_iff a φ b).2 hb
    rw [hp] at hs
    cases hs
  | some b =>
    simp only [Option.bind_some]
    have hb := pull.hom a φ hp
    cases hq : b.pull ψ with
    | none =>
      apply (pull_eq_none_iff a (ψ ≫ φ)).2
      rintro ⟨c, hc⟩
      have hs := (pull_eq_some_iff b ψ c).2
        (by simpa only [hb, Category.assoc] using hc)
      rw [hq] at hs
      cases hs
    | some c =>
      apply (pull_eq_some_iff a (ψ ≫ φ) c).2
      simpa only [hb, Category.assoc] using pull.hom b ψ hq

private theorem splitting_pull_eq {m n t u : ℕ}
    (e : ⦋n⦌ ⟶ ⦋t⦌) [Epi e] (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (e' : ⦋m⦌ ⟶ ⦋u⦌) [Epi e'] (i : ⦋u⦌ ⟶ ⦋t⦌) [Mono i]
    (h : e' ≫ i = φ ≫ e) :
    (SimplicialObject.Splitting.IndexSet.mk e).pull φ.op =
      SimplicialObject.Splitting.IndexSet.mk e' := by
  have himg : image (φ ≫ e) = ⦋u⦌ := SimplexCategory.image_eq h
  apply SimplicialObject.Splitting.IndexSet.ext _ _ (congrArg Opposite.op himg)
  change factorThruImage (φ ≫ e) ≫ eqToHom himg = e'
  have hι : image.ι (φ ≫ e) = eqToHom himg ≫ i := by
    apply SimplexCategory.image_ι_eq (e := e' ≫ eqToHom himg.symm)
    simpa using h
  apply (cancel_mono i).1
  rw [Category.assoc, ← hι, image.fac, h]

/-- A successful extension-index pull agrees with the pull in the canonical Dold-Kan
splitting. -/
@[stacks 0192 "extension-index pull and splitting pull comparison"]
theorem toSplitIndex.pull {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) {b : Index k m}
    (h : a.pull φ = some b) :
    (a.toSplitIndex).pull φ.op = b.toSplitIndex := by
  have hh := pull.hom a φ h
  rcases a with a | a <;> rcases b with b | b <;> dsimp [hom] at hh
  · apply splitting_pull_eq a.hom φ b.hom (𝟙 _)
    simpa only [hom, ← Category.assoc, cancel_mono, Category.comp_id] using hh
  · haveI : Epi ((φ ≫ a.hom) ≫ SimplexCategory.δ (n := k) 0) := by
      rw [Category.assoc, ← hh]
      exact b.property
    haveI : Epi (SimplexCategory.δ (n := k) 0) :=
      CategoryTheory.epi_of_epi (φ ≫ a.hom) _
    have hle : k + 1 ≤ k :=
      SimplexCategory.len_le_of_epi (SimplexCategory.δ (n := k) 0)
    omega
  · exact splitting_pull_eq a.hom φ b.hom (SimplexCategory.δ 0) hh
  · apply splitting_pull_eq a.hom φ b.hom (𝟙 _)
    simpa only [Category.comp_id] using hh

end Index

end

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension
