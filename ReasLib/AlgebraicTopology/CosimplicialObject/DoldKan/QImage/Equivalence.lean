module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.MooreComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Dold--Kan equivalence for the canonical normalized quotient

The default first-coface quotient is compared to Moore cochains after signed reversal.
The historical image-quotient equivalence remains under `transported`.

@stack 019I
-/

@[expose] public section

open CategoryTheory AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The canonical normalized image quotient realizes the cosimplicial Dold--Kan equivalence. -/
@[stacks 019I "canonical normalized image quotient equivalence"]
noncomputable def equivalence : CosimplicialObject A ≌ CochainComplex A ℕ :=
  (normalizedMooreCochainComplex.equivalence (A := A)).changeFunctor
    (moore.natIso (A := A))

/-- The canonical normalized image quotient functor is an equivalence. -/
@[instance, stacks 019I "canonical normalized image quotient is an equivalence"]
theorem functor.isEquivalence :
    (functor (A := A)).IsEquivalence := equivalence.isEquivalence_functor

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

namespace CategoryTheory.CosimplicialObject.DoldKan.reversal

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Double simplex reversal is naturally the identity. -/
def twiceNatIso : functor (A := A) ⋙ functor ≅ 𝟭 (CosimplicialObject A) :=
  NatIso.ofComponents twiceIso (fun f => by
    ext n
    change f.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.app _
    simp only [Category.comp_id, Category.id_comp])

/-- Reversal is a self-equivalence with the same explicit inverse functor. -/
def equivalence : CosimplicialObject A ≌ CosimplicialObject A :=
  Equivalence.mk functor functor twiceNatIso.symm twiceNatIso

end CategoryTheory.CosimplicialObject.DoldKan.reversal

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The source Dold--Kan equivalence uses reversal and the explicit source-to-Moore comparison. -/
def equivalence : CosimplicialObject A ≌ CochainComplex A ℕ :=
  ((reversal.equivalence (A := A)).trans
    (normalizedMooreCochainComplex.equivalence (A := A))).changeFunctor moore.natIso.symm

instance functor.isEquivalence : (functor (A := A)).IsEquivalence :=
  equivalence.isEquivalence_functor

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized
