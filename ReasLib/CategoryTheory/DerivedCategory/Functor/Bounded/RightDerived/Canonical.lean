module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Existence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Comparison
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Canonical Bounded-Below Right Derived Functor

This file specializes the total right-derived construction to bounded-below homotopy and derived
categories.  It also owns the resolution-independent degreewise vanishing condition used by
finite-cohomological-dimension arguments.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded.Denominator

variable {A : Type uA} [Category.{vA} A] [Abelian A] (X : A)

/-- The actual forward quasi-isomorphism denominators out of `X[0]` in `K⁺(A)`. -/
abbrev System :=
  (HomotopyCategory.Plus.quasiIso A).Under ⊤
    ((HomotopyCategory.Plus.singleFunctor A 0).obj X)

/-- Strict nonnegativity is a condition on the underlying complex, not merely its homology. -/
def nonnegative : ObjectProperty (System X) :=
  fun s ↦ CochainComplex.IsStrictlyGE s.right.obj.as 0

/-- A quasi-isomorphism from `X[0]` forces the target homology to vanish below zero. -/
theorem target_isGE (s : System X) : CochainComplex.IsGE s.right.obj.as 0 := by
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient A (up ℤ)).map_surjective s.hom.hom
  have hq : _root_.QuasiIso f := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp
    rw [hf]
    exact (HomotopyCategory.Plus.quasiIso_iff A s.hom).mp s.prop
  letI := hq
  rw [CochainComplex.isGE_iff]
  intro i hi
  apply (exactAt_iff_of_quasiIsoAt f i).mp
  exact HomologicalComplex.exactAt_single_obj (up ℤ) 0 X i (by omega)

/-- The target of the canonical nonnegative refinement, with its explicit boundedness witness. -/
def truncationTarget (s : System X) : HomotopyCategory.Plus A :=
  ⟨(HomotopyCategory.quotient A (up ℤ)).obj (CochainComplex.truncGE s.right.obj.as 0), by
    rw [HomotopyCategory.plus_quotient_obj_iff]
    exact ⟨0, inferInstance⟩⟩

/-- The forward refinement arrow is the homotopy class of `K ⟶ τ≥0 K`. -/
def truncationMap (s : System X) : s.right ⟶ truncationTarget X s :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient A (up ℤ)).map (CochainComplex.πTruncGE s.right.obj.as 0))

/-- The truncation arrow is itself a denominator, by the homology of `X[0]`. -/
theorem truncationMap_mem (s : System X) :
    HomotopyCategory.Plus.quasiIso A (truncationMap X s) := by
  haveI := target_isGE X s
  change HomotopyCategory.quasiIso A (up ℤ)
    ((HomotopyCategory.quotient A (up ℤ)).map (CochainComplex.πTruncGE s.right.obj.as 0))
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
  infer_instance

/-- Refining a denominator by its canonical nonnegative truncation. -/
def truncate (s : System X) : System X :=
  MorphismProperty.Under.mk ⊤ (s.hom ≫ truncationMap X s)
    ((HomotopyCategory.Plus.quasiIso A).comp_mem _ _ s.prop (truncationMap_mem X s))

/-- The refinement lies in the strict nonnegative subsystem. -/
theorem truncate_nonnegative (s : System X) : nonnegative X (truncate X s) := by
  change CochainComplex.IsStrictlyGE (CochainComplex.truncGE s.right.obj.as 0) 0
  infer_instance

/-- The denominator triangle commutes with the specified forward truncation arrow. -/
@[simp]
theorem truncate_hom (s : System X) :
    (truncate X s).hom = s.hom ≫ truncationMap X s := rfl

/-- The specified truncation comparison, as an arrow of the denominator category. -/
def toTruncate (s : System X) : s ⟶ truncate X s :=
  MorphismProperty.Under.homMk (truncationMap X s) rfl

/-- Forward denominators are filtered; the proof uses the proved left fraction calculus. -/
theorem system_isFiltered : IsFiltered (System X) where
  nonempty := ⟨MorphismProperty.Under.mk ⊤ (𝟙 _)
    ((HomotopyCategory.Plus.quasiIso A).id_mem _)⟩
  cocone_objs U V := by
    obtain ⟨φ, hφ⟩ :=
      (MorphismProperty.RightFraction.mk U.hom U.prop V.hom).exists_leftFraction
    exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ φ.s)
      ((HomotopyCategory.Plus.quasiIso A).comp_mem _ _ V.prop φ.hs),
      MorphismProperty.Under.homMk φ.f hφ.symm,
      MorphismProperty.Under.homMk φ.s rfl, trivial⟩
  cocone_maps {U V} f g := by
    obtain ⟨Z, t, ht, h⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
      f.right g.right U.hom U.prop
      ((MorphismProperty.Under.w f).trans (MorphismProperty.Under.w g).symm)
    exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ t)
      ((HomotopyCategory.Plus.quasiIso A).comp_mem _ _ V.prop ht),
      MorphismProperty.Under.homMk t rfl, MorphismProperty.Under.Hom.ext h⟩

/-- Stacks 05TD: the strict nonnegative forward denominators are cofinal.
Every denominator has the specified truncation refinement; filteredness supplies the
compatibility between refinements, including parallel comparison maps. -/
theorem nonnegative_final : (nonnegative X).ι.Final := by
  letI := system_isFiltered X
  apply Functor.final_of_exists_of_isFiltered_of_fullyFaithful
  intro s
  exact ⟨⟨truncate X s, truncate_nonnegative X s⟩, ⟨toTruncate X s⟩⟩

end CategoryTheory.Functor.RightDerived.Bounded.Denominator

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
  (F : A ⥤ B) [F.Additive]

/-- Enough bounded right-acyclic objects canonically provide the bounded-below right derived
functor required by the degree API. -/
@[stacks 05TA]
theorem hasDerived
    [(Functor.RightAcyclic.Bounded F).HasMonoEmbedding] :
    F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A) := by
  let hPointwise :
      F.toBoundedBelowDerived.HasPointwiseRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso A) :=
    Functor.RightAcyclic.Bounded.hasPointwiseDerived F
  exact @Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor
    _ _ _ _ _ _ hPointwise

/-- The canonical bounded-below right derived functor of `F`. -/
@[stacks 015A]
abbrev functor
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  F.toBoundedBelowDerived.totalRightDerived
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A)

/-- The canonical localization unit of the bounded-below right derived
functor. -/
@[stacks 015A]
noncomputable abbrev unit
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    F.toBoundedBelowDerived ⟶
      (DerivedCategory.Plus.Qh :
        HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A) ⋙ functor F :=
  F.toBoundedBelowDerived.totalRightDerivedUnit
    (DerivedCategory.Plus.Qh :
      HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
    (HomotopyCategory.Plus.quasiIso A)

/-- The degree-`i` functor of the canonical bounded-below right derived functor. -/
@[stacks 015A]
abbrev degree
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (i : ℤ) : A ⥤ B :=
  RightDerived.degree (functor F) i

/-- The canonical comparison from the underived functor to the zeroth right
derived functor. -/
@[stacks 015A]
noncomputable abbrev zero
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] :
    F ⟶ degree F 0 :=
  RightDerived.zero F (functor F) (unit F)

namespace Vanishes

/-- The canonical bounded-below right derived functor vanishes in degree `n`. -/
@[stacks 07K7]
abbrev inDegree
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (n : ℕ) : Prop :=
  IsZero (degree F n)

/-- Degreewise vanishing of the bounded-below right derived functor is equivalent to objectwise
vanishing. -/
@[stacks 07K7]
theorem inDegree_iff
    [F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)]
    (n : ℕ) :
    inDegree F n ↔ ∀ X : A, IsZero ((degree F n).obj X) := sorry

end Vanishes


end CategoryTheory.Functor.RightDerived.Bounded
