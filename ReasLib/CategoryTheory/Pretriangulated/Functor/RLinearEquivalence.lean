module

public import ReasLib.CategoryTheory.Adjunction.Linear
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Linear Triangulated Equivalences

This leaf owns the data of an equivalence between `R`-linear pretriangulated
categories together with its shift, triangulated, and linear structures.  The
structures are retained for both quasi-inverse functors, so downstream users
can explicitly select the data carried by either direction. The unit and counit
are required to commute with these chosen shift comparisons.
-/

open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe uR uDA uDB uDC vDA vDB vDC

namespace CategoryTheory

namespace RLinear

section

variable (R : Type uR) [CommRing R]
variable (DA : Type uDA) (DB : Type uDB)
variable [Category.{vDA} DA] [Category.{vDB} DB]
variable [HasZeroObject DA] [HasZeroObject DB]
variable [Preadditive DA] [Preadditive DB]
variable [Linear R DA] [Linear R DB]
variable [HasShift DA ℤ] [HasShift DB ℤ]
variable [∀ n : ℤ, (shiftFunctor DA n).Additive]
variable [∀ n : ℤ, (shiftFunctor DB n).Additive]
variable [Pretriangulated DA] [Pretriangulated DB]

/-- An `R`-linear equivalence of pretriangulated categories, including the
shift, triangulated, and linear structures for both quasi-inverse functors,
and shift-compatible unit and counit isomorphisms. -/
@[stacks 09SC "linear triangulated equivalence"]
structure TriangulatedEquivalence where
  /-- The underlying equivalence of categories. -/
  toEquivalence : DA ≌ DB
  /-- Shift compatibility of the forward functor. -/
  functor_commShift : toEquivalence.functor.CommShift ℤ
  /-- Shift compatibility of the inverse functor. -/
  inverse_commShift : toEquivalence.inverse.CommShift ℤ
  /-- Triangulatedness of the forward functor. -/
  functor_isTriangulated : toEquivalence.functor.IsTriangulated
  /-- Triangulatedness of the inverse functor. -/
  inverse_isTriangulated : toEquivalence.inverse.IsTriangulated
  /-- `R`-linearity of the forward functor. -/
  functor_linear : toEquivalence.functor.Linear R
  /-- `R`-linearity of the inverse functor. -/
  inverse_linear : toEquivalence.inverse.Linear R
  /-- The unit and counit are 2-morphisms of functors with shift.
  The default handles the canonical inverse shift comparison. -/
  commShift : letI := functor_commShift
    letI := inverse_commShift
    toEquivalence.CommShift ℤ := by
      intros
      first | exact Equivalence.commShift_of_functor _ _ | infer_instance

end

namespace TriangulatedEquivalence

variable (R : Type uR) [CommRing R]
variable {DA : Type uDA} {DB : Type uDB}
variable [Category.{vDA} DA] [Category.{vDB} DB]
variable [HasZeroObject DA] [HasZeroObject DB]
variable [Preadditive DA] [Preadditive DB]
variable [Linear R DA] [Linear R DB]
variable [HasShift DA ℤ] [HasShift DB ℤ]
variable [∀ n : ℤ, (shiftFunctor DA n).Additive]
variable [∀ n : ℤ, (shiftFunctor DB n).Additive]
variable [Pretriangulated DA] [Pretriangulated DB]

/-- The forward functor underlying an `RLinear.TriangulatedEquivalence`. -/
abbrev functor (e : TriangulatedEquivalence R DA DB) : DA ⥤ DB :=
  e.toEquivalence.functor

/-- The inverse functor underlying an `RLinear.TriangulatedEquivalence`. -/
abbrev inverse (e : TriangulatedEquivalence R DA DB) : DB ⥤ DA :=
  e.toEquivalence.inverse

/-- Bundle an equivalence when the required structures on both quasi-inverse
functors are already available through typeclass search. -/
def ofEquivalence (e : DA ≌ DB)
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.CommShift ℤ]
    [e.functor.IsTriangulated] [e.inverse.IsTriangulated]
    [e.functor.Linear R] [e.inverse.Linear R] :
    TriangulatedEquivalence R DA DB where
  toEquivalence := e
  functor_commShift := inferInstance
  inverse_commShift := inferInstance
  functor_isTriangulated := inferInstance
  inverse_isTriangulated := inferInstance
  functor_linear := inferInstance
  inverse_linear := inferInstance
  commShift := inferInstance

/- The adjunction-based constructor below is intentionally the canonical owner for equivalences
whose right adjoint is mathematically meaningful (for example, derived tensor--Hom pairs). -/

/-- Bundle an `R`-linear triangulated adjunction whose left functor is an equivalence.  The
resulting categorical equivalence keeps the specified right adjoint as its inverse, rather than
choosing an unrelated quasi-inverse via `Functor.asEquivalence`.  The right-adjoint shift,
triangulated, and linear structures are induced canonically from the adjunction. -/
@[stacks 09S7 "adjunction-based linear triangulated equivalence"]
noncomputable def ofAdjunction
    {F : DA ⥤ DB} {G : DB ⥤ DA} (adj : F ⊣ G) (hF : F.IsEquivalence)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R] :
    TriangulatedEquivalence R DA DB := by
  -- Local instance justification (proof-local temporary data): expose the supplied equivalence
  -- certificate only while `Adjunction.toEquivalence` packages the unit and counit.
  letI : F.IsEquivalence := hF
  exact
    { toEquivalence := adj.toEquivalence
      functor_commShift := by
        change F.CommShift ℤ
        infer_instance
      inverse_commShift := adj.rightAdjointCommShift ℤ
      commShift := by
        letI : adj.toEquivalence.functor.CommShift ℤ := inferInstanceAs (F.CommShift ℤ)
        letI : adj.toEquivalence.inverse.CommShift ℤ := adj.rightAdjointCommShift ℤ
        exact Equivalence.CommShift.mk' _ _
          (adj.commShift_of_leftAdjoint ℤ).commShift_unit
      functor_isTriangulated := by
        change F.IsTriangulated
        infer_instance
      inverse_isTriangulated := by
        -- Local instance justification (proof-local temporary data): the right-adjoint
        -- triangulation theorem consumes the adjunction-induced shift comparison.
        letI : G.CommShift ℤ := adj.rightAdjointCommShift ℤ
        change G.IsTriangulated
        exact adj.isTriangulatedWith_rightAdjoint
      functor_linear := by
        change F.Linear R
        infer_instance
      inverse_linear := by
        change G.Linear R
        exact adj.right_adjoint_linear }

/- The projections below are kept as named rewrite points for downstream functor calculations. -/

/-- The forward functor of `ofAdjunction` is the specified left adjoint. -/
@[simp]
theorem ofAdjunction_functor
    {F : DA ⥤ DB} {G : DB ⥤ DA} (adj : F ⊣ G) (hF : F.IsEquivalence)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R] :
    (ofAdjunction R adj hF).functor = F := by rfl

/- The inverse projection is equally important because it preserves the chosen right adjoint. -/

/-- The inverse functor of `ofAdjunction` is the specified right adjoint. -/
@[simp]
theorem ofAdjunction_inverse
    {F : DA ⥤ DB} {G : DB ⥤ DA} (adj : F ⊣ G) (hF : F.IsEquivalence)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R] :
    (ofAdjunction R adj hF).inverse = G := by rfl

/-- Bundle an `R`-linear triangulated functor known to be an equivalence. The categorical
quasi-inverse is the canonical one selected by `Functor.asEquivalence`; its shift structure is
then induced from the forward shift structure. -/
noncomputable def ofFunctor (F : DA ⥤ DB) (hF : F.IsEquivalence)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R] :
    TriangulatedEquivalence R DA DB where
  toEquivalence := @Functor.asEquivalence DA _ DB _ F hF
  functor_commShift :=
    Functor.CommShift.ofIso
      (eqToIso (@Functor.asEquivalence_functor DA _ DB _ F hF)).symm ℤ
  inverse_commShift :=
    -- Local instance justification (instance diamond): the forward shift structure is
    -- transported only to construct mathlib's canonical inverse shift structure.
    letI : (@Functor.asEquivalence DA _ DB _ F hF).functor.CommShift ℤ :=
      Functor.CommShift.ofIso
        (eqToIso (@Functor.asEquivalence_functor DA _ DB _ F hF)).symm ℤ
    (@Functor.asEquivalence DA _ DB _ F hF).commShiftInverse ℤ
  commShift := by
    let e := @Functor.asEquivalence DA _ DB _ F hF
    letI : e.functor.CommShift ℤ := Functor.CommShift.ofIso
      (eqToIso (@Functor.asEquivalence_functor DA _ DB _ F hF)).symm ℤ
    exact e.commShift_of_functor ℤ
  functor_isTriangulated := by
    let e := @Functor.asEquivalence DA _ DB _ F hF
    let i : F ≅ e.functor := (eqToIso (@Functor.asEquivalence_functor DA _ DB _ F hF)).symm
    letI : e.functor.CommShift ℤ := Functor.CommShift.ofIso i ℤ
    letI : NatTrans.CommShift i.hom ℤ := Functor.CommShift.ofIso_compatibility i ℤ
    exact Functor.isTriangulated_of_iso i
  inverse_isTriangulated := by
    let e := @Functor.asEquivalence DA _ DB _ F hF
    let i : F ≅ e.functor := (eqToIso (@Functor.asEquivalence_functor DA _ DB _ F hF)).symm
    letI : e.functor.CommShift ℤ := Functor.CommShift.ofIso i ℤ
    letI : NatTrans.CommShift i.hom ℤ := Functor.CommShift.ofIso_compatibility i ℤ
    letI : e.functor.IsTriangulated := Functor.isTriangulated_of_iso i
    letI : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
    letI : e.toAdjunction.CommShift ℤ := e.toAdjunction.commShift_of_leftAdjoint ℤ
    exact e.toAdjunction.isTriangulated_rightAdjoint
  functor_linear := by
    change F.Linear R
    infer_instance
  inverse_linear := by
    let e := @Functor.asEquivalence DA _ DB _ F hF
    letI : e.functor.Linear R := inferInstanceAs (F.Linear R)
    exact Equivalence.inverseLinear R e

/-- The forward functor of `ofFunctor` is the original functor. -/
@[simp]
theorem ofFunctor_functor (F : DA ⥤ DB) (hF : F.IsEquivalence)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R] :
    (ofFunctor R F hF).functor = F := by rfl

/-- Reverse a linear triangulated equivalence. -/
@[symm]
def symm (e : TriangulatedEquivalence R DA DB) :
    TriangulatedEquivalence R DB DA where
  toEquivalence := e.toEquivalence.symm
  functor_commShift := e.inverse_commShift
  inverse_commShift := e.functor_commShift
  functor_isTriangulated := e.inverse_isTriangulated
  inverse_isTriangulated := e.functor_isTriangulated
  functor_linear := e.inverse_linear
  inverse_linear := e.functor_linear
  commShift := by
    letI : e.toEquivalence.functor.CommShift ℤ := e.functor_commShift
    letI : e.toEquivalence.inverse.CommShift ℤ := e.inverse_commShift
    letI : e.toEquivalence.CommShift ℤ := e.commShift
    exact Equivalence.CommShift.mk' _ _
      (inferInstanceAs (NatTrans.CommShift e.toEquivalence.counitIso.inv ℤ))

/-- The identity linear triangulated equivalence. -/
@[refl]
def refl : TriangulatedEquivalence R DA DA where
  toEquivalence := Equivalence.refl
  functor_commShift := inferInstance
  inverse_commShift := inferInstance
  functor_isTriangulated := by infer_instance
  inverse_isTriangulated := by infer_instance
  functor_linear := inferInstanceAs ((𝟭 DA).Linear R)
  inverse_linear := inferInstanceAs ((𝟭 DA).Linear R)
  commShift := inferInstance

variable {DC : Type uDC} [Category.{vDC} DC]
variable [HasZeroObject DC] [Preadditive DC] [Linear R DC]
variable [HasShift DC ℤ] [∀ n : ℤ, (shiftFunctor DC n).Additive]
variable [Pretriangulated DC]

/-- Compose linear triangulated equivalences. -/
@[trans]
def trans (e : TriangulatedEquivalence R DA DB)
    (e' : TriangulatedEquivalence R DB DC) :
    TriangulatedEquivalence R DA DC where
  toEquivalence := e.toEquivalence.trans e'.toEquivalence
  commShift := by
    letI : e.toEquivalence.functor.CommShift ℤ := e.functor_commShift
    letI : e.toEquivalence.inverse.CommShift ℤ := e.inverse_commShift
    letI : e'.toEquivalence.functor.CommShift ℤ := e'.functor_commShift
    letI : e'.toEquivalence.inverse.CommShift ℤ := e'.inverse_commShift
    letI : e.toEquivalence.CommShift ℤ := e.commShift
    letI : e'.toEquivalence.CommShift ℤ := e'.commShift
    exact inferInstanceAs ((e.toEquivalence.toAdjunction.comp
      e'.toEquivalence.toAdjunction).CommShift ℤ)
  functor_commShift :=
    @Functor.CommShift.comp _ _ _ _ _ _ e.functor e'.functor ℤ _ _ _ _
      e.functor_commShift e'.functor_commShift
  inverse_commShift :=
    @Functor.CommShift.comp _ _ _ _ _ _ e'.inverse e.inverse ℤ _ _ _ _
      e'.inverse_commShift e.inverse_commShift
  functor_isTriangulated := by
    letI : e.toEquivalence.functor.CommShift ℤ := e.functor_commShift
    letI : e'.toEquivalence.functor.CommShift ℤ := e'.functor_commShift
    letI := e.functor_isTriangulated
    letI := e'.functor_isTriangulated
    exact inferInstanceAs (e.functor ⋙ e'.functor).IsTriangulated
  inverse_isTriangulated := by
    letI : e'.toEquivalence.inverse.CommShift ℤ := e'.inverse_commShift
    letI : e.toEquivalence.inverse.CommShift ℤ := e.inverse_commShift
    letI := e'.inverse_isTriangulated
    letI := e.inverse_isTriangulated
    exact inferInstanceAs (e'.inverse ⋙ e.inverse).IsTriangulated
  functor_linear := by
    letI := e.functor_linear
    letI := e'.functor_linear
    exact inferInstanceAs ((e.functor ⋙ e'.functor).Linear R)
  inverse_linear := by
    letI := e'.inverse_linear
    letI := e.inverse_linear
    exact inferInstanceAs ((e'.inverse ⋙ e.inverse).Linear R)

/-- Reversing an equivalence exchanges its forward and inverse functors. -/
@[simp]
theorem symm_functor (e : TriangulatedEquivalence R DA DB) :
    (symm R e).functor = e.inverse := by rfl

/-- The inverse functor of the reversed equivalence is the original forward functor. -/
@[simp]
theorem symm_inverse (e : TriangulatedEquivalence R DA DB) :
    (symm R e).inverse = e.functor := by rfl

/-- The forward functor of the identity equivalence is the identity functor. -/
@[simp]
theorem refl_functor : (refl R (DA := DA)).functor = 𝟭 DA := by rfl

/-- The forward functor of a composite equivalence is the composite of the forward functors. -/
@[simp]
theorem trans_functor (e : TriangulatedEquivalence R DA DB)
    (e' : TriangulatedEquivalence R DB DC) :
    (trans R e e').functor = e.functor ⋙ e'.functor := by rfl

/-- The inverse functor of a composite equivalence is the reverse composite of the inverses. -/
@[simp]
theorem trans_inverse (e : TriangulatedEquivalence R DA DB)
    (e' : TriangulatedEquivalence R DB DC) :
    (trans R e e').inverse = e'.inverse ⋙ e.inverse := by rfl

end TriangulatedEquivalence

end RLinear

end CategoryTheory
