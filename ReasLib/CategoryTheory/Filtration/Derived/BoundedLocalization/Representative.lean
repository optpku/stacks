module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
import Lean.Elab.Tactic.Omega

/-!
# Stored representatives and finite lower truncations

The canonical localization retains its objects. Lower truncation reuses the existing filtered
truncation owner. Its finiteness proof below is proved from the original filtration bounds,
since these bounds may subsequently be selected by an injective-resolution construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.Representative

variable {C : Type u} [_root_.CategoryTheory.Category.{v} C] [Abelian C]

/-- Images preserve the bottom subobject, by the image/pullback adjunction. -/
theorem exists_bot {X Y : C} (f : X ⟶ Y) :
    (Subobject.«exists» f).obj ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  exact leOfHom (((Subobject.existsPullbackAdj f).homEquiv ⊥ ⊥).symm (homOfLE bot_le))

/-- The image of the top subobject under an epimorphism is top. -/
theorem exists_top {X Y : C} (f : X ⟶ Y) [Epi f] :
    (Subobject.«exists» f).obj ⊤ = ⊤ := by
  let F := Subobject.imageFactorisation f ⊤
  haveI : Epi F.F.m := epi_of_epi_fac F.F.fac
  apply (Subobject.isIso_arrow_iff_eq_top _).1
  change IsIso F.F.m
  exact isIso_of_mono_of_epi F.F.m

/-- The original filtration bounds remain valid on the quotient-filtered cokernel.
In particular, this certificate contains no admitted finite-filtration existence proof. -/
theorem finite_cokernel {A B : DecreasingFilteredObject C} (hB : B.IsFinite) (f : A ⟶ B) :
    (DecreasingFilteredObject.Hom.cokernel f).IsFinite := by
  obtain ⟨a, b, ha, hb⟩ := hB
  refine ⟨a, b, ?_, ?_⟩
  · change (Subobject.«exists» (cokernel.π f.hom)).obj (B.filtration.stage a) = ⊤
    rw [ha, exists_top]
  · change (Subobject.«exists» (cokernel.π f.hom)).obj (B.filtration.stage b) = ⊥
    rw [hb, exists_bot]

/-- Finiteness of each raw truncation term, without using any complex-law certificate. -/
theorem truncGE_obj_finite (K : FilteredComplex C) (hK : K.HasFiniteFiltrations) (a n : ℤ) :
    (FilteredComplex.TruncGE.obj K a n).IsFinite := by
  unfold FilteredComplex.TruncGE.obj
  split_ifs with hn hna
  · exact DecreasingFilteredObject.isFinite_zero
  · exact finite_cokernel (hK a) (K.d (a - 1) a)
  · exact hK n

/-- Finiteness for the existing lower-truncation owner, without its deferred `finite` lemma. -/
theorem truncGE_finite (K : FilteredComplex C) (hK : K.HasFiniteFiltrations) (a : ℤ) :
    (FilteredComplex.truncGE K a).HasFiniteFiltrations :=
  fun n ↦ truncGE_obj_finite K hK a n

/-- The homotopy quotient and canonical localization both retain their object representatives. -/
def storedComplex [HasDerivedCategory (GradedObject ℤ C)]
    (h : AssociatedGraded.Inverts C) (X : Plus.Category C h) :
    DecreasingFilteredObject.Finite.CochainComplex C :=
  ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X.obj).as

/-- Passing the stored complex through the two quotients returns the given derived object. -/
@[simp]
theorem storedComplex_quotient_obj [HasDerivedCategory (GradedObject ℤ C)]
    (h : AssociatedGraded.Inverts C) (X : Plus.Category C h) :
    (FiniteDerived.Quotient.functor C).obj
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
        (storedComplex h X)) = X.obj := rfl

/-- The finite lower truncation uses the existing canonical filtered truncation and the
proved quotient bounds. Its cutoff is explicit; no generated boundedness proof is selected. -/
def truncation (K : DecreasingFilteredObject.Finite.CochainComplex C) (a : ℤ) :
    DecreasingFilteredObject.Finite.CochainComplex C :=
  FilteredComplex.Finite.lift
    (FilteredComplex.truncGE ((Finite.CochainComplex.inclusion C).obj K) a)
    (truncGE_finite _ (fun n ↦ (K.X n).property) a)

/-- The strict lower bound is proved from the literal zero terms of the truncation. -/
theorem truncation_strictlyGE (K : DecreasingFilteredObject.Finite.CochainComplex C) (a : ℤ) :
    (truncation K a).IsStrictlyGE a := by
  refine ⟨fun n hn ↦ ?_⟩
  have hlt : n < a := by
    by_contra! h
    exact hn (n - a).toNat (by change a + ((n - a).toNat : ℤ) = n; omega)
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  change 𝟙 (FilteredComplex.TruncGE.obj ((Finite.CochainComplex.inclusion C).obj K) a n) = 0
  unfold FilteredComplex.TruncGE.obj
  rw [dif_pos hlt]
  exact (isZero_zero (DecreasingFilteredObject C)).eq_of_src _ _

/-- A termwise bounded-below presentation at a specified cutoff. Both finiteness and strict
support have actual proofs, so choosing their bounds later consumes no admitted existence. -/
def boundedTruncation (K : DecreasingFilteredObject.Finite.CochainComplex C) (a : ℤ) :
    CochainComplex.Plus (Finite.category C) :=
  ⟨truncation K a, ⟨a, truncation_strictlyGE K a⟩⟩

/-- Choose only from the lower cohomological bound supplied by the input derived object. -/
def cutoff [HasDerivedCategory (GradedObject ℤ C)] (h : AssociatedGraded.Inverts C)
    (X : Plus.Category C h) : ℤ := X.property.choose

/-- The stored complex truncated at the input object's cohomological cutoff. -/
def boundedComplex [HasDerivedCategory (GradedObject ℤ C)] (h : AssociatedGraded.Inverts C)
    (X : Plus.Category C h) : CochainComplex.Plus (Finite.category C) :=
  boundedTruncation (storedComplex h X) (cutoff h X)

/-- The cohomological bound on the associated graded of the stored representative. -/
theorem storedComplex_isGE [HasDerivedCategory (GradedObject ℤ C)]
    (h : AssociatedGraded.Inverts C) (X : Plus.Category C h) :
    ((Finite.AssociatedGraded.cochain C).obj (storedComplex h X)).IsGE (cutoff h X) := by
  let H := (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
    (storedComplex h X)
  letI : DerivedCategory.TStructure.t.IsGE
      ((FiniteDerived.Quotient.functor C ⋙ AssociatedGraded.lift C h).obj H) (cutoff h X) := by
    change DerivedCategory.TStructure.t.IsGE
      ((AssociatedGraded.lift C h).obj
        ((FiniteDerived.Quotient.functor C).obj H)) (cutoff h X)
    dsimp only [H]
    rw [storedComplex_quotient_obj]
    exact X.property.choose_spec
  apply (DerivedCategory.isGE_Q_obj_iff _ _).1
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((AssociatedGraded.facIso C h).app H) _

/-- The projection to finite lower truncation is the existing filtered projection degreewise. -/
def projection (K : DecreasingFilteredObject.Finite.CochainComplex C) (a : ℤ) : K ⟶ truncation K a where
  f n := ObjectProperty.homMk
    ((FilteredComplex.πTruncGE ((Finite.CochainComplex.inclusion C).obj K) a).f n)
  comm' i j hij := by
    apply ObjectProperty.hom_ext
    exact (FilteredComplex.πTruncGE ((Finite.CochainComplex.inclusion C).obj K) a).comm' i j hij

/-- Under the associated-graded lower bound, the specified projection is a filtered
quasi-isomorphism. This law is never used to select an inverse map. -/
theorem projection_quasiIso (K : DecreasingFilteredObject.Finite.CochainComplex C) (a : ℤ)
    (hK : ((Finite.AssociatedGraded.cochain C).obj K).IsGE a) :
    Finite.CochainComplex.quasiIso C (projection K a) := by
  exact FilteredComplex.TruncGE.quasiIso_π
    ((Finite.CochainComplex.inclusion C).obj K) (fun n ↦ (K.X n).property) a hK

/-- The comparison from the input derived object to its bounded truncation. The reverse map
is the formal inverse generator in the canonical localization, not `asIso` of a certificate. -/
def iso [HasDerivedCategory (GradedObject ℤ C)] (h : AssociatedGraded.Inverts C)
    (X : Plus.Category C h) :
    X ≅ (Plus.Quotient.functor C h).obj
      ((HomotopyCategory.Plus.quotient (Finite.category C)).obj (boundedComplex h X)) :=
  ObjectProperty.isoMk (Plus.property C h)
    (Localization.Construction.wIso
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (projection (storedComplex h X) (cutoff h X)))
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (projection_quasiIso _ _ (storedComplex_isGE h X))))

/-- The reverse comparison computes to the formal inverse of the truncation projection. -/
@[simp]
theorem iso_inv_hom [HasDerivedCategory (GradedObject ℤ C)] (h : AssociatedGraded.Inverts C)
    (X : Plus.Category C h) :
    (iso h X).inv.hom =
      Localization.Construction.wInv
        ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
          (projection (storedComplex h X) (cutoff h X)))
        ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
          (projection_quasiIso _ _ (storedComplex_isGE h X))) := rfl

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.Representative
