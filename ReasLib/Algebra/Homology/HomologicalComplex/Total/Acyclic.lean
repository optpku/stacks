module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.TotalComplexShift
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Acyclic totals with bounded-above columns

Finite-column induction and the degreewise split telescope reduce this result to
exactness of countable coproducts. No bound on the inner complexes is required.
The explicit truncations and telescope live in `FlatTotal` so this construction
also works with localization baselines predating the general comparison API.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex

noncomputable section

universe u v uI vI w

namespace HomologicalComplex₂.FlatTotal

section ZeroColumnMaps
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace ZeroColumn
/-- The zeroth column has the expected total degree. -/
theorem totalDegree (n : ℤ) :
    ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (0, n) = n := Int.zero_add n
/-- Identify the inner degree on the zeroth-column antidiagonal. -/
theorem index_eq {p q n : ℤ} (hp : p = 0)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) : q = n := by
  subst p
  simpa using h
namespace ToTotal

/-- The degree-`n` component of the map to the total complex induced from the zeroth column. -/
noncomputable def component
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.X 0) (n : ℤ) :
    K.X n ⟶ (A.total (up ℤ)).X n :=
  f.f n ≫ A.ιTotal (up ℤ) 0 n n (Int.zero_add n)

set_option backward.isDefEq.respectTransparency false in
/-- The zeroth-column comparison components commute with differentials when they land in
horizontal cycles. -/
theorem comm
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.X 0)
    (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0)
    (n n' : ℤ) (hnn' : (up ℤ).Rel n n') :
    component f n ≫ (A.total (up ℤ)).d n n' =
      K.d n n' ≫ component f n' := by
  dsimp [component]
  simp only [total_d, Preadditive.comp_add, Category.assoc, ι_D₁, ι_D₂]
  rw [A.d₁_eq' (up ℤ) (show (up ℤ).Rel 0 1 from rfl) n n',
    A.d₂_eq (up ℤ) 0 hnn' n' (Int.zero_add n')]
  simp only [show ComplexShape.ε₁ (up ℤ) (up ℤ) (up ℤ) (0, n) = 1 from rfl,
    one_smul]
  change f.f n ≫ ((A.d 0 1).f n ≫ _) +
    f.f n ≫ ((0 : ℤ).negOnePow • ((A.X 0).d n n' ≫ _)) = _
  simp only [Int.negOnePow_zero, one_smul, ← Category.assoc, hf n, zero_comp,
    zero_add]
  exact congrArg (fun k => k ≫ A.ιTotal (up ℤ) 0 n' n' (Int.zero_add n'))
    (f.comm n n')

/-- A map to the zeroth column whose components are horizontal cycles induces a canonical map to
the total complex. -/
@[stacks 0133 "the comparison map from the zeroth column to the total complex"]
noncomputable def map
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.X 0)
    (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0) :
    K ⟶ A.total (up ℤ) where
  f := component f
  comm' := comm f hf

set_option backward.isDefEq.respectTransparency false in
/-- The components of the zeroth-column comparison map are the prescribed maps followed by the
corresponding total-complex inclusions. -/
@[simp]
theorem map_f
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.X 0)
    (hf : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0) (n : ℤ) :
    (map f hf).f n =
      f.f n ≫ A.ιTotal (up ℤ) 0 n n (Int.zero_add n) := by
  rfl

/-- The zeroth-column comparison map is independent of the proof of its cycle condition. -/
theorem proof_irrel
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : K ⟶ A.X 0)
    (hf hf' : ∀ q : ℤ, f.f q ≫ (A.d 0 1).f q = 0) :
    map f hf = map f hf' := by
  rfl

end ToTotal
end ZeroColumn
end ZeroColumnMaps

namespace ZeroColumn.Single

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The degree-zero column map extracted from a map from the outer degree-zero single complex. -/
noncomputable def toColumn
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A) :
    M ⟶ A.X 0 :=
  (singleObjXSelf (up ℤ) 0 M).inv ≫ a.f 0

set_option backward.isDefEq.respectTransparency false in
/-- The column map extracted from an outer single-complex map lands in horizontal cycles. -/
theorem toColumn_comp_d
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A)
    (q : ℤ) :
    (toColumn a).f q ≫ (A.d 0 1).f q = 0 := by
  have ha : toColumn a ≫ A.d 0 1 = 0 := by
    dsimp only [toColumn]
    rw [Category.assoc, a.comm 0 1]
    simp
  exact congrArg (fun f => f.f q) ha

/-- The canonical comparison from a cochain complex to the total complex induced by a map from
its outer degree-zero single complex. -/
noncomputable def toTotal
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A) :
    M ⟶ A.total (up ℤ) :=
  ZeroColumn.ToTotal.map (toColumn a) (toColumn_comp_d a)

/-- The single-zero comparison is the inclusion of the zeroth-column summand in each total
degree. -/
theorem toTotal_f
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A) (n : ℤ) :
    (toTotal a).f n =
      (toColumn a).f n ≫
        A.ιTotal (up ℤ) 0 n n (ZeroColumn.totalDegree n) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The single-zero comparison is natural in the target bicomplex. -/
theorem toTotal_comp
    {M : CochainComplex C ℤ} {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A) (f : A ⟶ B) :
    toTotal (a ≫ f) = toTotal a ≫ total.map f (up ℤ) := by
  ext n
  simp [toTotal_f, toColumn, Category.assoc, ιTotal_map]

/-- The degree-zero column map extracted from a map to the outer degree-zero single complex. -/
noncomputable def fromColumn
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) :
    A.X 0 ⟶ M :=
  b.f 0 ≫ (singleObjXSelf (up ℤ) 0 M).hom

/-- The component of the comparison from a total complex to the complex underlying an outer
degree-zero single complex.  It is supported on the zero column. -/
noncomputable def fromTotalComponent
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ M.X n :=
  A.totalDesc fun p q h ↦
    if hp : p = 0 then
      (HomologicalComplex₂.XXIsoOfEq C (up ℤ) (up ℤ) A hp (rfl : q = q)).hom ≫
        (fromColumn b).f q ≫
          (M.XIsoOfEq
            (Eq.trans (Int.zero_add q).symm
              (Eq.trans (congrArg (fun p : ℤ ↦ p + q) hp).symm h))).hom
    else
      0

/-- Restricting `fromTotalComponent` to one summand exposes its zeroth-column branch. -/
@[reassoc (attr := simp)]
theorem ι_fromTotalComponent
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M)
    (p q n : ℤ) (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) :
    A.ιTotal (up ℤ) p q n h ≫ fromTotalComponent b n =
      if hp : p = 0 then
        (HomologicalComplex₂.XXIsoOfEq C (up ℤ) (up ℤ) A hp (rfl : q = q)).hom ≫
          (fromColumn b).f q ≫
            (M.XIsoOfEq (ZeroColumn.index_eq hp h)).hom
      else
        0 := by
  simp only [fromTotalComponent, ι_totalDesc]

set_option backward.isDefEq.respectTransparency false in
/-- The zero-column summand and its coproduct projection are explicit inverse maps in each
    total degree. -/
noncomputable def singleZeroTotalXIso
    (M : CochainComplex C ℤ)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    (n : ℤ) :
    M.X n ≅ (HomologicalComplex₂.total
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)).X n where
  hom := (toTotal (𝟙 _)).f n
  inv := fromTotalComponent (𝟙 _) n
  hom_inv_id := by
    simp [toTotal_f, toColumn, fromColumn, Category.assoc,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors, ← comp_f]
  inv_hom_id := by
    apply total.hom_ext
    intro p q h
    by_cases hp : p = 0
    · subst p
      have hq : q = n := ZeroColumn.index_eq rfl h
      subst q
      simp only [ι_fromTotalComponent_assoc, ↓reduceDIte, XXIsoOfEq_rfl,
        Iso.refl_hom, XIsoOfEq_rfl, Category.comp_id, Category.id_comp]
      simp only [fromColumn, toTotal_f, toColumn, comp_f, id_f,
        Category.id_comp, Category.assoc]
      rw [← Category.assoc, ← comp_f, Iso.hom_inv_id, id_f, Category.id_comp]
      exact Category.id_comp _
    · exact ((eval C (up ℤ) q).map_isZero
        (isZero_single_obj_X (up ℤ) 0 M p hp)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Totalizing the outer zero-column single complex recovers its column, with the canonical
    inclusion and an explicit coproduct projection as the two morphisms. -/
noncomputable def singleZeroTotalIso
    {M : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)] :
    M ≅ HomologicalComplex₂.total
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (singleZeroTotalXIso M)
    (fun n n' _ => (toTotal (𝟙 _)).comm n n')

/-- The forward zero-column isomorphism is the canonical summand inclusion map. -/
@[simp]
theorem singleZeroTotalIso_hom
    {M : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)] :
    (singleZeroTotalIso (M := M)).hom = toTotal (𝟙 _) := rfl

/-- The inverse zero-column isomorphism is the explicit coproduct projection. -/
@[simp]
theorem singleZeroTotalIso_inv_f
    {M : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)] (n : ℤ) :
    (singleZeroTotalIso (M := M)).inv.f n = fromTotalComponent (𝟙 _) n := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The single-zero total comparison is natural in the underlying column complex. -/
@[reassoc]
theorem singleZeroTotalIso_hom_naturality
    {M N : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj N) (up ℤ)]
    (f : M ⟶ N) :
    f ≫ (singleZeroTotalIso (M := N)).hom =
      (singleZeroTotalIso (M := M)).hom ≫
        total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).map f) (up ℤ) := by
  have he : toColumn ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).map f) =
      f ≫ toColumn (𝟙 ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj N)) := by
    dsimp only [toColumn, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [single_map_f_self]
    simp
  rw [singleZeroTotalIso_hom, singleZeroTotalIso_hom, ← toTotal_comp, Category.id_comp]
  ext n
  simp only [comp_f, toTotal_f, he, Category.assoc]

/-- The inverse single-zero total comparison is natural in the column complex. -/
@[reassoc]
theorem singleZeroTotalIso_inv_naturality
    {M N : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj N) (up ℤ)]
    (f : M ⟶ N) :
    (singleZeroTotalIso (M := M)).inv ≫ f =
      total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).map f) (up ℤ) ≫
        (singleZeroTotalIso (M := N)).inv := by
  rw [← cancel_epi (singleZeroTotalIso (M := M)).hom]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
    ← singleZeroTotalIso_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The total of a single outer column is the correspondingly shifted column complex.

The column at `p` is represented as the first-direction shift by `-p` of the zero column;
the resulting comparison therefore has shift `-p`.  The composition uses the canonical
`totalShift₁Iso`, so the sign convention is inherited from the total-complex implementation.
-/
noncomputable def singleColumnTotalIso
    {M : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    (p : ℤ) :
    HomologicalComplex₂.total
        ((HomologicalComplex₂.shiftFunctor₁ C (-p)).obj
          ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M)) (up ℤ) ≅
      (shiftFunctor (CochainComplex C ℤ) (-p)).obj M :=
  (HomologicalComplex₂.totalShift₁Iso
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (-p)) ≪≫
    (shiftFunctor (CochainComplex C ℤ) (-p)).mapIso
      ((singleZeroTotalIso (M := M)).symm)

/-- The shifted single-column total comparison is natural in the column. -/
@[reassoc]
theorem singleColumnTotalIso_hom_naturality
    {M N : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj N) (up ℤ)]
    (f : M ⟶ N) (p : ℤ) :
    total.map ((shiftFunctor₁ C (-p)).map
        ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).map f)) (up ℤ) ≫
        (singleColumnTotalIso (M := N) p).hom =
      (singleColumnTotalIso (M := M) p).hom ≫
        (shiftFunctor (CochainComplex C ℤ) (-p)).map f := by
  simp only [singleColumnTotalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [totalShift₁Iso_hom_naturality_assoc]
  simp only [← Functor.map_comp, ← singleZeroTotalIso_inv_naturality]

/-- Mathlib's single-column object at `p` is the shift by `-p` of its zero-column object. -/
noncomputable def shiftSingleIso (M : CochainComplex C ℤ) (p : ℤ) :
    (shiftFunctor₁ C (-p)).obj
        ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) ≅
      (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M :=
  ((CochainComplex.singleFunctors (CochainComplex C ℤ)).shiftIso (-p) p 0
    (neg_add_cancel p)).app M

/-- The single/shift comparison is natural on its inverse morphism. -/
@[reassoc]
theorem shiftSingleIso_inv_naturality {M N : CochainComplex C ℤ} (f : M ⟶ N) (p : ℤ) :
    (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f ≫
        (shiftSingleIso N p).inv =
      (shiftSingleIso M p).inv ≫ (shiftFunctor₁ C (-p)).map
        ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).map f) :=
  (((CochainComplex.singleFunctors (CochainComplex C ℤ)).shiftIso (-p) p 0
    (neg_add_cancel p)).inv.naturality f)

/-- Existence of a single-column total transports to the zero column through the explicit
    shift/single comparison. -/
theorem singleZeroHasTotal_of_single (M : CochainComplex C ℤ) (p : ℤ)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ)] :
    HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ) := by
  let S : HomologicalComplex₂ C (up ℤ) (up ℤ) :=
    (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M
  haveI : S.HasTotal (up ℤ) := inferInstance
  haveI : ((shiftFunctor₁ C p).obj S).HasTotal (up ℤ) := inferInstance
  exact hasTotal_of_iso (K := (shiftFunctor₁ C p).obj S)
    (((CochainComplex.singleFunctors (CochainComplex C ℤ)).shiftIso
      p 0 p (add_zero p)).app M) (up ℤ)

/-- The total of Mathlib's single-column complex at `p` is the column shifted by `-p`.
    Total existence for the intermediate zero-column object is transported through Mathlib's
    explicit single/shift isomorphism; no countable coproduct hypothesis is needed. -/
noncomputable def singleAtTotalIso (M : CochainComplex C ℤ) (p : ℤ)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ)] :
    HomologicalComplex₂.total
        ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ) ≅
      (shiftFunctor (CochainComplex C ℤ) (-p)).obj M := by
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ) :=
    singleZeroHasTotal_of_single M p
  exact total.mapIso (shiftSingleIso M p).symm (up ℤ) ≪≫ singleColumnTotalIso (M := M) p

/-- The comparison for the actual single functor is natural in the column morphism. -/
@[reassoc]
theorem singleAtTotalIso_hom_naturality
    {M N : CochainComplex C ℤ} (f : M ⟶ N) (p : ℤ)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj N) (up ℤ)] :
    total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f) (up ℤ) ≫
        (singleAtTotalIso N p).hom =
      (singleAtTotalIso M p).hom ≫ (shiftFunctor (CochainComplex C ℤ) (-p)).map f := by
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ) :=
    singleZeroHasTotal_of_single M p
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj N) (up ℤ) :=
    singleZeroHasTotal_of_single N p
  change total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f)
      (up ℤ) ≫ (total.map (shiftSingleIso N p).inv (up ℤ) ≫
        (singleColumnTotalIso (M := N) p).hom) =
    (total.map (shiftSingleIso M p).inv (up ℤ) ≫
      (singleColumnTotalIso (M := M) p).hom) ≫
        (shiftFunctor (CochainComplex C ℤ) (-p)).map f
  rw [← Category.assoc, ← total.map_comp, shiftSingleIso_inv_naturality,
    total.map_comp, Category.assoc, singleColumnTotalIso_hom_naturality,
    ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A bicomplex supported in the outer column `p` is canonically the single complex on `A.X p`.
    Off that column both morphisms are zero; at `p` they are the standard single-object maps. -/
noncomputable def singleSupportIso (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i ≠ p → IsZero (A.X i)) :
    (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p) ≅ A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => if hi : i = p then
      singleObjXIsoOfEq (up ℤ) p (A.X p) i hi ≪≫ (A.XIsoOfEq hi).symm
    else
      (isZero_single_obj_X (up ℤ) p (A.X p) i hi).iso (hA i hi))
    (fun i j hij => by
      by_cases hi : i = p
      · have hj : j ≠ p := by
          have hrel : i + 1 = j := hij
          omega
        exact (hA j hj).eq_of_tgt _ _
      · exact (isZero_single_obj_X (up ℤ) p (A.X p) i hi).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
/-- At the retained column the support comparison is the usual single-object identification. -/
@[simp]
theorem singleSupportIso_hom_f_self
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i ≠ p → IsZero (A.X i)) :
    (singleSupportIso A p hA).hom.f p = (singleObjXSelf (up ℤ) p (A.X p)).hom := by
  simp [singleSupportIso, HomologicalComplex.Hom.isoOfComponents, singleObjXSelf]

set_option backward.isDefEq.respectTransparency false in
/-- The support comparison identifies the actual column map of a bicomplex morphism. -/
@[reassoc]
theorem singleSupportIso_hom_naturality
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) (p : ℤ)
    (hA : ∀ i : ℤ, i ≠ p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i ≠ p → IsZero (B.X i)) :
    (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map (f.f p) ≫
        (singleSupportIso B p hB).hom =
      (singleSupportIso A p hA).hom ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    simp [singleSupportIso_hom_f_self, Category.assoc, single_map_f_self,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  · exact (isZero_single_obj_X (up ℤ) p (A.X p) i hi).eq_of_src _ _


end ZeroColumn.Single
namespace Total.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (S : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)))
variable [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]

/-- Applying the canonical total maps to a short complex of double complexes.
Only the three totals involved need to exist. -/
noncomputable def obj : CategoryTheory.ShortComplex (CochainComplex C ℤ) :=
  CategoryTheory.ShortComplex.mk (total.map S.f (up ℤ)) (total.map S.g (up ℤ)) (by
    rw [← total.map_comp, S.zero]
    ext n p q h
    simp)

set_option backward.isDefEq.respectTransparency false in
/-- Retractions and sections at each bidegree induce an explicit degreewise splitting of the
short complex of totals. No compatibility of the chosen splittings with differentials is needed.
This is the short-exact-sequence step used in finite-column truncation arguments. -/
noncomputable def degreewiseSplitting
    (σ : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (n : ℤ) : ((obj S).map (eval C (up ℤ) n)).Splitting where
  r := S.X₂.totalDesc fun p q h ↦ (σ p q).r ≫ S.X₁.ιTotal (up ℤ) p q n h
  s := S.X₃.totalDesc fun p q h ↦ (σ p q).s ≫ S.X₂.ιTotal (up ℤ) p q n h
  f_r := by
    change _ = 𝟙 ((S.X₁.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_X₁,
      eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_f, eval_map,
      Category.assoc, ιTotal_map_assoc, ι_totalDesc, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_f, eval_map, Category.assoc,
      Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₁.ιTotal (up ℤ) p q n h) (σ p q).f_r
  s_g := by
    change _ = 𝟙 ((S.X₃.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_g, CategoryTheory.ShortComplex.map_X₃,
      eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_g, eval_map,
      Category.assoc, ι_totalDesc_assoc, ιTotal_map, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_g, eval_map, Category.assoc,
      Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₃.ιTotal (up ℤ) p q n h) (σ p q).s_g
  id := by
    change _ = 𝟙 ((S.X₂.total (up ℤ)).X n)
    dsimp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      CategoryTheory.ShortComplex.map_X₂, eval_map, eval_obj]
    apply total.hom_ext
    intro p q h
    simp only [obj, CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      eval_map, Preadditive.comp_add, Category.assoc,
      ι_totalDesc_assoc, ιTotal_map, ιTotal_map_assoc, ι_totalDesc, Category.comp_id]
    simpa only [CategoryTheory.ShortComplex.map_f, CategoryTheory.ShortComplex.map_g,
      eval_map, Preadditive.add_comp, Category.assoc, Category.id_comp] using
      congrArg (fun k ↦ k ≫ S.X₂.ιTotal (up ℤ) p q n h) (σ p q).id

variable {S}
variable {T : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ))}
variable [T.X₁.HasTotal (up ℤ)] [T.X₂.HasTotal (up ℤ)] [T.X₃.HasTotal (up ℤ)]

/-- The canonical comparison between totalized short complexes induced by a map of rows. -/
noncomputable def map (φ : S ⟶ T) : obj S ⟶ obj T where
  τ₁ := total.map φ.τ₁ (up ℤ)
  τ₂ := total.map φ.τ₂ (up ℤ)
  τ₃ := total.map φ.τ₃ (up ℤ)
  comm₁₂ := by
    change total.map φ.τ₁ (up ℤ) ≫ total.map T.f (up ℤ) =
      total.map S.f (up ℤ) ≫ total.map φ.τ₂ (up ℤ)
    rw [← total.map_comp, ← total.map_comp, φ.comm₁₂]
  comm₂₃ := by
    change total.map φ.τ₂ (up ℤ) ≫ total.map T.g (up ℤ) =
      total.map S.g (up ℤ) ≫ total.map φ.τ₃ (up ℤ)
    rw [← total.map_comp, ← total.map_comp, φ.comm₂₃]

end Total.ShortComplex

namespace Total.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Totalization preserves bidegreewise split short exact sequences.
This applies in particular to the rows of successive brutal column truncations. -/
theorem shortExact
    (S : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)))
    [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]
    (σ : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting) :
    (obj S).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (degreewiseSplitting S σ n).shortExact)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The homological five-lemma step for an induction by finite column truncations.
Unlike a comparison certificate, the hypotheses here are the two short exact rows and the
quasi-isomorphisms of their end terms. -/
theorem quasiIso_middle_of_shortExact
    {R₁ R₂ : CategoryTheory.ShortComplex (CochainComplex C ℤ)} (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact)
    (hf : QuasiIso φ.τ₁) (hg : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  letI := hf
  letI := hg
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :=
    ComposableArrows.mk₄ (hR.δ (n - 1) n (by change n - 1 + 1 = n; omega))
      (homologyMap R.f n) (homologyMap R.g n) (hR.δ n (n + 1) rfl)
  have exact_row (R : CategoryTheory.ShortComplex (CochainComplex C ℤ)) (hR : R.ShortExact) :
      (row R hR).Exact :=
    ComposableArrows.exact_of_δ₀ (hR.homology_exact₁ (n - 1) n _).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀ (hR.homology_exact₂ n).exact_toComposableArrows
        (hR.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows)
  let ψ : row R₁ h₁ ⟶ row R₂ h₂ :=
    ComposableArrows.homMk₄ (homologyMap φ.τ₃ (n - 1)) (homologyMap φ.τ₁ n)
      (homologyMap φ.τ₂ n) (homologyMap φ.τ₃ n) (homologyMap φ.τ₁ (n + 1))
      (HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ (n - 1) n _)
      (by
        change homologyMap R₁.f n ≫ homologyMap φ.τ₂ n =
          homologyMap φ.τ₁ n ≫ homologyMap R₂.f n
        simp only [← homologyMap_comp, φ.comm₁₂])
      (by
        change homologyMap R₁.g n ≫ homologyMap φ.τ₃ n =
          homologyMap φ.τ₂ n ≫ homologyMap R₂.g n
        simp only [← homologyMap_comp, φ.comm₂₃])
      (HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ n (n + 1) rfl)
  exact CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (exact_row R₁ h₁) (exact_row R₂ h₂) ψ
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)
    (by dsimp [ψ]; infer_instance) (by dsimp [ψ]; infer_instance)

/-- The induction step for a map between bidegreewise split short exact rows of double
complexes: if the two end total maps are quasi-isomorphisms, so is the middle total map. -/
theorem quasiIso_middle
    {S T : CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ))}
    [S.X₁.HasTotal (up ℤ)] [S.X₂.HasTotal (up ℤ)] [S.X₃.HasTotal (up ℤ)]
    [T.X₁.HasTotal (up ℤ)] [T.X₂.HasTotal (up ℤ)] [T.X₃.HasTotal (up ℤ)]
    (φ : S ⟶ T)
    (σS : ∀ p q : ℤ,
      ((S.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (σT : ∀ p q : ℤ,
      ((T.map (eval (CochainComplex C ℤ) (up ℤ) p)).map (eval C (up ℤ) q)).Splitting)
    (hf : QuasiIso (total.map φ.τ₁ (up ℤ)))
    (hg : QuasiIso (total.map φ.τ₃ (up ℤ))) :
    QuasiIso (total.map φ.τ₂ (up ℤ)) :=
  quasiIso_middle_of_shortExact (map φ) (shortExact S σS) (shortExact T σT) hf hg

end Total.ShortComplex

namespace Total.ColumnTruncation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A finite interval of outer columns suffices for existence of the total complex. -/
theorem hasTotal_of_bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i)) : A.HasTotal (up ℤ) := by
  classical
  intro n
  let F := A.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n
  let s : Set {ij : ℤ × ℤ | ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ij = n} :=
    {ij | a ≤ ij.1.1 ∧ ij.1.1 ≤ b}
  haveI : Finite s := by
    apply Finite.of_injective (fun i : s ↦
      (⟨i.1.1.1, i.2⟩ : Set.Icc a b))
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hij
    · have hi : i.1.1.1 + i.1.1.2 = n := i.1.2
      have hj : j.1.1.1 + j.1.1.2 = n := j.1.2
      have hp := congrArg Subtype.val hij
      dsimp at hp
      omega
  let G : s → C := fun i ↦ F i.1
  let c : Cofan F := Cofan.mk (∐ G) fun i ↦
    if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0
  refine HasColimit.mk ⟨c, Cofan.IsColimit.mk c
    (fun t ↦ Sigma.desc (f := G) fun i ↦ t.inj i.1) ?_ ?_⟩
  · intro t i
    by_cases hi : i ∈ s
    · change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫
        Sigma.desc (fun j : s ↦ t.inj j.1) = t.inj i
      rw [dif_pos hi, Sigma.ι_desc]
    · have hz : IsZero (F i) := (eval C (up ℤ) i.1.2).map_isZero
        (hA i.1.1 (by
          change ¬ (a ≤ i.1.1 ∧ i.1.1 ≤ b) at hi
          omega))
      exact hz.eq_of_src _ _
  · intro t m hm
    apply Sigma.hom_ext (f := G)
    intro i
    rw [Sigma.ι_desc]
    rcases i with ⟨i, hi⟩
    have hh := hm i
    change (if hi : i ∈ s then Sigma.ι G ⟨i, hi⟩ else 0) ≫ m = t.inj i at hh
    rw [dif_pos hi] at hh
    exact hh

/-- The brutal tail in the outer direction, using Mathlib's canonical truncation. -/
abbrev obj (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  A.stupidTrunc (embeddingUpIntGE p)

theorem index_eq (p i : ℤ) (hi : p ≤ i) :
    (embeddingUpIntGE p).f (Int.toNat (i - p)) = i := by
  rw [embeddingUpIntGE_f]
  omega

/-- The canonical identification at a retained outer degree. -/
noncomputable def activeIso (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : p ≤ i) : (obj A p).X i ≅ A.X i :=
  A.stupidTruncXIso (embeddingUpIntGE p) (index_eq p i hi)

/-- A brutal tail has zero columns below its cutoff. -/
theorem isZero_X (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (p i : ℤ) (hi : i < p) : IsZero ((obj A p).X i) := by
  apply A.isZero_stupidTrunc_X (embeddingUpIntGE p) i
  simpa only [notMem_range_embeddingUpIntGE_iff] using hi

theorem d_active (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    {i j : ℤ} (hi : p ≤ i) (hj : p ≤ j) :
    (activeIso A p i hi).inv ≫ (obj A p).d i j ≫ (activeIso A p j hj).hom =
      A.d i j := by
  change (activeIso A p i hi).inv ≫
    ((A.restriction (embeddingUpIntGE p)).extend (embeddingUpIntGE p)).d i j ≫
      (activeIso A p j hj).hom = A.d i j
  rw [HomologicalComplex.extend_d_eq (K := A.restriction (embeddingUpIntGE p))
    (e := embeddingUpIntGE p) (index_eq p i hi) (index_eq p j hj)]
  rw [HomologicalComplex.restriction_d_eq (K := A) (e := embeddingUpIntGE p)
    (index_eq p i hi) (index_eq p j hj)]
  simp [activeIso, obj, HomologicalComplex.stupidTrunc,
    HomologicalComplex.stupidTruncXIso, HomologicalComplex.restrictionXIso]

/-- The inclusion of a brutal outer tail, identity on retained columns and zero elsewhere. -/
noncomputable def ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ) : obj A p ⟶ A where
  f i := if hi : p ≤ i then (activeIso A p i hi).hom else 0
  comm' i j hij := by
    by_cases hi : p ≤ i
    · have hj : p ≤ j := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_epi (activeIso A p i hi).inv).1
      simpa only [Iso.inv_hom_id_assoc] using (d_active A p hi hj).symm
    · exact (isZero_X A p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Truncation of a double-complex map. -/
abbrev map {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B) (p : ℤ) :=
  HomologicalComplex.stupidTruncMap f (embeddingUpIntGE p)

@[reassoc]
theorem map_active {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p i : ℤ) (hi : p ≤ i) :
    (map f p).f i ≫ (activeIso B p i hi).hom =
      (activeIso A p i hi).hom ≫ f.f i :=
  HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom f (embeddingUpIntGE p)
    (index_eq p i hi)

@[reassoc]
theorem ι_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) : map f p ≫ ι B p = ι A p ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : p ≤ i
  · simpa only [comp_f, ι, dif_pos hi] using map_active f p i hi
  · exact (isZero_X A p i (lt_of_not_ge hi)).eq_of_src _ _

/-- Projection onto the lowest column of a complex which vanishes below `p`. -/
noncomputable def π (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) :
    A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p) :=
  HomologicalComplex.mkHomToSingle (𝟙 (A.X p)) fun i hi ↦
    (hA i (by change i + 1 = p at hi; omega)).eq_of_src _ _

@[reassoc]
theorem π_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)} (f : A ⟶ B)
    (p : ℤ) (hA : ∀ i : ℤ, i < p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p → IsZero (B.X i)) :
    f ≫ π B p hB = π A p hA ≫
      (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map (f.f p) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    simp [π, mkHomToSingle_f, single_map_f_self,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  · exact (isZero_single_obj_X (up ℤ) p (B.X p) i hi).eq_of_tgt _ _

theorem ι_π (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) : ι A (p + 1) ≫ π A p hA = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = p
  · subst i
    exact (isZero_X A (p + 1) p (by omega)).eq_of_src _ _
  · exact (isZero_single_obj_X (up ℤ) p (A.X p) i hi).eq_of_tgt _ _

/-- Removing the lowest column gives a canonical short complex. -/
noncomputable def shortComplex (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) :
    CategoryTheory.ShortComplex (HomologicalComplex₂ C (up ℤ) (up ℤ)) :=
  CategoryTheory.ShortComplex.mk (ι A (p + 1)) (π A p hA) (ι_π A p hA)

/-- The map of lowest-column short complexes induced by a double-complex map. -/
noncomputable def shortComplexMap {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) (hA : ∀ i : ℤ, i < p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p → IsZero (B.X i)) :
    shortComplex A p hA ⟶ shortComplex B p hB where
  τ₁ := map f (p + 1)
  τ₂ := f
  τ₃ := (CochainComplex.singleFunctor (CochainComplex C ℤ) p).map (f.f p)
  comm₁₂ := ι_naturality f (p + 1)
  comm₂₃ := π_naturality f p hA hB

/-- Each outer degree of the lowest-column sequence splits by its canonical term
identifications. These are maps of inner complexes. -/
noncomputable def outerSplitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) (i : ℤ) :
    ((shortComplex A p hA).map (eval (CochainComplex C ℤ) (up ℤ) i)).Splitting := by
  classical
  by_cases hi : i < p
  · refine { r := 0, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    · exact (isZero_X A (p + 1) i (by omega)).eq_of_src _ _
    · exact (isZero_single_obj_X (up ℤ) p (A.X p) i (ne_of_lt hi)).eq_of_src _ _
    · exact (hA i hi).eq_of_src _ _
  by_cases he : i = p
  · subst i
    refine { r := 0, s := (singleObjXSelf (up ℤ) p (A.X p)).hom, f_r := ?_, s_g := ?_, id := ?_ }
    · exact (isZero_X A (p + 1) p (by omega)).eq_of_src _ _
    · change (singleObjXSelf (up ℤ) p (A.X p)).hom ≫ (π A p hA).f p =
        𝟙 (((HomologicalComplex.single (CochainComplex C ℤ) (up ℤ) p).obj (A.X p)).X p)
      simp only [π, mkHomToSingle_f, Category.id_comp]
      exact (singleObjXSelf (up ℤ) p (A.X p)).hom_inv_id
    · change (0 : A.X p ⟶ (obj A (p + 1)).X p) ≫ (ι A (p + 1)).f p +
        (π A p hA).f p ≫ (singleObjXSelf (up ℤ) p (A.X p)).hom = 𝟙 (A.X p)
      simp [π, mkHomToSingle_f]
  have hi : p < i := by omega
  have hip : p + 1 ≤ i := by omega
  refine { r := (activeIso A (p + 1) i hip).inv, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
  · change (ι A (p + 1)).f i ≫ (activeIso A (p + 1) i hip).inv =
      𝟙 ((obj A (p + 1)).X i)
    simp [ι, hip]
  · exact (isZero_single_obj_X (up ℤ) p (A.X p) i (ne_of_gt hi)).eq_of_src _ _
  · change (activeIso A (p + 1) i hip).inv ≫ (ι A (p + 1)).f i +
      (π A p hA).f i ≫ (0 : _ ⟶ A.X i) = 𝟙 (A.X i)
    simp [ι, hip]

/-- The splitting required by totalization is obtained by evaluating the explicit outer
splitting, without choosing a splitting of an exact sequence. -/
noncomputable def splitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p : ℤ)
    (hA : ∀ i : ℤ, i < p → IsZero (A.X i)) (i q : ℤ) :
    (((shortComplex A p hA).map (eval (CochainComplex C ℤ) (up ℤ) i)).map
      (eval C (up ℤ) q)).Splitting :=
  (outerSplitting A p hA i).map (eval C (up ℤ) q)

/-- An upper column bound is preserved by a brutal tail. -/
theorem bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (p a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i)) :
    ∀ i : ℤ, i < p ∨ b < i → IsZero ((obj A p).X i) := by
  intro i hi
  by_cases hip : p ≤ i
  · exact (hA i (Or.inr (hi.resolve_left (not_lt_of_ge hip)))).of_iso
      (activeIso A p i hip)
  · exact isZero_X A p i (lt_of_not_ge hip)

/-- Truncation preserves a columnwise quasi-isomorphism. -/
theorem quasiIso_column {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (p : ℤ) (hf : ∀ i : ℤ, QuasiIso (f.f i)) (i : ℤ) :
    QuasiIso ((map f p).f i) := by
  by_cases hi : p ≤ i
  · letI := hf i
    haveI : QuasiIso ((map f p).f i ≫ (activeIso B p i hi).hom) := by
      rw [map_active]
      infer_instance
    exact quasiIso_of_comp_right _ (activeIso B p i hi).hom
  · haveI := (isZero_X A p i (lt_of_not_ge hi)).isIso
      (isZero_X B p i (lt_of_not_ge hi)) ((map f p).f i)
    infer_instance


end Total.ColumnTruncation

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Total.ColumnTruncation

/-- Inclusion of two brutal tails. On a retained column it is the canonical
identification with the original column, followed by the inverse identification. -/
noncomputable def inclusion (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (a b : ℤ) (hab : b ≤ a) : obj A a ⟶ obj A b where
  f i := if hi : a ≤ i then
    (activeIso A a i hi).hom ≫ (activeIso A b i (hab.trans hi)).inv else 0
  comm' i j hij := by
    by_cases hi : a ≤ i
    · have hj : a ≤ j := by change i + 1 = j at hij; omega
      rw [dif_pos hi, dif_pos hj]
      apply (cancel_epi (activeIso A a i hi).inv).1
      apply (cancel_mono (activeIso A b j (hab.trans hj)).hom).1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id] using
        (d_active A b (hab.trans hi) (hab.trans hj)).trans (d_active A a hi hj).symm
    · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

@[reassoc]
theorem inclusion_ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (a b : ℤ) (hab : b ≤ a) : inclusion A a b hab ≫ ι A b = ι A a := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : a ≤ i
  · simp [inclusion, ι, hi, hab.trans hi]
  · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

@[reassoc]
theorem inclusion_naturality {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A ⟶ B) (a b : ℤ) (hab : b ≤ a) :
    map f a ≫ inclusion B a b hab = inclusion A a b hab ≫ map f b := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : a ≤ i
  · dsimp only [comp_f, inclusion]
    rw [dif_pos hi, dif_pos hi]
    apply (cancel_mono (activeIso B b i (hab.trans hi)).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      map_active_assoc, map_active, Iso.inv_hom_id_assoc]
  · exact (isZero_X A a i (lt_of_not_ge hi)).eq_of_src _ _

end Total.ColumnTruncation

namespace Total.NonpositiveTelescope

/-! The construction works for arbitrary double complexes with countable coproducts.
When the positive outer columns vanish, `window_bounds` makes these tails finite
windows `[-N,0]`. No exactness of countable coproducts or sequential colimits is used. -/

/-- The `N`th tail; for a nonpositive double complex this is the window `[-N,0]`. -/
abbrev window (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :=
  ColumnTruncation.obj A (-(N : ℤ))

theorem window_bounds (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hA : ∀ i : ℤ, 0 < i → IsZero (A.X i)) (N : ℕ) :
    ∀ i : ℤ, i < -(N : ℤ) ∨ 0 < i → IsZero ((window A N).X i) := by
  intro i hi
  by_cases hip : -(N : ℤ) ≤ i
  · exact (hA i (hi.resolve_left (not_lt_of_ge hip))).of_iso
      (ColumnTruncation.activeIso A (-(N : ℤ)) i hip)
  · exact ColumnTruncation.isZero_X A (-(N : ℤ)) i (lt_of_not_ge hip)

/-- Finite-window totals already exist with the finite coproducts of an abelian category. -/
theorem window_hasTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hA : ∀ i : ℤ, 0 < i → IsZero (A.X i)) (N : ℕ) :
    (window A N).HasTotal (up ℤ) :=
  ColumnTruncation.hasTotal_of_bounds _ (-(N : ℤ)) 0 (window_bounds A hA N)

/-- The neighboring window inclusion. -/
noncomputable def step (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    window A N ⟶ window A (N + 1) :=
  ColumnTruncation.inclusion A (-(N : ℤ)) (-((N + 1 : ℕ) : ℤ)) (by omega)

@[reassoc]
theorem step_ι (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    step A N ≫ ColumnTruncation.ι A (-((N + 1 : ℕ) : ℤ)) =
      ColumnTruncation.ι A (-(N : ℤ)) :=
  ColumnTruncation.inclusion_ι _ _ _ _

variable [HasCountableCoproducts C]

/-- All the antidiagonal coproducts are countable. This instance is local to
this construction; finite-window existence itself needs only finite coproducts. -/
local instance hasTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    A.HasTotal (up ℤ) := fun _ ↦ inferInstance

/-- The finite-window total complexes. -/
abbrev windowTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :=
  (window A N).total (up ℤ)

/-- The countable coproduct of the window totals, in cochain complexes. -/
abbrev sum (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : CochainComplex C ℤ :=
  ∐ (windowTotal A)

/-- Coproduct injection of the `N`th window total. -/
noncomputable abbrev inj (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    windowTotal A N ⟶ sum A := Sigma.ι (windowTotal A) N

/-- The degreewise coproduct universal property, inherited from evaluation. -/
noncomputable def sumIsColimit (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    IsColimit (Cofan.mk ((sum A).X n) (fun N ↦ (inj A N).f n)) :=
  isColimitOfHasCoproductOfPreservesColimit (eval C (up ℤ) n) (windowTotal A)

/-- Descend a family of degreewise maps from the window sum. -/
noncomputable def descAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} (f : ∀ N, (windowTotal A N).X n ⟶ Y) : (sum A).X n ⟶ Y :=
  Cofan.IsColimit.desc (sumIsColimit A n) f

@[reassoc (attr := simp)]
theorem inj_descAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} (f : ∀ N, (windowTotal A N).X n ⟶ Y) (N : ℕ) :
    (inj A N).f n ≫ descAt A n f = f N :=
  Cofan.IsColimit.fac (sumIsColimit A n) f N

theorem sum_hom_ext (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ)
    {Y : C} {f g : (sum A).X n ⟶ Y}
    (h : ∀ N, (inj A N).f n ≫ f = (inj A N).f n ≫ g) : f = g := by
  apply (sumIsColimit A n).hom_ext
  intro N
  exact h N.as

/-- Shift to the neighboring window, as a map of complexes. -/
noncomputable def shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : sum A ⟶ sum A :=
  Sigma.desc fun N ↦ total.map (step A N) (up ℤ) ≫ inj A (N + 1)

/-- The first telescope arrow is precisely identity minus shift. -/
noncomputable def delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) : sum A ⟶ sum A :=
  𝟙 _ - shift A

/-- The canonical map from all windows to the original coproduct total. -/
noncomputable def toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    sum A ⟶ A.total (up ℤ) :=
  Sigma.desc fun N ↦ total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ)

@[reassoc (attr := simp)]
theorem inj_shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ shift A = total.map (step A N) (up ℤ) ≫ inj A (N + 1) :=
  Sigma.ι_desc _ _

@[reassoc (attr := simp)]
theorem inj_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ toTotal A = total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ) :=
  Sigma.ι_desc _ _

@[reassoc]
theorem inj_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) :
    inj A N ≫ delta A = inj A N - total.map (step A N) (up ℤ) ≫ inj A (N + 1) := by
  simp [delta, Preadditive.comp_sub]

theorem delta_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    delta A ≫ toTotal A = 0 := by
  apply Sigma.hom_ext
  intro N
  simp only [inj_delta_assoc, Preadditive.sub_comp, inj_toTotal,
    Category.assoc, inj_toTotal, ← total.map_comp, step_ι, sub_self, comp_zero]

/-- The telescope short complex; its exactness is a conclusion, not input data. -/
noncomputable def shortComplex (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    CategoryTheory.ShortComplex (CochainComplex C ℤ) :=
  CategoryTheory.ShortComplex.mk (delta A) (toTotal A) (delta_toTotal A)

/-- The first window containing outer column `p`. Positive columns already occur in
window zero. This convention also gives a telescope for double complexes without bounds. -/
def birth (p : ℤ) : ℕ := (-p).toNat

theorem birth_le_iff (p : ℤ) (N : ℕ) : birth p ≤ N ↔ -(N : ℤ) ≤ p := by
  simp only [birth, Int.toNat_le]
  omega

theorem birth_active (p : ℤ) : -((birth p : ℕ) : ℤ) ≤ p :=
  (birth_le_iff p (birth p)).mp le_rfl

/-- Insert a bidegree into the `N`th summand of the window sum, or zero if it
has not yet appeared. This is the summand formula for all degreewise splitting maps. -/
noncomputable def liftTerm (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) : (A.X p).X q ⟶ (sum A).X n :=
  if hp : -(N : ℤ) ≤ p then
    (ColumnTruncation.activeIso A (-(N : ℤ)) p hp).inv.f q ≫
      (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n
  else 0

/-- Each bidegree is sent to its first window. This section need not commute
with differentials, which is why the splitting is asserted degreewise. -/
noncomputable def sectionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ (sum A).X n :=
  A.totalDesc fun p q h ↦ liftTerm A n p q h (birth p)

/-- Explicit finite-sum retraction of `id - shift` in degree `n`:
on the `(p,q)` term of window `N` it is minus the sum of the same term
in windows `birth p, …, N-1`. -/
noncomputable def retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (sum A).X n ⟶ (sum A).X n :=
  descAt A n fun N ↦ (window A N).totalDesc fun p q h ↦
    ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫
      ∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j

@[reassoc (attr := simp)]
theorem inj_toTotal_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (toTotal A).f n =
      (total.map (ColumnTruncation.ι A (-(N : ℤ))) (up ℤ)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_toTotal A N)

@[reassoc (attr := simp)]
theorem inj_shift_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (shift A).f n =
      (total.map (step A N) (up ℤ)).f n ≫ (inj A (N + 1)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_shift A N)

@[reassoc]
theorem inj_delta_f (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (N : ℕ) (n : ℤ) :
    (inj A N).f n ≫ (delta A).f n = (inj A N).f n -
      (total.map (step A N) (up ℤ)).f n ≫ (inj A (N + 1)).f n := by
  exact congrArg (fun f ↦ f.f n) (inj_delta A N)

@[reassoc]
theorem term_retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) :
    (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n ≫ retractionAt A n =
      ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫
        ∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j := by
  simp only [retractionAt, inj_descAt, ι_totalDesc]

@[reassoc]
theorem term_liftTerm (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) :
    ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q ≫ liftTerm A n p q h N =
      (window A N).ιTotal (up ℤ) p q n h ≫ (inj A N).f n := by
  by_cases hp : -(N : ℤ) ≤ p
  · simp only [liftTerm, dif_pos hp, ColumnTruncation.ι, Category.assoc]
    rw [← comp_f_assoc, Iso.hom_inv_id]
    simp
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

@[reassoc]
theorem liftTerm_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (toTotal A).f n = A.ιTotal (up ℤ) p q n h := by
  simp only [liftTerm, dif_pos hp, Category.assoc, inj_toTotal_f, ιTotal_map]
  simp only [ColumnTruncation.ι, dif_pos hp, ← comp_f_assoc,
    Iso.inv_hom_id, id_f, Category.id_comp]

@[reassoc]
theorem liftTerm_shift (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (shift A).f n = liftTerm A n p q h (N + 1) := by
  have hp' : -((N + 1 : ℕ) : ℤ) ≤ p := by omega
  simp only [liftTerm, dif_pos hp, dif_pos hp', Category.assoc, inj_shift_f,
    ιTotal_map_assoc, step, ColumnTruncation.inclusion]
  simp only [comp_f, Category.assoc]
  rw [← comp_f_assoc, Iso.inv_hom_id]
  simp only [id_f, Category.id_comp]

@[reassoc]
theorem liftTerm_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    liftTerm A n p q h N ≫ (delta A).f n =
      liftTerm A n p q h N - liftTerm A n p q h (N + 1) := by
  simp only [delta, sub_f_apply, id_f, Preadditive.comp_sub,
    Category.comp_id, liftTerm_shift A n p q h N hp]

/-- The finite-sum formula telescopes after composing with the first arrow. -/
theorem sum_liftTerm_delta (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (n p q : ℤ) (h : p + q = n) (N : ℕ) (hp : -(N : ℤ) ≤ p) :
    (∑ j ∈ Finset.Ico (birth p) N, -liftTerm A n p q h j) ≫ (delta A).f n =
      liftTerm A n p q h N - liftTerm A n p q h (birth p) := by
  rw [Preadditive.sum_comp]
  calc
    _ = ∑ j ∈ Finset.Ico (birth p) N,
        (liftTerm A n p q h (j + 1) - liftTerm A n p q h j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Preadditive.neg_comp, liftTerm_delta A n p q h j
        ((birth_le_iff p j).mp (Finset.mem_Ico.mp hj).1)]
      abel
    _ = _ := Finset.sum_Ico_sub _ ((birth_le_iff p N).mpr hp)

/-- The explicit degreewise section is a right inverse of the telescope augmentation. -/
theorem sectionAt_toTotal (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    sectionAt A n ≫ (toTotal A).f n = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  simp only [sectionAt, ι_totalDesc_assoc, liftTerm_toTotal A n p q h _ (birth_active p),
    Category.comp_id]

/-- The explicit finite-sum retraction is a left inverse of `id - shift`. -/
theorem delta_retractionAt (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    (delta A).f n ≫ retractionAt A n = 𝟙 _ := by
  apply sum_hom_ext A n
  intro N
  apply total.hom_ext
  intro p q h
  by_cases hp : -(N : ℤ) ≤ p
  · have hc : ((step A N).f p).f q ≫
        ((ColumnTruncation.ι A (-((N + 1 : ℕ) : ℤ))).f p).f q =
        ((ColumnTruncation.ι A (-(N : ℤ))).f p).f q :=
      congrArg (fun f ↦ (f.f p).f q) (step_ι A N)
    simp only [inj_delta_f_assoc, Preadditive.comp_sub, Preadditive.sub_comp,
      term_retractionAt, Category.assoc, ιTotal_map_assoc,
      term_retractionAt, Category.comp_id]
    rw [← Category.assoc, hc,
      Finset.sum_Ico_succ_top ((birth_le_iff p N).mpr hp), ← Preadditive.comp_sub]
    convert term_liftTerm A n p q h N using 1 <;> congr 1 <;> abel
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

/-- The complementary splitting identity, proved termwise by telescoping finite sums. -/
theorem retractionAt_delta_add_toTotal_sectionAt
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    retractionAt A n ≫ (delta A).f n + (toTotal A).f n ≫ sectionAt A n = 𝟙 _ := by
  apply sum_hom_ext A n
  intro N
  apply total.hom_ext
  intro p q h
  by_cases hp : -(N : ℤ) ≤ p
  · simp only [Preadditive.comp_add, term_retractionAt_assoc, Category.assoc,
      sum_liftTerm_delta A n p q h N hp, inj_toTotal_f_assoc, ιTotal_map_assoc,
      sectionAt, ι_totalDesc, Category.comp_id]
    rw [Preadditive.comp_sub, sub_add_cancel, term_liftTerm]
  · exact ((eval C (up ℤ) q).map_isZero
      (ColumnTruncation.isZero_X A (-(N : ℤ)) p (lt_of_not_ge hp))).eq_of_src _ _

/-- An explicit degreewise splitting, using no choice of exactness or of complements. -/
noncomputable def degreewiseSplitting (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (n : ℤ) :
    ((shortComplex A).map (eval C (up ℤ) n)).Splitting where
  r := retractionAt A n
  s := sectionAt A n
  f_r := delta_retractionAt A n
  s_g := sectionAt_toTotal A n
  id := retractionAt_delta_add_toTotal_sectionAt A n

/-- The telescope is degreewise split short exact. In particular no exactness
of sequential colimits, coproduct exactness, or bound in the inner direction is required. -/
theorem shortExact (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    (shortComplex A).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (degreewiseSplitting A n).shortExact)

end Total.NonpositiveTelescope


namespace Total.Map

/-- The single-column base case: totalizing the map of outer single complexes preserves a
    quasi-isomorphism, with the column at `p` corresponding to cochain shift `-p`. -/
theorem quasiIso_singleColumn
    {M N : CochainComplex C ℤ} (f : M ⟶ N) (p : ℤ) (hf : QuasiIso f)
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj M) (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj N) (up ℤ)] :
    QuasiIso (total.map
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f) (up ℤ)) := by
  letI := hf
  haveI : QuasiIso (total.map
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map f) (up ℤ) ≫
        (ZeroColumn.Single.singleAtTotalIso N p).hom) := by
    rw [ZeroColumn.Single.singleAtTotalIso_hom_naturality]
    infer_instance
  exact quasiIso_of_comp_right _ (ZeroColumn.Single.singleAtTotalIso N p).hom

/-- The columnwise total comparison when the source and target are supported in the same
    single outer column. Only the quasi-isomorphism on that column is required. -/
theorem quasiIso_of_singleColumnSupport
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (f : A ⟶ B) (p : ℤ)
    (hA : ∀ i : ℤ, i ≠ p → IsZero (A.X i))
    (hB : ∀ i : ℤ, i ≠ p → IsZero (B.X i)) (hf : QuasiIso (f.f p)) :
    QuasiIso (total.map f (up ℤ)) := by
  let eA := ZeroColumn.Single.singleSupportIso A p hA
  let eB := ZeroColumn.Single.singleSupportIso B p hB
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p)) (up ℤ) :=
    hasTotal_of_iso eA.symm (up ℤ)
  letI : HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (B.X p)) (up ℤ) :=
    hasTotal_of_iso eB.symm (up ℤ)
  haveI := quasiIso_singleColumn (f.f p) p hf
  have he : total.map ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).map
      (f.f p)) (up ℤ) ≫ (total.mapIso eB (up ℤ)).hom =
      (total.mapIso eA (up ℤ)).hom ≫ total.map f (up ℤ) := by
    simp only [total.mapIso_hom, ← total.map_comp]
    exact congrArg (fun k => total.map k (up ℤ))
      (ZeroColumn.Single.singleSupportIso_hom_naturality f p hA hB)
  haveI : QuasiIso ((total.mapIso eA (up ℤ)).hom ≫ total.map f (up ℤ)) := by
    rw [← he]
    infer_instance
  exact quasiIso_of_comp_left (total.mapIso eA (up ℤ)).hom (total.map f (up ℤ))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite-column induction, with width `n` and arbitrary integer lower endpoint.
The induction removes the lowest column and applies the homological five lemma to the
canonical, degreewise split lowest-column sequences. -/
theorem quasiIso_of_columnInterval
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (p : ℤ) (n : ℕ)
    (hA : ∀ i : ℤ, i < p ∨ p + n < i → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < p ∨ p + n < i → IsZero (B.X i))
    (f : A ⟶ B) (hf : ∀ i : ℤ, QuasiIso (f.f i)) :
    QuasiIso (total.map f (up ℤ)) := by
  induction n generalizing A B p with
  | zero =>
      exact quasiIso_of_singleColumnSupport f p
        (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hB i (by omega)) (hf p)
  | succ n ih =>
      let hA₀ : ∀ i : ℤ, i < p → IsZero (A.X i) := fun i hi ↦ hA i (Or.inl hi)
      let hB₀ : ∀ i : ℤ, i < p → IsZero (B.X i) := fun i hi ↦ hB i (Or.inl hi)
      have htA : ∀ i : ℤ, i < p + 1 ∨ (p + 1) + n < i →
          IsZero ((ColumnTruncation.obj A (p + 1)).X i) := by
        intro i hi
        exact ColumnTruncation.bounds A (p + 1) p (p + ((n + 1 : ℕ) : ℤ)) hA i (by
          push_cast at *
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega))
      have htB : ∀ i : ℤ, i < p + 1 ∨ (p + 1) + n < i →
          IsZero ((ColumnTruncation.obj B (p + 1)).X i) := by
        intro i hi
        exact ColumnTruncation.bounds B (p + 1) p (p + ((n + 1 : ℕ) : ℤ)) hB i (by
          push_cast at *
          rcases hi with hi | hi
          · exact Or.inl hi
          · exact Or.inr (by omega))
      letI := ColumnTruncation.hasTotal_of_bounds (ColumnTruncation.obj A (p + 1))
        (p + 1) ((p + 1) + n) htA
      letI := ColumnTruncation.hasTotal_of_bounds (ColumnTruncation.obj B (p + 1))
        (p + 1) ((p + 1) + n) htB
      letI : HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj
          (A.X p)) (up ℤ) :=
        ColumnTruncation.hasTotal_of_bounds _ p p fun i hi ↦
          isZero_single_obj_X (up ℤ) p (A.X p) i (by omega)
      letI : HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj
          (B.X p)) (up ℤ) :=
        ColumnTruncation.hasTotal_of_bounds _ p p fun i hi ↦
          isZero_single_obj_X (up ℤ) p (B.X p) i (by omega)
      letI : (ColumnTruncation.shortComplex A p hA₀).X₁.HasTotal (up ℤ) :=
        show (ColumnTruncation.obj A (p + 1)).HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₁.HasTotal (up ℤ) :=
        show (ColumnTruncation.obj B (p + 1)).HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex A p hA₀).X₂.HasTotal (up ℤ) :=
        show A.HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₂.HasTotal (up ℤ) :=
        show B.HasTotal (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex A p hA₀).X₃.HasTotal (up ℤ) :=
        show HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p))
          (up ℤ) from inferInstance
      letI : (ColumnTruncation.shortComplex B p hB₀).X₃.HasTotal (up ℤ) :=
        show HasTotal ((CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (B.X p))
          (up ℤ) from inferInstance
      exact Total.ShortComplex.quasiIso_middle
        (ColumnTruncation.shortComplexMap f p hA₀ hB₀)
        (ColumnTruncation.splitting A p hA₀) (ColumnTruncation.splitting B p hB₀)
        (ih (p + 1) htA htB (ColumnTruncation.map f (p + 1))
          (ColumnTruncation.quasiIso_column f (p + 1) hf))
        (quasiIso_singleColumn (f.f p) p (hf p))

/-- The finite-column criterion, allowing an empty or reversed interval of bounds. -/
theorem quasiIso_of_columnBounds
    {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)] (a b : ℤ)
    (hA : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < a ∨ b < i → IsZero (B.X i))
    (f : A ⟶ B) (hf : ∀ i : ℤ, QuasiIso (f.f i)) :
    QuasiIso (total.map f (up ℤ)) :=
  quasiIso_of_columnInterval a (Int.toNat (b - a))
    (fun i hi ↦ hA i (by omega)) (fun i hi ↦ hB i (by omega)) f hf


end Total.Map
namespace ExactColimits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable {ι : Type w} {c : ComplexShape ι}

/-- Exact colimits preserve acyclicity of homological complexes. -/
@[stacks 06YR "acyclic exact colimits"]
theorem colimit_of_exact (F : I ⥤ HomologicalComplex C c)
    (hF : ∀ i, (F.obj i).Acyclic) :
    (colimit F).Acyclic := by
  intro n
  let D : I ⥤ ShortComplex C := F ⋙ HomologicalComplex.shortComplexFunctor C c n
  let S : ShortComplex (I ⥤ C) :=
    (ShortComplex.functorEquivalence I C).inverse.obj D
  have hS : S.Exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro i
    have hzero : IsZero ((F.obj i).homology n) :=
      (HomologicalComplex.exactAt_iff_isZero_homology (F.obj i) n).1 (hF i n)
    have e := (ShortComplex.homologyFunctorIso ((evaluation I C).obj i)).app S
    exact IsZero.of_iso hzero e.symm
  let c₁ : Cocone S.X₁ :=
    (HomologicalComplex.eval C c (c.prev n)).mapCocone (colimit.cocone F)
  let c₂ : Cocone S.X₂ :=
    (HomologicalComplex.eval C c n).mapCocone (colimit.cocone F)
  let c₃ : Cocone S.X₃ :=
    (HomologicalComplex.eval C c (c.next n)).mapCocone (colimit.cocone F)
  have hc₁ : IsColimit c₁ := isColimitOfPreserves _ (colimit.isColimit F)
  have hc₂ : IsColimit c₂ := isColimitOfPreserves _ (colimit.isColimit F)
  have hc₃ : IsColimit c₃ := isColimitOfPreserves _ (colimit.isColimit F)
  let T := Limits.colim.mapShortComplex S hc₁ c₂ c₃
    ((colimit F).sc n).f ((colimit F).sc n).g
    (fun i ↦ by
      change _ ≫ (colimit F).d (c.prev n) n = _ ≫ _
      exact (colimit.ι F i).comm _ _)
    (fun i ↦ by
      change _ ≫ (colimit F).d n (c.next n) = _ ≫ _
      exact (colimit.ι F i).comm _ _)
  have hT : T.Exact :=
    Limits.colim.exact_mapShortComplex hS hc₁ hc₂ hc₃
      ((colimit F).sc n).f ((colimit F).sc n).g
      (fun i ↦ by
        change _ ≫ (colimit F).d (c.prev n) n = _ ≫ _
        exact (colimit.ι F i).comm _ _)
      (fun i ↦ by
        change _ ≫ (colimit F).d n (c.next n) = _ ≫ _
        exact (colimit.ι F i).comm _ _)
  apply ShortComplex.exact_of_iso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
      simp [T, c₁, c₂, c₃, S, D]) (by
      simp [T, c₁, c₂, c₃, S, D])) hT

end

section Coproduct

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {α : Type uI} {ι : Type w} {c : ComplexShape ι}

/-- Exact coproducts preserve acyclicity, including for unbounded complexes. -/
theorem coproduct_of_exact
    [HasCoproductsOfShape α C] [HasExactColimitsOfShape (Discrete α) C]
    (K : α → HomologicalComplex C c) (hK : ∀ a, (K a).Acyclic) :
    (∐ K).Acyclic := by
  exact colimit_of_exact (Discrete.functor K) (fun a ↦ hK a.as)

end Coproduct

end ExactColimits

end HomologicalComplex₂.FlatTotal

namespace HomologicalComplex₂.Total

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A quasi-isomorphic zero endomorphism forces every homology object to vanish. -/
theorem acyclic_of_quasiIso_zero (K : CochainComplex C ℤ)
    [QuasiIso (0 : K ⟶ K)] : K.Acyclic := by
  intro n
  apply (exactAt_iff_isZero_homology K n).mpr
  have h := (quasiIsoAt_iff_isIso_homologyMap (0 : K ⟶ K) n).mp inferInstance
  rw [homologyMap_zero] at h
  letI := h
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : K.homology n ⟶ K.homology n),
    zero_comp]

/-- An acyclic complex makes its zero endomorphism a quasi-isomorphism. -/
theorem quasiIso_zero_of_acyclic (K : CochainComplex C ℤ) (hK : K.Acyclic) :
    QuasiIso (0 : K ⟶ K) := by
  rw [quasiIso_iff]
  intro n
  exact (quasiIsoAt_iff_exactAt _ n (hK n)).mpr (hK n)

/-- An exact-column double complex supported in a finite column interval has acyclic total. -/
theorem acyclic_of_columnBounds
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) [A.HasTotal (up ℤ)]
    (a b : ℤ) (hbound : ∀ i : ℤ, i < a ∨ b < i → IsZero (A.X i))
    (hcol : ∀ i : ℤ, (A.X i).Acyclic) : (A.total (up ℤ)).Acyclic := by
  haveI : QuasiIso (total.map (0 : A ⟶ A) (up ℤ)) :=
    FlatTotal.Total.Map.quasiIso_of_columnBounds a b hbound hbound _
      (fun i ↦ quasiIso_zero_of_acyclic (A.X i) (hcol i))
  have hz : total.map (0 : A ⟶ A) (up ℤ) = 0 := by
    ext n p q h
    simp
  rw [hz] at this
  exact acyclic_of_quasiIso_zero (A.total (up ℤ))

variable [HasCountableCoproducts C] [CountableAB4 C]

/-- Exact columns supported in nonpositive outer degrees have acyclic direct-sum total.
The telescope is degreewise split; exact countable coproducts make its two window sums acyclic. -/
theorem acyclic_of_columns_nonpositive
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hbound : ∀ i : ℤ, 0 < i → IsZero (A.X i))
    (hcol : ∀ i : ℤ, (A.X i).Acyclic) : (A.total (up ℤ)).Acyclic := by
  have hw (N : ℕ) : (FlatTotal.Total.NonpositiveTelescope.windowTotal A N).Acyclic := by
    apply acyclic_of_columnBounds _ (-(N : ℤ)) 0
      (FlatTotal.Total.NonpositiveTelescope.window_bounds A hbound N)
    intro i
    by_cases hi : -(N : ℤ) ≤ i
    · intro n
      exact (hcol i n).of_iso (FlatTotal.Total.ColumnTruncation.activeIso A (-(N : ℤ)) i hi).symm
    · exact acyclic_of_isZero _ (FlatTotal.Total.ColumnTruncation.isZero_X A (-(N : ℤ)) i (lt_of_not_ge hi))
  have hs : (FlatTotal.Total.NonpositiveTelescope.sum A).Acyclic :=
    FlatTotal.ExactColimits.coproduct_of_exact _ hw
  intro n
  apply (exactAt_iff_isZero_homology _ n).mpr
  exact ((FlatTotal.Total.NonpositiveTelescope.shortExact A).homology_exact₃ n (n + 1) rfl).isZero_of_both_isZero
    ((hs n).isZero_homology) ((hs (n + 1)).isZero_homology)

/-- A bounded-above family of exact columns has acyclic direct-sum total.
The inner direction can be unbounded on both sides. -/
theorem acyclic_of_columns_boundedAbove
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ)) (b : ℤ)
    (hbound : ∀ i : ℤ, b < i → IsZero (A.X i))
    (hcol : ∀ i : ℤ, (A.X i).Acyclic) : (A.total (up ℤ)).Acyclic := by
  let B := (shiftFunctor₁ C b).obj A
  have hb : (B.total (up ℤ)).Acyclic :=
    acyclic_of_columns_nonpositive B
      (fun i hi ↦ hbound (i + b) (by omega)) (fun i ↦ hcol (i + b))
  have hshift : ((A.total (up ℤ))⟦b⟧).Acyclic :=
    fun n ↦ (hb n).of_iso (A.totalShift₁Iso b)
  haveI : QuasiIso ((0 : A.total (up ℤ) ⟶ A.total (up ℤ))⟦b⟧') := by
    simpa using quasiIso_zero_of_acyclic _ hshift
  haveI : QuasiIso (0 : A.total (up ℤ) ⟶ A.total (up ℤ)) :=
    (CochainComplex.quasiIso_shift_iff _ b).mp inferInstance
  exact acyclic_of_quasiIso_zero _

end HomologicalComplex₂.Total

namespace HomologicalComplex₂.FlatTotal.Total.Colimits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableCoproducts C]
variable {J : Type uI} [Category.{vI} J] [HasColimitsOfShape J C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Direct-sum totalization preserves colimits. The mediating map is obtained by first
using the colimit at each bidegree, then the antidiagonal coproduct universal property. -/
noncomputable def isColimit (D : J ⥤ HomologicalComplex₂ C (up ℤ) (up ℤ))
    (s : Cocone D) (hs : IsColimit s) :
    IsColimit ((totalFunctor C (up ℤ) (up ℤ) (up ℤ)).mapCocone s) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  let H (p q : ℤ) := isColimitOfPreserves
    (eval (CochainComplex C ℤ) (up ℤ) p ⋙ eval C (up ℤ) q) hs
  let T (t : Cocone (D ⋙ totalFunctor C (up ℤ) (up ℤ) (up ℤ) ⋙ eval C (up ℤ) n))
      (p q : ℤ) (h : p + q = n) :
      Cocone (D ⋙ eval (CochainComplex C ℤ) (up ℤ) p ⋙ eval C (up ℤ) q) :=
    { pt := t.pt
      ι :=
        { app j := (D.obj j).ιTotal (up ℤ) p q n h ≫ t.ι.app j
          naturality i j f := by
            have ht := t.ι.naturality f
            change (total.map (D.map f) (up ℤ)).f n ≫ t.ι.app j =
              t.ι.app i ≫ 𝟙 _ at ht
            change ((D.map f).f p).f q ≫ (D.obj j).ιTotal (up ℤ) p q n h ≫ t.ι.app j =
              ((D.obj i).ιTotal (up ℤ) p q n h ≫ t.ι.app i) ≫ 𝟙 _
            simp only [Category.comp_id] at ht ⊢
            rw [← ιTotal_map_assoc, ht] } }
  refine ⟨fun t ↦ s.pt.totalDesc (fun p q h ↦ (H p q).desc (T t p q h)), ?_, ?_⟩
  · intro t j
    apply total.hom_ext
    intro p q h
    change (D.obj j).ιTotal (up ℤ) p q n h ≫
      (total.map (s.ι.app j) (up ℤ)).f n ≫ _ = _
    rw [ιTotal_map_assoc]
    change ((s.ι.app j).f p).f q ≫ (s.pt.ιTotal (up ℤ) p q n h ≫
      s.pt.totalDesc (fun p q h ↦ (H p q).desc (T t p q h))) = _
    rw [ι_totalDesc]
    exact (H p q).fac (T t p q h) j
  · intro t m hm
    apply total.hom_ext
    intro p q h
    rw [ι_totalDesc]
    apply (H p q).hom_ext
    intro j
    change ((s.ι.app j).f p).f q ≫ (s.pt.ιTotal (up ℤ) p q n h ≫ m) =
      ((s.ι.app j).f p).f q ≫ (H p q).desc (T t p q h)
    have hh : ((s.ι.app j).f p).f q ≫ (H p q).desc (T t p q h) =
        (D.obj j).ιTotal (up ℤ) p q n h ≫ t.ι.app j :=
      (H p q).fac (T t p q h) j
    rw [hh]
    change ((s.ι.app j).f p).f q ≫ s.pt.ιTotal (up ℤ) p q n h ≫ m =
      (D.obj j).ιTotal (up ℤ) p q n h ≫ t.ι.app j
    calc
      _ = (D.obj j).ιTotal (up ℤ) p q n h ≫
          (total.map (s.ι.app j) (up ℤ)).f n ≫ m := by
        simpa only [Category.assoc] using congrArg (fun a ↦ a ≫ m)
          (ιTotal_map (D.obj j) s.pt (s.ι.app j) (up ℤ) p q n h).symm
      _ = _ := congrArg (fun a ↦ (D.obj j).ιTotal (up ℤ) p q n h ≫ a) (hm j)

/-- Preservation is attached to Mathlib's original total functor. -/
theorem preservesColimits :
    PreservesColimitsOfShape J (totalFunctor C (up ℤ) (up ℤ) (up ℤ)) :=
  ⟨fun {D} ↦ ⟨fun hs ↦ ⟨isColimit D _ hs⟩⟩⟩

end HomologicalComplex₂.FlatTotal.Total.Colimits

namespace HomologicalComplex₂.FlatTotal.ZeroColumn

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- When the outer differential vanishes, the bicomplex is the coproduct of its single columns. -/
noncomputable def columnCofan (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hd : ∀ p q, A.d p q = 0) :
    Cofan (fun p : ℤ ↦ (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p)) :=
  Cofan.mk A fun p ↦ mkHomFromSingle (𝟙 (A.X p)) (by intro q _; simp [hd])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The column coproduct universal property uses the inverse of the standard single-object
identification in the retained degree; all other components have zero source. -/
noncomputable def columnCofanIsColimit (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hd : ∀ p q, A.d p q = 0) : IsColimit (columnCofan A hd) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  refine ⟨fun t ↦ (singleObjXSelf (up ℤ) n (A.X n)).inv ≫ t.ι.app ⟨n⟩, ?_, ?_⟩
  · intro t j
    obtain ⟨p⟩ := j
    by_cases hp : p = n
    · subst p
      change (mkHomFromSingle (𝟙 (A.X n)) (by intro q _; simp [hd])).f n ≫ _ = _
      simp only [mkHomFromSingle_f, Category.comp_id, Iso.hom_inv_id_assoc]
    · exact (isZero_single_obj_X (up ℤ) p (A.X p) n (Ne.symm hp)).eq_of_src _ _
  · intro t m hm
    have hh := hm ⟨n⟩
    change (mkHomFromSingle (𝟙 (A.X n)) (by intro q _; simp [hd])).f n ≫ m = t.ι.app ⟨n⟩ at hh
    rw [mkHomFromSingle_f, Category.comp_id] at hh
    rw [← hh, Iso.inv_hom_id_assoc]

end HomologicalComplex₂.FlatTotal.ZeroColumn

namespace HomologicalComplex₂.Total

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasCountableCoproducts C] [CountableAB4 C]

/-- A double complex with zero outer differential and acyclic columns has acyclic total.
No boundedness hypothesis is needed: it is the exact coproduct of the shifted columns. -/
theorem acyclic_of_zero_outer_differential
    (A : HomologicalComplex₂ C (up ℤ) (up ℤ))
    (hd : ∀ p q, A.d p q = 0) (hcol : ∀ p, (A.X p).Acyclic) :
    (A.total (up ℤ)).Acyclic := by
  let D := Discrete.functor fun p : ℤ ↦
    (CochainComplex.singleFunctor (CochainComplex C ℤ) p).obj (A.X p)
  let T := totalFunctor C (up ℤ) (up ℤ) (up ℤ)
  have hD (p : Discrete ℤ) : ((D ⋙ T).obj p).Acyclic := by
    haveI := quasiIso_zero_of_acyclic (A.X p.as) (hcol p.as)
    haveI : QuasiIso (0 : (A.X p.as)⟦-p.as⟧ ⟶ (A.X p.as)⟦-p.as⟧) := by
      simpa using inferInstanceAs (QuasiIso ((0 : A.X p.as ⟶ A.X p.as)⟦-p.as⟧'))
    have hh := acyclic_of_quasiIso_zero ((A.X p.as)⟦-p.as⟧)
    intro n
    exact (hh n).of_iso (FlatTotal.ZeroColumn.Single.singleAtTotalIso (A.X p.as) p.as).symm
  have h := FlatTotal.ExactColimits.colimit_of_exact (D ⋙ T) hD
  let hs := FlatTotal.Total.Colimits.isColimit D
    (FlatTotal.ZeroColumn.columnCofan A hd) (FlatTotal.ZeroColumn.columnCofanIsColimit A hd)
  intro n
  exact (h n).of_iso (hs.coconePointUniqueUpToIso (colimit.isColimit (D ⋙ T))).symm

end HomologicalComplex₂.Total
