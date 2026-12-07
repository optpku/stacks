module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.BidegreeShift
public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and total complexes

This file records that totalization in the first direction sends homotopies of bicomplex maps to
homotopies.  The construction is stated for arbitrary compatible complex shapes.  It also gives
the comparison between a cochain complex and the total complex of an outer degree-zero single
complex, and the natural identification of a single outer column with the corresponding
cochain shift after totalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex

noncomputable section

universe v u w₁ w₂ w₁₂

namespace HomologicalComplex₂

namespace Total.Homotopy.First

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
variable [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
variable {A B : HomologicalComplex₂ C c₁ c₂} [A.HasTotal c₁₂] [B.HasTotal c₁₂]

/-- The component family on total complexes induced by a degree `-1` family in the first
direction of a bicomplex. -/
noncomputable def component
    (h : ∀ i j, A.X i ⟶ B.X j) (k l : I₁₂) :
    (A.total c₁₂).X k ⟶ (B.total c₁₂).X l :=
  A.totalDesc fun i j _ ↦
    ComplexShape.ε₁ c₁ c₂ c₁₂ (c₁.prev i, j) •
      ((h i (c₁.prev i)).f j ≫ B.ιTotalOrZero c₁₂ (c₁.prev i) j l)

/-- On a total-complex summand, `component` is the corresponding first-direction
component followed by the target summand inclusion. -/
@[reassoc (attr := simp)]
theorem ι_component
    (h : ∀ i j, A.X i ⟶ B.X j) (i : I₁) (j : I₂) (k l : I₁₂)
    (hij : ComplexShape.π c₁ c₂ c₁₂ (i, j) = k) :
    A.ιTotal c₁₂ i j k hij ≫ component h k l =
      ComplexShape.ε₁ c₁ c₂ c₁₂ (c₁.prev i, j) •
        ((h i (c₁.prev i)).f j ≫ B.ιTotalOrZero c₁₂ (c₁.prev i) j l) := sorry

/-- The totalized component family vanishes outside predecessor total degrees. -/
theorem component_zero
    {f g : A ⟶ B} (h : Homotopy f g) (k l : I₁₂) (hkl : ¬ c₁₂.Rel l k) :
    component (c₁₂ := c₁₂) h.hom k l = 0 := sorry

/-- The totalized component family satisfies the homotopy identity. -/
theorem component_comm
    {f g : A ⟶ B} (h : Homotopy f g) (k : I₁₂) :
    (total.map f c₁₂).f k =
      dNext k (component (c₁₂ := c₁₂) h.hom) +
        prevD k (component (c₁₂ := c₁₂) h.hom) +
          (total.map g c₁₂).f k := sorry

/-- Totalization sends a homotopy in the first direction of a bicomplex to a homotopy of total
complex maps. -/
@[stacks 0G6B]
noncomputable def of {f g : A ⟶ B} (h : Homotopy f g) :
    Homotopy (total.map f c₁₂) (total.map g c₁₂) where
  hom := component (c₁₂ := c₁₂) h.hom
  zero := component_zero h
  comm := component_comm h

/-- Homotopic bicomplex maps induce homotopic maps on total complexes. -/
@[stacks 0G6B]
theorem homotopic {f g : A ⟶ B} (h : Homotopy f g) :
    homotopic C c₁₂ (total.map f c₁₂) (total.map g c₁₂) := sorry

/-- Homotopic bicomplex maps induce equal maps between total complexes in the homotopy
category. -/
@[stacks 0G6B]
theorem map_eq_in_homotopyCategory
    {f g : A ⟶ B} (h : Homotopy f g) :
    (HomotopyCategory.quotient C c₁₂).map (total.map f c₁₂) =
      (HomotopyCategory.quotient C c₁₂).map (total.map g c₁₂) := sorry

/-- Totalization sends an explicit homotopy equivalence of bicomplexes to an explicit homotopy
equivalence of total complexes. -/
noncomputable def equiv (e : HomotopyEquiv A B) :
    HomotopyEquiv (A.total c₁₂) (B.total c₁₂) where
  hom := total.map e.hom c₁₂
  inv := total.map e.inv c₁₂
  homotopyHomInvId :=
    (Homotopy.ofEq (total.map_comp e.hom e.inv c₁₂).symm).trans
      ((of e.homotopyHomInvId).trans
        (Homotopy.ofEq (total.map_id A c₁₂)))
  homotopyInvHomId :=
    (Homotopy.ofEq (total.map_comp e.inv e.hom c₁₂).symm).trans
      ((of e.homotopyInvHomId).trans
        (Homotopy.ofEq (total.map_id B c₁₂)))

/-- The total map of an explicit bicomplex homotopy equivalence belongs to the canonical
homotopy-equivalence morphism property. -/
theorem map_isHomotopyEquivalence (e : HomotopyEquiv A B) :
    homotopyEquivalences C c₁₂ (total.map e.hom c₁₂) := sorry

end General

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]

/-- Under the canonical identification of a self-homotopy with a map to the `(-1)`-shift,
totalization in the first direction agrees with the first-direction total-shift comparison. -/
@[stacks 0G6B]
theorem selfHomotopyToShift
    {f : A ⟶ B} (h : Homotopy f f) :
    CochainComplex.Homotopy.selfEquivShiftHom (total.map f (up ℤ)) (of h) =
      total.map (CochainComplex.Homotopy.selfEquivShiftHom f h) (up ℤ) ≫
        (B.totalShift₁Iso (-1)).hom := sorry

end Shift

end Total.Homotopy.First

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

set_option backward.isDefEq.respectTransparency false in
/-- Projection onto the zero column is natural under a map to a single complex. -/
theorem fromTotalComponent_map
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (n : ℤ) :
    (total.map b (up ℤ)).f n ≫ fromTotalComponent (𝟙 _) n = fromTotalComponent b n := by
  apply total.hom_ext
  intro p q h
  simp only [ιTotal_map_assoc, ι_fromTotalComponent]
  by_cases hp : p = 0
  · subst p
    simp [fromColumn, Category.assoc]
  · simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- The zero-column component family is compatible with the total differential. -/
theorem fromTotalComponent_comm
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M)
    (n n' : ℤ) (hnn' : (up ℤ).Rel n n') :
    fromTotalComponent b n ≫ M.d n n' =
      (A.total (up ℤ)).d n n' ≫ fromTotalComponent b n' := by
  apply total.hom_ext
  intro p q h
  have h₁ : (up ℤ).Rel p (p + 1) := rfl
  have h₂ : (up ℤ).Rel q (q + 1) := rfl
  have hn : p + q = n := h
  have hn' : n + 1 = n' := hnn'
  have h₁' : (p + 1) + q = n' := by omega
  have h₂' : p + (q + 1) = n' := by omega
  simp only [ι_fromTotalComponent_assoc, total_d,
    Preadditive.comp_add, Preadditive.add_comp, ι_D₁_assoc, ι_D₂_assoc]
  rw [A.d₁_eq (up ℤ) h₁ q n' h₁', A.d₂_eq (up ℤ) p h₂ n' h₂']
  simp only [CategoryTheory.Linear.units_smul_comp, Category.assoc,
    ι_fromTotalComponent]
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by omega
    subst q
    have hn'' : n' = n + 1 := by omega
    subst n'
    simpa [fromColumn, Category.assoc] using (fromColumn b).comm n (n + 1)
  · by_cases hp' : p + 1 = 0
    · have hp'' : p = -1 := by omega
      subst p
      have hq : q = n' := by omega
      subst q
      have hb : (A.d (-1) 0).f n' ≫ (fromColumn b).f n' = 0 := by
        have hb := congrArg (fun f => f.f n') (b.comm (-1) 0)
        simpa [fromColumn, Category.assoc] using
          congrArg (fun f => f ≫ (singleObjXSelf (up ℤ) 0 M).hom.f n') hb.symm
      simpa [fromColumn, XXIsoOfEq] using hb.symm
    · simp [hp, hp']

/-- A map from a bicomplex to an outer degree-zero single complex induces a map from the total
complex to the underlying cochain complex. -/
noncomputable def fromTotal
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) :
    A.total (up ℤ) ⟶ M where
  f := fromTotalComponent b
  comm' := fromTotalComponent_comm b

/-- The inverse of the zero-column isomorphism is the previously defined canonical map
    from the total complex. -/
theorem singleZeroTotalIso_inv
    {M : CochainComplex C ℤ}
    [HomologicalComplex₂.HasTotal
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (up ℤ)] :
    (singleZeroTotalIso (M := M)).inv = fromTotal (𝟙 _) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy to the identity on an outer degree-zero single complex makes the induced
single-to-total and total-to-single maps strict inverses on the underlying complex. -/
theorem toTotal_comp_fromTotal
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    {a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A}
    {b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M}
    (h : Homotopy (a ≫ b)
      (𝟙 ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M))) :
    toTotal a ≫ fromTotal b = 𝟙 M := by
  have hab : a ≫ b = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext p
    simpa [dNext, prevD] using h.comm p
  ext n
  simp only [comp_f, toTotal_f, fromTotal, Category.assoc, ι_fromTotalComponent,
    XXIsoOfEq_rfl, XIsoOfEq_rfl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]
  have he : toColumn a ≫ fromColumn b = 𝟙 M := by
    dsimp only [toColumn, fromColumn]
    rw [Category.assoc, ← Category.assoc (a.f 0), ← comp_f, hab]
    simp
  simpa only [comp_f, id_f, dite_true] using congrArg (fun f => f.f n) he

set_option backward.isDefEq.respectTransparency false in
/-- The reverse single-zero comparison followed by the forward comparison is the totalization
of the corresponding bicomplex endomorphism. -/
theorem fromTotal_comp_toTotal
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A)
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) :
    fromTotal b ≫ toTotal a = total.map (b ≫ a) (up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply total.hom_ext
  intro p q h
  simp only [comp_f, fromTotal, Category.assoc, ι_fromTotalComponent_assoc,
    ιTotal_map]
  by_cases hp : p = 0
  · subst p
    have hq : q = n := ZeroColumn.index_eq rfl h
    subst q
    simp only [↓reduceDIte, XXIsoOfEq_rfl, Iso.refl_hom, XIsoOfEq_rfl,
      Category.id_comp, Category.comp_id, toTotal_f]
    have he : fromColumn b ≫ toColumn a = (b ≫ a).f 0 := by
      dsimp only [fromColumn, toColumn]
      simp [Category.assoc]
    simpa only [comp_f, Category.assoc] using
      congrArg (fun f => f.f n ≫ A.ιTotal (up ℤ) 0 n n h) he
  · have hb : (b.f p).f q = 0 :=
      ((eval C (up ℤ) q).map_isZero
        (isZero_single_obj_X (up ℤ) 0 M p hp)).eq_of_tgt _ _
    simp [hp, hb]

/-- An explicit homotopy equivalence from an outer degree-zero single complex induces an
explicit homotopy equivalence from the underlying complex to the total complex. -/
noncomputable def homotopyEquiv
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (e : HomotopyEquiv
      ((CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) A) :
    HomotopyEquiv M (A.total (up ℤ)) where
  hom := toTotal e.hom
  inv := fromTotal e.inv
  homotopyHomInvId :=
    Homotopy.ofEq (toTotal_comp_fromTotal e.homotopyHomInvId)
  homotopyInvHomId :=
    (Homotopy.ofEq (fromTotal_comp_toTotal e.hom e.inv)).trans
      ((Total.Homotopy.First.of e.homotopyInvHomId).trans
        (Homotopy.ofEq (total.map_id A (up ℤ))))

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

/-- Lemma 12.25.5 (general form): a homotopy-equivalence map from an outer degree-zero single
complex induces a homotopy-equivalence map from the underlying complex to the total complex. -/
@[stacks 0FKH]
theorem toTotal_isHomotopyEquivalence
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    {a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A}
    (ha : homotopyEquivalences (CochainComplex C ℤ) (up ℤ) a) :
    homotopyEquivalences C (up ℤ) (toTotal a) := sorry

end ZeroColumn.Single

end HomologicalComplex₂
