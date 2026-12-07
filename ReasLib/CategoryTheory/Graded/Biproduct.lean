module

public import ReasLib.CategoryTheory.Graded.DegreeZero
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded direct sums

This leaf records split binary direct sums whose four structural maps have degree zero.
The same data simultaneously determine binary biproducts in the ambient graded category and in
its degree-zero wide subcategory.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe x w v u

namespace GradedCategory

section

variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C]
variable [GradedCategory R C ι]

/-- Definition 22.25.4: a split binary direct sum in a graded category whose injections and
projections all have degree zero. -/
@[stacks 09P2]
structure IsGradedDirectSum {x y z : C} (i : x ⟶ z) (j : y ⟶ z) (p : z ⟶ x)
    (q : z ⟶ y) :
    Prop where
  /-- The first injection followed by the first projection is the identity. -/
  i_comp_p : i ≫ p = 𝟙 x
  /-- The first injection followed by the second projection vanishes. -/
  i_comp_q : i ≫ q = 0
  /-- The second injection followed by the first projection vanishes. -/
  j_comp_p : j ≫ p = 0
  /-- The second injection followed by the second projection is the identity. -/
  j_comp_q : j ≫ q = 𝟙 y
  /-- The two projection-injection composites sum to the identity. -/
  total : p ≫ i + q ≫ j = 𝟙 z
  /-- The first injection has degree zero. -/
  i_mem_homDegree_zero : i ∈ GradedCategory.homDegree (R := R) (ι := ι) x z 0
  /-- The second injection has degree zero. -/
  j_mem_homDegree_zero : j ∈ GradedCategory.homDegree (R := R) (ι := ι) y z 0
  /-- The first projection has degree zero. -/
  p_mem_homDegree_zero : p ∈ GradedCategory.homDegree (R := R) (ι := ι) z x 0
  /-- The second projection has degree zero. -/
  q_mem_homDegree_zero : q ∈ GradedCategory.homDegree (R := R) (ι := ι) z y 0

namespace IsGradedDirectSum

variable {x y z : C} {i : x ⟶ z} {j : y ⟶ z} {p : z ⟶ x} {q : z ⟶ y}

/-- The degree-zero bicone determined by graded direct-sum data. -/
def degreeZeroBicone (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    BinaryBicone (⟨x⟩ : DegreeZero (R := R) C ι) (⟨y⟩ : DegreeZero (R := R) C ι) where
  pt := ⟨z⟩
  fst := ⟨p, hds.p_mem_homDegree_zero⟩
  snd := ⟨q, hds.q_mem_homDegree_zero⟩
  inl := ⟨i, hds.i_mem_homDegree_zero⟩
  inr := ⟨j, hds.j_mem_homDegree_zero⟩
  inl_fst := by
    apply InducedWideCategory.Hom.ext
    exact hds.i_comp_p
  inl_snd := by
    apply InducedWideCategory.Hom.ext
    exact hds.i_comp_q
  inr_fst := by
    apply InducedWideCategory.Hom.ext
    exact hds.j_comp_p
  inr_snd := by
    apply InducedWideCategory.Hom.ext
    exact hds.j_comp_q

/-- The first projection of the degree-zero bicone is the supplied projection. -/
@[simp]
theorem degreeZeroBicone_fst (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (degreeZeroBicone hds).fst.hom = p := rfl

/-- The second projection of the degree-zero bicone is the supplied projection. -/
@[simp]
theorem degreeZeroBicone_snd (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (degreeZeroBicone hds).snd.hom = q := rfl

/-- The first injection of the degree-zero bicone is the supplied injection. -/
@[simp]
theorem degreeZeroBicone_inl (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (degreeZeroBicone hds).inl.hom = i := rfl

/-- The second injection of the degree-zero bicone is the supplied injection. -/
@[simp]
theorem degreeZeroBicone_inr (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (degreeZeroBicone hds).inr.hom = j := rfl

/-- The product comparison map into the degree-zero bicone of a graded direct sum. -/
def degreeZeroLift (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q)
    (s : BinaryFan (⟨x⟩ : DegreeZero (R := R) C ι)
      (⟨y⟩ : DegreeZero (R := R) C ι)) :
    s.pt ⟶ (⟨z⟩ : DegreeZero (R := R) C ι) :=
  ⟨(s.fst.hom ≫ i : s.pt.obj ⟶ z) + (s.snd.hom ≫ j : s.pt.obj ⟶ z),
    Submodule.add_mem _
      (GradedCategory.comp_mem_homDegree_zero (ι := ι) s.fst.property
        hds.i_mem_homDegree_zero)
      (GradedCategory.comp_mem_homDegree_zero (ι := ι) s.snd.property
        hds.j_mem_homDegree_zero)⟩

/-- The coproduct comparison map out of the degree-zero bicone of a graded direct sum. -/
def degreeZeroDesc (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q)
    (s : BinaryCofan (⟨x⟩ : DegreeZero (R := R) C ι)
      (⟨y⟩ : DegreeZero (R := R) C ι)) :
    (⟨z⟩ : DegreeZero (R := R) C ι) ⟶ s.pt :=
  ⟨(p ≫ s.inl.hom : z ⟶ s.pt.obj) + (q ≫ s.inr.hom : z ⟶ s.pt.obj),
    Submodule.add_mem _
      (GradedCategory.comp_mem_homDegree_zero (ι := ι) hds.p_mem_homDegree_zero
        s.inl.property)
      (GradedCategory.comp_mem_homDegree_zero (ι := ι) hds.q_mem_homDegree_zero
        s.inr.property)⟩

/-- The degree-zero bicone of a graded direct sum is a binary bilimit. -/
def degreeZeroIsBilimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (degreeZeroBicone hds).IsBilimit where
  isLimit :=
    BinaryFan.IsLimit.mk (degreeZeroBicone hds).toCone
      (fun f g => degreeZeroLift hds (BinaryFan.mk f g))
      (fun f g => by
        apply InducedWideCategory.Hom.ext
        dsimp [degreeZeroLift, degreeZeroBicone]
        change (f.hom ≫ i + g.hom ≫ j) ≫ p = f.hom
        rw [Preadditive.add_comp, Category.assoc, Category.assoc,
          hds.i_comp_p, hds.j_comp_p]
        simp)
      (fun f g => by
        apply InducedWideCategory.Hom.ext
        dsimp [degreeZeroLift, degreeZeroBicone]
        change (f.hom ≫ i + g.hom ≫ j) ≫ q = g.hom
        rw [Preadditive.add_comp, Category.assoc, Category.assoc,
          hds.i_comp_q, hds.j_comp_q]
        simp)
      (fun f g m h₁ h₂ => by
        apply InducedWideCategory.Hom.ext
        have h₁' := congrArg (fun k => k.hom) h₁
        have h₂' := congrArg (fun k => k.hom) h₂
        dsimp [degreeZeroBicone] at h₁' h₂' ⊢
        change m.hom ≫ p = f.hom at h₁'
        change m.hom ≫ q = g.hom at h₂'
        change m.hom = f.hom ≫ i + g.hom ≫ j
        have e₁ : m.hom ≫ p ≫ i = f.hom ≫ i := by
          rw [← Category.assoc, h₁']
        have e₂ : m.hom ≫ q ≫ j = g.hom ≫ j := by
          rw [← Category.assoc, h₂']
        calc
          m.hom = m.hom ≫ 𝟙 z := (Category.comp_id _).symm
          _ = m.hom ≫ (p ≫ i + q ≫ j) := by rw [hds.total]
          _ = m.hom ≫ (p ≫ i) + m.hom ≫ (q ≫ j) := by
            exact Preadditive.comp_add _ _ _ m.hom (p ≫ i) (q ≫ j)
          _ = f.hom ≫ i + g.hom ≫ j := by rw [e₁, e₂])
  isColimit :=
    BinaryCofan.IsColimit.mk (degreeZeroBicone hds).toCocone
      (fun f g => degreeZeroDesc hds (BinaryCofan.mk f g))
      (fun f g => by
        apply InducedWideCategory.Hom.ext
        dsimp [degreeZeroDesc, degreeZeroBicone]
        change i ≫ (p ≫ f.hom + q ≫ g.hom) = f.hom
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
          hds.i_comp_p, hds.i_comp_q]
        simp)
      (fun f g => by
        apply InducedWideCategory.Hom.ext
        dsimp [degreeZeroDesc, degreeZeroBicone]
        change j ≫ (p ≫ f.hom + q ≫ g.hom) = g.hom
        rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
          hds.j_comp_p, hds.j_comp_q]
        simp)
      (fun f g m h₁ h₂ => by
        apply InducedWideCategory.Hom.ext
        have h₁' := congrArg (fun k => k.hom) h₁
        have h₂' := congrArg (fun k => k.hom) h₂
        dsimp [degreeZeroBicone] at h₁' h₂' ⊢
        change i ≫ m.hom = f.hom at h₁'
        change j ≫ m.hom = g.hom at h₂'
        change m.hom = p ≫ f.hom + q ≫ g.hom
        calc
          m.hom = 𝟙 z ≫ m.hom := (Category.id_comp _).symm
          _ = (p ≫ i + q ≫ j) ≫ m.hom := by rw [hds.total]
          _ = p ≫ (i ≫ m.hom) + q ≫ (j ≫ m.hom) := by
            rw [Preadditive.add_comp, ← Category.assoc, ← Category.assoc]
          _ = p ≫ f.hom + q ≫ g.hom := by rw [h₁', h₂'])

/-- The degree-zero bicone of a graded direct sum is a limit cone. -/
def degreeZeroIsLimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    IsLimit (degreeZeroBicone hds).toCone :=
  (degreeZeroIsBilimit hds).isLimit

/-- The degree-zero bicone of a graded direct sum is a colimit cocone. -/
def degreeZeroIsColimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    IsColimit (degreeZeroBicone hds).toCocone :=
  (degreeZeroIsBilimit hds).isColimit

/-- A graded direct sum supplies a binary biproduct in the degree-zero category. -/
abbrev hasBinaryBiproductDegreeZero
    (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    HasBinaryBiproduct (⟨x⟩ : DegreeZero (R := R) C ι)
      (⟨y⟩ : DegreeZero (R := R) C ι) :=
  HasBinaryBiproduct.mk
    { bicone := degreeZeroBicone hds
      isBilimit := degreeZeroIsBilimit hds }

/-- The ambient binary bicone determined by graded direct-sum data. -/
def bicone (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) : BinaryBicone x y where
  pt := z
  fst := p
  snd := q
  inl := i
  inr := j
  inl_fst := hds.i_comp_p
  inl_snd := hds.i_comp_q
  inr_fst := hds.j_comp_p
  inr_snd := hds.j_comp_q

/-- The first projection of the ambient bicone is the supplied projection. -/
@[simp]
theorem bicone_fst (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).fst = p := rfl

/-- The second projection of the ambient bicone is the supplied projection. -/
@[simp]
theorem bicone_snd (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).snd = q := rfl

/-- The first injection of the ambient bicone is the supplied injection. -/
@[simp]
theorem bicone_inl (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).inl = i := rfl

/-- The second injection of the ambient bicone is the supplied injection. -/
@[simp]
theorem bicone_inr (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).inr = j := rfl

/-- The ambient bicone of a graded direct sum satisfies the binary-biproduct total identity. -/
theorem bicone_total (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).fst ≫ (bicone hds).inl + (bicone hds).snd ≫ (bicone hds).inr =
      𝟙 (bicone hds).pt := by
        change p ≫ i + q ≫ j = 𝟙 z
        exact hds.total

/-- The ambient bicone of a graded direct sum is a binary bilimit. -/
def isBilimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    (bicone hds).IsBilimit :=
  isBinaryBilimitOfTotal (bicone hds) (bicone_total hds)

/-- The ambient bicone of a graded direct sum is a limit cone. -/
def isLimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    IsLimit (bicone hds).toCone :=
  (isBilimit hds).isLimit

/-- The ambient bicone of a graded direct sum is a colimit cocone. -/
def isColimit (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) :
    IsColimit (bicone hds).toCocone :=
  (isBilimit hds).isColimit

/-- A graded direct sum supplies a binary biproduct in the ambient category. -/
abbrev hasBinaryBiproduct
    (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) : HasBinaryBiproduct x y :=
  HasBinaryBiproduct.mk
    { bicone := bicone hds
      isBilimit := isBilimit hds }

end IsGradedDirectSum

end

end GradedCategory

end CategoryTheory
