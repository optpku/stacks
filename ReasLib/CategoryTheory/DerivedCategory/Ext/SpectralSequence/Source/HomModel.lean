module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Precomposition
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# The Hom filtration for source Ext

The filtration on `Hom(M, I)` consists of cochains vanishing on `F⁻ᵖ⁺¹M`.
Thus it is the image of `Hom(M/F⁻ᵖ⁺¹M, I)`, with exactly the sign and shift
of Stacks 0G1Z. No injective replacement or spectral sequence is selected here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CochainComplex CochainComplex.HomComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace CategoryTheory.DerivedCategory.Ext.Source.HomModel

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Degree-`n` cochains annihilating `F⁻ᵖ⁺¹M`. -/
def annihilator (M : FilteredComplex A) (I : CochainComplex A ℤ) (n p : ℤ) :
    AddSubgroup (Cochain M.underlying I n) :=
  (homComplexPrecompAddMonoidHom (I := I) (M.stageInclusion (-p + 1)) n).ker

/-- The concrete inclusion of the annihilator subgroup. -/
def annihilatorι (M : FilteredComplex A) (I : CochainComplex A ℤ) (n p : ℤ) :
    AddCommGrpCat.of (annihilator M I n p) ⟶ (CochainComplex.HomComplex M.underlying I).X n :=
  AddCommGrpCat.ofHom (annihilator M I n p).subtype

instance annihilatorι_mono (M : FilteredComplex A) (I : CochainComplex A ℤ) (n p : ℤ) :
    Mono (annihilatorι M I n p) :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective

/-- The annihilator filtration is decreasing. -/
theorem annihilator_antitone (M : FilteredComplex A) (I : CochainComplex A ℤ) (n : ℤ)
    {p q : ℤ} (hpq : p ≤ q) : annihilator M I n q ≤ annihilator M I n p := by
  intro z hz
  change (Cochain.ofHom (M.stageInclusion (-q + 1))).comp z (zero_add n) = 0 at hz
  change (Cochain.ofHom (M.stageInclusion (-p + 1))).comp z (zero_add n) = 0
  ext i j hij
  have hz' := Cochain.congr_v hz i j hij
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v] at hz' ⊢
  have h := congrArg (fun f => f.f i)
    (M.stageComparison_comp_stageInclusion (by omega : -q + 1 ≤ -p + 1))
  rw [← h, HomologicalComplex.comp_f, Category.assoc, hz', comp_zero]

/-- The decreasing filtration on each term of the actual Hom complex. -/
def filtration (M : FilteredComplex A) (I : CochainComplex A ℤ) (n : ℤ) :
    DecreasingFiltration ((CochainComplex.HomComplex M.underlying I).X n) where
  toFun p := Subobject.mk (annihilatorι M I n p)
  monotone' := by
    intro p q hpq
    exact Subobject.mk_le_mk_of_comm
      (AddCommGrpCat.ofHom (AddSubgroup.inclusion (annihilator_antitone M I n hpq))) rfl

/-- The Hom differential preserves the annihilator subgroups. -/
theorem differential_mem (M : FilteredComplex A) (I : CochainComplex A ℤ)
    (i j p : ℤ) (z : Cochain M.underlying I i) (hz : z ∈ annihilator M I i p) :
    (CochainComplex.HomComplex M.underlying I).d i j z ∈ annihilator M I j p := by
  change (homComplexPrecompAddMonoidHom (I := I) (M.stageInclusion (-p + 1)) j)
    ((CochainComplex.HomComplex M.underlying I).d i j z) = 0
  change (homComplexPrecompAddMonoidHom (I := I) (M.stageInclusion (-p + 1)) i) z = 0 at hz
  have h := ConcreteCategory.congr_hom
    ((homComplexPrecomp (I := I) (M.stageInclusion (-p + 1))).comm i j) z
  change (CochainComplex.HomComplex (M.stage (-p + 1)) I).d i j
      ((homComplexPrecompAddMonoidHom (I := I) (M.stageInclusion (-p + 1)) i) z) =
    (homComplexPrecompAddMonoidHom (I := I) (M.stageInclusion (-p + 1)) j)
      ((CochainComplex.HomComplex M.underlying I).d i j z) at h
  rw [← h, hz]
  exact ((CochainComplex.HomComplex (M.stage (-p + 1)) I).d i j).hom.map_zero

/-- The Hom differential is a filtration-preserving morphism. -/
theorem differential_preserves (M : FilteredComplex A) (I : CochainComplex A ℤ)
    (i j p : ℤ) :
    ((filtration M I j).stage p).Factors
      (((filtration M I i).stage p).arrow ≫
        (CochainComplex.HomComplex M.underlying I).d i j) := by
  let d : AddCommGrpCat.of (annihilator M I i p) ⟶
      AddCommGrpCat.of (annihilator M I j p) :=
    AddCommGrpCat.ofHom
      { toFun := fun z => ⟨(CochainComplex.HomComplex M.underlying I).d i j z.val,
          differential_mem M I i j p z.val z.property⟩
        map_zero' := Subtype.ext (((CochainComplex.HomComplex M.underlying I).d i j).hom.map_zero)
        map_add' := fun x y => Subtype.ext
          (((CochainComplex.HomComplex M.underlying I).d i j).hom.map_add x.val y.val) }
  change (Subobject.mk (annihilatorι M I j p)).Factors _
  exact ⟨(Subobject.underlyingIso (annihilatorι M I i p)).hom ≫ d, by
    rw [Category.assoc]
    change (Subobject.underlyingIso (annihilatorι M I i p)).hom ≫
      (annihilatorι M I i p ≫ (CochainComplex.HomComplex M.underlying I).d i j) = _
    rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
    rfl⟩

/-- The filtered Hom complex of Stacks 0G1Z. -/
@[stacks 0G1Z]
def filtered (M : FilteredComplex A) (I : CochainComplex A ℤ) :
    FilteredComplex AddCommGrpCat.{v} where
  X n := DecreasingFilteredObject.mk _ (filtration M I n)
  d i j := DecreasingFilteredObject.Hom.mk
    ((CochainComplex.HomComplex M.underlying I).d i j) (differential_preserves M I i j)
  shape i j hij := DecreasingFilteredObject.Hom.ext
    ((CochainComplex.HomComplex M.underlying I).shape i j hij)
  d_comp_d' i j k _ _ := DecreasingFilteredObject.Hom.ext
    ((CochainComplex.HomComplex M.underlying I).d_comp_d i j k)

/-- Forgetting the filtration gives the actual Hom complex, definitionally. -/
def underlyingIso (M : FilteredComplex A) (I : CochainComplex A ℤ) :
    (filtered M I).underlying ≅ CochainComplex.HomComplex M.underlying I :=
  Iso.refl _

end CategoryTheory.DerivedCategory.Ext.Source.HomModel
