module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Total

/-!
# Additive total maps of Cartan--Eilenberg resolutions

The total, mapped-total, and filtered-total views of a fixed Cartan--Eilenberg resolution map
inherit its additive operations.  This leaf keeps those computation lemmas close to the total-map
owner so downstream arguments need not unfold totalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

/-- Totalization sends the zero Cartan--Eilenberg resolution map to the zero cochain map. -/
@[simp, stacks 015J "zero total map of Cartan-Eilenberg resolutions"]
theorem total_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) :
    total (zero : Map I J) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, zero_hom,
    HomologicalComplex.zero_f_apply, zero_comp, comp_zero]

/-- Totalization preserves addition of fixed Cartan--Eilenberg resolution maps. -/
@[simp, stacks 015J "additive total map of Cartan-Eilenberg resolutions"]
theorem total_add (f g : Map I J) :
    total (f + g) = total f + total g := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, add_hom,
    HomologicalComplex.add_f_apply, Preadditive.add_comp, Preadditive.comp_add]

/-- Totalization preserves additive inverses of fixed Cartan--Eilenberg resolution maps. -/
@[simp]
theorem total_neg (f : Map I J) :
    total (-f) = -total f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, neg_hom,
    HomologicalComplex.neg_f_apply, Preadditive.neg_comp, Preadditive.comp_neg]

/-- Totalization preserves subtraction of fixed Cartan--Eilenberg resolution maps. -/
@[simp]
theorem total_sub (f g : Map I J) :
    total (f - g) = total f - total g := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, sub_hom,
    HomologicalComplex.sub_f_apply, Preadditive.sub_comp, Preadditive.comp_sub]

/-- Totalization preserves natural-number scalar multiplication. -/
@[simp]
theorem total_nsmul (n : ℕ) (f : Map I J) :
    total (n • f) = n • total f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, nsmul_hom,
    HomologicalComplex.nsmul_f_apply, Preadditive.nsmul_comp, Preadditive.comp_nsmul]

/-- Totalization preserves integer scalar multiplication. -/
@[simp]
theorem total_zsmul (n : ℤ) (f : Map I J) :
    total (n • f) = n • total f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp only [total, HomologicalComplex₂.ιTotal_map, zsmul_hom,
    HomologicalComplex.zsmul_f_apply, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- The bounded-below total map of the zero resolution map is zero. -/
@[simp]
theorem totalPlus_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) :
    totalPlus (zero : Map I J) = 0 := by
  apply ObjectProperty.hom_ext _
  change total (zero : Map I J) = 0
  exact total_zero I J

/-- The bounded-below total construction preserves addition. -/
@[simp]
theorem totalPlus_add (f g : Map I J) :
    totalPlus (f + g) = totalPlus f + totalPlus g := by
  apply ObjectProperty.hom_ext _
  change total (f + g) = total f + total g
  exact total_add f g

/-- The bounded-below total construction preserves additive inverses. -/
@[simp]
theorem totalPlus_neg (f : Map I J) :
    totalPlus (-f) = -totalPlus f := by
  apply ObjectProperty.hom_ext _
  change total (-f) = -total f
  exact total_neg f

/-- The bounded-below total construction preserves subtraction. -/
@[simp]
theorem totalPlus_sub (f g : Map I J) :
    totalPlus (f - g) = totalPlus f - totalPlus g := by
  apply ObjectProperty.hom_ext _
  change total (f - g) = total f - total g
  exact total_sub f g

/-- The bounded-below total construction preserves natural-number scalar multiplication. -/
@[simp]
theorem totalPlus_nsmul (n : ℕ) (f : Map I J) :
    totalPlus (n • f) = n • totalPlus f := by
  apply ObjectProperty.hom_ext _
  change total (n • f) = n • total f
  exact total_nsmul n f

/-- The bounded-below total construction preserves integer scalar multiplication. -/
@[simp]
theorem totalPlus_zsmul (n : ℤ) (f : Map I J) :
    totalPlus (n • f) = n • totalPlus f := by
  apply ObjectProperty.hom_ext _
  change total (n • f) = n • total f
  exact total_zsmul n f

section Mapped

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- Additive functors send a zero Cartan--Eilenberg map to a zero mapped-total map. -/
@[simp, stacks 015J "zero mapped-total map of Cartan-Eilenberg resolutions"]
theorem mappedTotal_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] :
    mappedTotal (zero : Map I J) F = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

/-- Additive functors preserve addition of mapped Cartan--Eilenberg total maps. -/
@[simp]
theorem mappedTotal_add (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    mappedTotal (f + g) F = mappedTotal f F + mappedTotal g F := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

/-- Additive functors preserve additive inverses of mapped Cartan--Eilenberg total maps. -/
@[simp]
theorem mappedTotal_neg (f : Map I J) (F : A ⥤ B) [F.Additive] :
    mappedTotal (-f) F = -mappedTotal f F := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

/-- Additive functors preserve subtraction of mapped Cartan--Eilenberg total maps. -/
@[simp]
theorem mappedTotal_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    mappedTotal (f - g) F = mappedTotal f F - mappedTotal g F := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

/-- Additive functors preserve natural-number multiples of mapped-total maps. -/
@[simp]
theorem mappedTotal_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    mappedTotal (n • f) F = n • mappedTotal f F := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

/-- Additive functors preserve integer multiples of mapped-total maps. -/
@[simp]
theorem mappedTotal_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    mappedTotal (n • f) F = n • mappedTotal f F := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex₂.total.hom_ext (up ℤ)
  intro p q h
  simp [mappedTotal, mapped]

namespace First

/-- The first-filtered total map of the zero resolution map is zero. -/
@[simp]
theorem filteredTotal_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] :
    filteredTotal (zero : Map I J) F = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_zero I J F)

/-- The first-filtered total construction preserves addition. -/
@[simp]
theorem filteredTotal_add (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (f + g) F = filteredTotal f F + filteredTotal g F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_add f g F)

/-- The first-filtered total construction preserves additive inverses. -/
@[simp]
theorem filteredTotal_neg (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (-f) F = -filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_neg f F)

/-- The first-filtered total construction preserves subtraction. -/
@[simp]
theorem filteredTotal_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (f - g) F = filteredTotal f F - filteredTotal g F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_sub f g F)

/-- The first-filtered total construction preserves natural-number multiples. -/
@[simp]
theorem filteredTotal_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (n • f) F = n • filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_nsmul n f F)

/-- The first-filtered total construction preserves integer multiples. -/
@[simp]
theorem filteredTotal_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (n • f) F = n • filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_zsmul n f F)

end First

namespace Second

/-- The second-filtered total map of the zero resolution map is zero. -/
@[simp]
theorem filteredTotal_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] :
    filteredTotal (zero : Map I J) F = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_zero I J F)

/-- The second-filtered total construction preserves addition. -/
@[simp]
theorem filteredTotal_add (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (f + g) F = filteredTotal f F + filteredTotal g F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_add f g F)

/-- The second-filtered total construction preserves additive inverses. -/
@[simp]
theorem filteredTotal_neg (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (-f) F = -filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_neg f F)

/-- The second-filtered total construction preserves subtraction. -/
@[simp]
theorem filteredTotal_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (f - g) F = filteredTotal f F - filteredTotal g F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_sub f g F)

/-- The second-filtered total construction preserves natural-number multiples. -/
@[simp]
theorem filteredTotal_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (n • f) F = n • filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_nsmul n f F)

/-- The second-filtered total construction preserves integer multiples. -/
@[simp]
theorem filteredTotal_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] :
    filteredTotal (n • f) F = n • filteredTotal f F := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply DecreasingFilteredObject.Hom.ext
  exact congrArg (fun h => h.f i) (mappedTotal_zsmul n f F)

end Second

end Mapped

end CochainComplex.CartanEilenbergResolution.Map
