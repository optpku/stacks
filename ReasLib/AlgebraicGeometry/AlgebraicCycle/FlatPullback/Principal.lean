module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Dominant
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Length
import ReasLib.RingTheory.CohenMacaulay.Module.Multiplicity
import ReasLib.RingTheory.KrullDimension.Maps

/-!
# Flat pullback of principal cycles

This file records the compatibility of flat pullback with principal cycles and the
dimension support of the resulting cycle.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

attribute [local instance] specializationOrder

/-- The map on function fields commutes with the actual local stalk map. -/
theorem principal_functionFieldMap_algebraMap_stalk
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (hη : f (genericPoint X) = genericPoint Y) (x : X)
    (a : Y.presheaf.stalk (f x)) :
    f.functionFieldMap hη (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField ((f.stalkMap x).hom a) := by
  let hX : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  let hY : genericPoint Y ⤳ f x := (genericPoint_spec Y).specializes (Set.mem_univ (f x))
  have hcomm :
      Y.presheaf.stalkSpecializes hY ≫
          (Y.presheaf.stalkCongr (.of_eq hη.symm)).hom ≫ f.stalkMap (genericPoint X) =
        f.stalkMap x ≫ X.presheaf.stalkSpecializes hX := by
    rw [← Category.assoc]
    simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_comp]
    exact f.stalkSpecializes_stalkMap (genericPoint X) x hX
  exact ConcreteCategory.congr_hom hcomm a

/-- Above the generic point every pulled-back function-field unit is a local unit,
so its principal coefficient vanishes. No flatness or codimension assumption is needed. -/
theorem principal_ord_pullback_of_image_genericPoint
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hη : f (genericPoint X) = genericPoint Y)
    (g : Y.functionFieldˣ) (x : X) (hy : f x = genericPoint Y) :
    X.ord (f.functionFieldUnitsMap hη g) x = 0 := by
  let a : Y.presheaf.stalk (f x) :=
    (Y.presheaf.stalkCongr (.of_eq hy.symm)).hom (g : Y.functionField)
  have ha : IsUnit a := g.isUnit.map
    (Y.presheaf.stalkCongr (.of_eq hy.symm)).hom.hom
  have hv : algebraMap (Y.presheaf.stalk (f x)) Y.functionField a = g := by
    have hm : (Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫
        Y.presheaf.stalkSpecializes
          ((genericPoint_spec Y).specializes (Set.mem_univ (f x))) = 𝟙 _ := by
      simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_comp,
        TopCat.Presheaf.stalkSpecializes_refl]
    exact ConcreteCategory.congr_hom hm (g : Y.functionField)
  rw [Scheme.Hom.functionFieldUnitsMap_apply, ← hv,
    principal_functionFieldMap_algebraMap_stalk]
  by_cases hx : Order.coheight x = 1
  · letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk x)
        (algebraMap (X.presheaf.stalk x) X.functionField ((f.stalkMap x).hom a))).unzeroD 1) = 0
    rw [Ring.ordFrac_of_isUnit (ha.map (f.stalkMap x).hom)]
    rfl
  · exact X.ord_eq_zero_of_coheight_neq_one hx _

/-- A flat local stalk map at codimension-one points has a nonzero closed-fibre
ideal, and a quotient of the one-dimensional Noetherian local domain by such an ideal
has finite length. Kept private to the principal-cycle comparison. -/
private theorem principal_closedFiber_length_ne_top
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]
    (f : X ⟶ Y) [Flat f] (x : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight (f x) = 1) :
    Module.length (X.presheaf.stalk x)
      ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) ≠ ⊤ := by
  letI := (f.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  letI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
  have hm : IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)) ≠ ⊥ := by
    intro hm
    have hfield := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm
    have hdim : ringKrullDim (Y.presheaf.stalk (f x)) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, hy]
      rfl
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hdim)
  have hI := (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hm
  let I := (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hle : Ideal.span {a} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI)
  apply Module.length_ne_top_iff.mpr
  exact (isFiniteLength_quotient_span_singleton (X.presheaf.stalk x)
    (mem_nonZeroDivisors_of_ne_zero ha)).of_surjective
      (f := (Ideal.Quotient.factorₐ (X.presheaf.stalk x) hle).toLinearMap)
      (Ideal.Quotient.factor_surjective hle)

/-- A codimension-one point of a flat source maps either to the generic point
or to a codimension-one point. This is a local going-down assertion. -/
theorem principal_flat_image_genericPoint_or_coheight_one
    {X Y : Scheme.{u}} [IsIntegral Y]
    (f : X ⟶ Y) [Flat f] (x : X) (hx : Order.coheight x = 1) :
    f x = genericPoint Y ∨ Order.coheight (f x) = 1 := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.Flat A B := Flat.stalkMap f x
  letI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdim : ringKrullDim A ≤ ringKrullDim B :=
    (algebraMap A B).ringKrullDim_le_of_comap_surjective_of_generalizing
      PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (RingHom.Flat.generalizingMap_comap (Flat.stalkMap f x))
  have hd : (Order.coheight (f x) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
    simpa only [A, B, ringKrullDim_stalk_eq_coheight, hx] using hdim
  have hy : Order.coheight (f x) ≤ 1 := WithBot.coe_le_coe.mp hd
  obtain hz | hone := Order.le_one_iff.mp hy
  · left
    have hgen : genericPoint Y ⤳ f x := (genericPoint_spec Y).specializes (Set.mem_univ _)
    have hspec : f x ⤳ genericPoint Y := (Order.coheight_eq_zero.mp hz) hgen
    exact (hspec.antisymm hgen).eq
  · exact Or.inr hone


/-- At codimension one, a nonzero local element has order equal to its finite quotient length. -/
theorem principal_ord_algebraMap_stalk
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (hx : Order.coheight x = 1) (a : X.presheaf.stalk x) (ha : a ≠ 0) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x =
      ((Ring.ord (X.presheaf.stalk x) a).toNat : ℤ) := by
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
  change Multiplicative.toAdd
    ((Ring.ordFrac (X.presheaf.stalk x)
      (algebraMap (X.presheaf.stalk x) X.functionField a)).unzeroD 1) = _
  rw [Ring.ordFrac_eq_ord _ ha,
    Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha)
      (ENat.coe_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))).symm]
  rfl

/-- This comparison needs only preservation of generic points, rather than flatness:
it therefore applies to a reduced irreducible component of a flat source. -/
theorem principal_ord_pullback_eq_length_sub_of_div
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    (f : X ⟶ Y) (hη : f (genericPoint X) = genericPoint Y)
    (g : Y.functionFieldˣ) (x : X) (hx : Order.coheight x = 1)
    (a b : Y.presheaf.stalk (f x)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : algebraMap (Y.presheaf.stalk (f x)) Y.functionField a /
      algebraMap (Y.presheaf.stalk (f x)) Y.functionField b = g) :
    X.ord (f.functionFieldUnitsMap hη g) x =
      ((Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom a)).toNat : ℤ) -
        ((Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom b)).toNat : ℤ) := by
  let A := Y.presheaf.stalk (f x)
  have hlocal (c : A) (hc : c ≠ 0) :
      X.ord (f.functionFieldMap hη (algebraMap A Y.functionField c)) x =
        ((Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom c)).toNat : ℤ) := by
    rw [principal_functionFieldMap_algebraMap_stalk]
    apply principal_ord_algebraMap_stalk x hx
    intro hcB
    have hcK : algebraMap A Y.functionField c ≠ 0 := by
      simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne hc
    have hm := (f.functionFieldMap hη).injective.ne hcK
    apply hm
    rw [map_zero, principal_functionFieldMap_algebraMap_stalk, hcB, map_zero]
  have haK : algebraMap A Y.functionField a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne ha
  have hbK : algebraMap A Y.functionField b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne hb
  let ga : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField a) haK
  let gb : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField b) hbK
  have hab : ga = g * gb := Units.ext ((div_eq_iff hbK).mp hg)
  have he := congrArg
    (fun u : Y.functionFieldˣ ↦ X.ord (f.functionFieldUnitsMap hη u) x) hab
  rw [map_mul, Units.val_mul, X.ord_mul
    (f.functionFieldUnitsMap hη g).ne_zero
    (f.functionFieldUnitsMap hη gb).ne_zero] at he
  have hga : X.ord (f.functionFieldUnitsMap hη ga) x =
      ((Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom a)).toNat : ℤ) := hlocal a ha
  have hgb : X.ord (f.functionFieldUnitsMap hη gb) x =
      ((Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom b)).toNat : ℤ) := hlocal b hb
  rw [hga, hgb] at he
  omega

/-- The order of a specified numerator/denominator presentation is the difference of the
two finite principal-quotient lengths. -/
theorem principal_ord_eq_length_sub_of_div
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : Y.functionFieldˣ) (y : Y) (hy : Order.coheight y = 1)
    (a b : Y.presheaf.stalk y) (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : algebraMap (Y.presheaf.stalk y) Y.functionField a /
      algebraMap (Y.presheaf.stalk y) Y.functionField b = g) :
    Y.ord g y = ((Ring.ord (Y.presheaf.stalk y) a).toNat : ℤ) -
      ((Ring.ord (Y.presheaf.stalk y) b).toNat : ℤ) := by
  let A := Y.presheaf.stalk y
  have haK : algebraMap A Y.functionField a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne ha
  have hbK : algebraMap A Y.functionField b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne hb
  let ga : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField a) haK
  let gb : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField b) hbK
  have hab : ga = g * gb := Units.ext ((div_eq_iff hbK).mp hg)
  have he := congrArg (fun u : Y.functionFieldˣ ↦ Y.ord u y) hab
  rw [Units.val_mul, Y.ord_mul g.ne_zero gb.ne_zero] at he
  have hga : Y.ord ga y = ((Ring.ord A a).toNat : ℤ) :=
    principal_ord_algebraMap_stalk y hy a ha
  have hgb : Y.ord gb y = ((Ring.ord A b).toNat : ℤ) :=
    principal_ord_algebraMap_stalk y hy b hb
  rw [hga, hgb] at he
  exact (eq_sub_iff_add_eq).mpr he.symm

/-- The local order comparison in the codimension-one image branch. Finiteness of the
closed-fibre length is supplied geometrically by the private lemma above. -/
theorem principal_ord_pullback_of_coheight_one
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f]
    (g : Y.functionFieldˣ) (x : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight (f x) = 1) :
    X.ord (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant g) x =
      Y.ord g (f x) *
        ((Module.length (X.presheaf.stalk x)
          ((X.presheaf.stalk x) ⧸
            (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map
              (f.stalkMap x).hom)).toNat : ℤ) := by
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Module.Flat A B := Flat.stalkMap f x
  letI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    FaithfulSMul.algebraMap_injective A B
  let ℓ : ℤ := (Module.length B
    (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))).toNat
  have horder {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
      (z : Z) (hz : Order.coheight z = 1) (a : Z.presheaf.stalk z) (ha : a ≠ 0) :
      Z.ord (algebraMap (Z.presheaf.stalk z) Z.functionField a) z =
        ((Ring.ord (Z.presheaf.stalk z) a).toNat : ℤ) := by
    letI : Ring.KrullDimLE 1 (Z.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hz]
    change Multiplicative.toAdd
      ((Ring.ordFrac (Z.presheaf.stalk z)
        (algebraMap (Z.presheaf.stalk z) Z.functionField a)).unzeroD 1) = _
    rw [Ring.ordFrac_eq_ord _ ha,
      Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero ha)
        (ENat.coe_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))).symm]
    rfl
  have hlocal (a : A) (ha : a ≠ 0) :
      X.ord (f.functionFieldMap f.map_genericPoint_eq_of_isDominant
        (algebraMap A Y.functionField a)) x =
        Y.ord (algebraMap A Y.functionField a) (f x) * ℓ := by
    have haB : (f.stalkMap x).hom a ≠ 0 := by
      simpa only [map_zero] using hinj.ne ha
    rw [principal_functionFieldMap_algebraMap_stalk,
      horder x hx _ haB, horder (f x) hy a ha]
    have hlen : Ring.ord B (algebraMap A B a) = Ring.ord A a *
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) :=
      Ring.ord_algebraMap_of_flatLocal a
    change ((Ring.ord B (algebraMap A B a)).toNat : ℤ) = _
    rw [hlen, ENat.toNat_mul, Nat.cast_mul]
  obtain ⟨a, b, hb, hg⟩ := IsFractionRing.div_surjective A (g : Y.functionField)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbK : algebraMap A Y.functionField b ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective A Y.functionField).ne hb0
  have haK : algebraMap A Y.functionField a ≠ 0 := by
    intro ha
    rw [ha, zero_div] at hg
    exact g.ne_zero hg.symm
  have ha0 : a ≠ 0 := by
    intro ha
    exact haK (by rw [ha, map_zero])
  let ga : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField a) haK
  let gb : Y.functionFieldˣ := Units.mk0 (algebraMap A Y.functionField b) hbK
  have hab : ga = g * gb := Units.ext ((div_eq_iff hbK).mp hg)
  have hXeq := congrArg
    (fun u : Y.functionFieldˣ ↦ X.ord
      (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant u) x) hab
  rw [map_mul, Units.val_mul, X.ord_mul
    (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant g).ne_zero
    (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant gb).ne_zero] at hXeq
  have hYeq := congrArg (fun u : Y.functionFieldˣ ↦ Y.ord u (f x)) hab
  rw [Units.val_mul, Y.ord_mul g.ne_zero gb.ne_zero] at hYeq
  have hXa : X.ord (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant ga) x =
      Y.ord ga (f x) * ℓ := hlocal a ha0
  have hXb : X.ord (f.functionFieldUnitsMap f.map_genericPoint_eq_of_isDominant gb) x =
      Y.ord gb (f x) * ℓ := hlocal b hb0
  rw [hXa, hXb, hYeq, add_mul] at hXeq
  exact (add_right_cancel hXeq).symm

/-- For a pure-dimensional scheme, a one-step drop from the common generic-point
dimension is codimension one. Integrality of the ambient scheme is not needed. -/
theorem principal_coheight_eq_one_of_generic_dimension
    (X : Scheme.{u}) (d : X → ℤ) [h : IsDimensionFunction d] (D : ℤ)
    (hD : ∀ η : genericPoints X, d η.1 = D)
    (x : X) (hx : d x = D - 1) : Order.coheight x = 1 := by
  have hgeneric (z : X) : ∃ η : genericPoints X, η.1 ⤳ z := by
    let C : irreducibleComponents X :=
      ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
    exact ⟨genericPoints.ofComponent C,
      (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent⟩
  have hmax (η : genericPoints X) : IsMax η.1 := by
    intro z hz
    have he : z = η.1 :=
      (Scheme.PointClosure.mem_genericPoints_iff_forall_specializes η.1).mp η.2 z hz
    subst z
    exact le_rfl
  have hle : Order.coheight x ≤ 1 := by
    apply (Order.coheight_le_coe_iff (n := 1)).mpr
    intro z hxz
    have hlt := h.strict_of_specializes (show z ⤳ x from hxz.le) hxz.ne.symm
    obtain ⟨η, hη⟩ := hgeneric z
    have hupper := h.le_of_specializes hη
    have hdη := hD η
    have he : η.1 = z :=
      (h.eq_iff_of_specializes hη).mp (by omega)
    apply Order.lt_one_iff.mpr
    rw [← he]
    exact Order.coheight_eq_zero.mpr (hmax η)
  obtain hz | hone := Order.le_one_iff.mp hle
  · obtain ⟨η, hη⟩ := hgeneric x
    have hspec : x ⤳ η.1 := (Order.coheight_eq_zero.mp hz) hη
    have he : x = η.1 := (hspec.antisymm hη).eq
    have hh := hD η
    rw [← he] at hh
    omega
  · exact hone

/-- A one-step drop from the dimension of an integral scheme's generic point
forces codimension one. This uses only the dimension-function inequalities. -/
private theorem principal_coheight_eq_one_of_dimension
    {X : Scheme.{u}} [IsIntegral X] (d : X → ℤ) [h : IsDimensionFunction d]
    (x : X) (hd : d x = d (genericPoint X) - 1) : Order.coheight x = 1 := by
  have hgen (z : X) : genericPoint X ⤳ z :=
    (genericPoint_spec X).specializes (Set.mem_univ z)
  have hxne : x ≠ genericPoint X := by
    intro heq
    rw [heq] at hd
    omega
  have hle : Order.coheight x ≤ 1 := by
    apply (Order.coheight_le_coe_iff (n := 1)).mpr
    intro z hxz
    have hlt := h.strict_of_specializes (show z ⤳ x from hxz.le) hxz.ne.symm
    have hupper := h.le_of_specializes (hgen z)
    have heq : genericPoint X = z :=
      (h.eq_iff_of_specializes (hgen z)).mp (by omega)
    apply Order.lt_one_iff.mpr
    apply Order.coheight_eq_zero.mpr
    rw [← heq]
    exact fun w _ ↦ hgen w
  obtain hz | hone := Order.le_one_iff.mp hle
  · have hspec : x ⤳ genericPoint X := (Order.coheight_eq_zero.mp hz) (hgen x)
    exact (hxne (hspec.antisymm (hgen x)).eq).elim
  · exact hone

/-- At a codimension-one source point, flat pullback has the target order times
the length of the actual closed fibre. No integrality assumption on the source. -/
theorem flatPullback_principal_apply_eq_ord_mul_length
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral Y.left] (f : X ⟶ Y) (r : ℕ)
    [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (k : ℤ) (g : Y.left.functionFieldˣ) (x : X.left)
    (hx : Order.coheight x = 1) (hd : X.hom.relativeDimensionFunction δ x = k) :
    flatPullback δ X Y f r k
      (@principal Y.left (LocallyOfFiniteType.isLocallyNoetherian Y.hom) inferInstance g) x =
      @Scheme.ord Y.left inferInstance (LocallyOfFiniteType.isLocallyNoetherian Y.hom)
        g (f.left x) *
        ((Module.length (X.left.presheaf.stalk x) (f.left.sourceStalkQuotient x)).toNat : ℤ) := by
  classical
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  rw [flatPullback_apply, finsum_eq_single _ (f.left x)]
  · change Y.left.ord g (f.left x) * _ = Y.left.ord g (f.left x) * _
    rcases principal_flat_image_genericPoint_or_coheight_one f.left x hx with hy | hy
    · have hmax : IsMax (genericPoint Y.left) := by
        letI := specializationOrder Y.left
        exact fun z _ ↦ (genericPoint_spec Y.left).specializes (Set.mem_univ z)
      have hyne : Order.coheight (f.left x) ≠ 1 := by
        rw [hy, Order.coheight_eq_zero.mpr hmax]
        exact zero_ne_one
      rw [Y.left.ord_eq_zero_of_coheight_neq_one hyne g, zero_mul, zero_mul]
    · rw [Scheme.IdealSheafData.associatedCycle_comap_pointClosure_apply_of_eq
        f.left (f.left x) hy (X.hom.relativeDimensionFunction δ) k x hx.le rfl hd]
  · intro y hne
    by_cases hy : Order.coheight y = 1
    · rw [Scheme.IdealSheafData.associatedCycle_comap_pointClosure_eq_zero_of_ne
        f.left y hy (X.hom.relativeDimensionFunction δ) k x hx.le hne.symm, mul_zero]
    · rw [principal_apply_eq_zero_of_coheight_ne_one Y.left g y hy, zero_mul]

/-- The global coefficient comparison: the inverse-image associated cycles have
at most one contributing point of the principal divisor. Its multiplicity is
the length of the actual closed-fiber quotient. -/
theorem flatPullback_principal_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral X.left] [IsIntegral Y.left] (n : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = n)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) (x : X.left) :
    flatPullback δ X Y f r (n + (r : ℤ) - 1)
        (@principal Y.left (LocallyOfFiniteType.isLocallyNoetherian Y.hom)
          inferInstance g) x =
      @Scheme.ord X.left inferInstance (LocallyOfFiniteType.isLocallyNoetherian X.hom)
        (f.left.functionFieldUnitsMap f.left.map_genericPoint_eq_of_isDominant g) x := by
  classical
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have hX : X.hom.relativeDimensionFunction δ (genericPoint X.left) = n + (r : ℤ) := by
    have h := Scheme.Hom.flatComponent_dimension δ X Y n hY f r
      ⟨genericPoint X.left, by simp only [genericPoints_eq_singleton, Set.mem_singleton_iff]⟩
    change X.hom.relativeDimensionFunction δ (genericPoint X.left) =
      ((n - 1) + (r : ℤ)) + 1 at h
    omega
  by_cases hd : X.hom.relativeDimensionFunction δ x = n + (r : ℤ) - 1
  · have hx : Order.coheight x = 1 :=
      principal_coheight_eq_one_of_dimension (X.hom.relativeDimensionFunction δ) x
        (by rw [hX]; exact hd)
    rw [flatPullback_apply, finsum_eq_single _ (f.left x)]
    · change Y.left.ord g (f.left x) * _ = _
      rcases principal_flat_image_genericPoint_or_coheight_one f.left x hx with hy | hy
      · have hmax : IsMax (genericPoint Y.left) :=
          fun z _ ↦ (genericPoint_spec Y.left).specializes (Set.mem_univ z)
        have hyne : Order.coheight (f.left x) ≠ 1 := by
          rw [hy, Order.coheight_eq_zero.mpr hmax]
          exact zero_ne_one
        rw [Y.left.ord_eq_zero_of_coheight_neq_one hyne g, zero_mul,
          principal_ord_pullback_of_image_genericPoint f.left
            f.left.map_genericPoint_eq_of_isDominant g x hy]
      · rw [Scheme.IdealSheafData.associatedCycle_comap_pointClosure_apply_of_eq
          f.left (f.left x) hy (X.hom.relativeDimensionFunction δ)
          (n + (r : ℤ) - 1) x hx.le rfl hd]
        exact (principal_ord_pullback_of_coheight_one f.left g x hx hy).symm
    · intro y hne
      by_cases hy : Order.coheight y = 1
      · rw [Scheme.IdealSheafData.associatedCycle_comap_pointClosure_eq_zero_of_ne
          f.left y hy (X.hom.relativeDimensionFunction δ)
          (n + (r : ℤ) - 1) x hx.le hne.symm, mul_zero]
      · rw [principal_apply_eq_zero_of_coheight_ne_one Y.left g y hy, zero_mul]
  · have hprincipal := principal_mem_dimensionSubgroup δ X.hom (n + (r : ℤ)) hX
      (f.left.functionFieldUnitsMap f.left.map_genericPoint_eq_of_isDominant g)
    have hzero : X.left.ord
        (f.left.functionFieldUnitsMap f.left.map_genericPoint_eq_of_isDominant g) x = 0 := by
      by_contra hne
      exact hd ((mem_dimensionSubgroup _ _ _).mp hprincipal x hne)
    rw [hzero, flatPullback_apply]
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    rw [Scheme.IdealSheafData.associatedCycle_apply_eq_zero_of_dimension_ne _
      (X.hom.relativeDimensionFunction δ) (n + (r : ℤ) - 1) x hd, mul_zero]

/-- Flat pullback carries a principal cycle to the principal cycle of the induced
function-field unit. -/
theorem flatPullback_principal
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral X.left] [IsIntegral Y.left] (n : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = n)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) :
    flatPullback δ X Y f r (n + (r : ℤ) - 1)
        (@principal Y.left (LocallyOfFiniteType.isLocallyNoetherian Y.hom)
          inferInstance g) =
      @principal X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)
        inferInstance
        (f.left.functionFieldUnitsMap f.left.map_genericPoint_eq_of_isDominant g) := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  exact flatPullback_principal_apply δ X Y n hY f r g x

/-- The principal cycle obtained after flat pullback is supported in relative
`δ`-dimension `n + r - 1`. -/
theorem principal_pullback_mem_dimensionSubgroup
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral X.left] [IsIntegral Y.left] (n : ℤ)
    (hY : Y.hom.relativeDimensionFunction δ (genericPoint Y.left) = n)
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (g : Y.left.functionFieldˣ) :
    @principal X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)
        inferInstance
        (f.left.functionFieldUnitsMap f.left.map_genericPoint_eq_of_isDominant g) ∈
      dimensionSubgroup (X.hom.relativeDimensionFunction δ)
        (n + (r : ℤ) - 1) := by
  rw [← flatPullback_principal δ X Y n hY f r g]
  exact flatPullback_mem_dimensionSubgroup δ X Y f r (n + (r : ℤ) - 1)
    (@principal Y.left (LocallyOfFiniteType.isLocallyNoetherian Y.hom) inferInstance g)

end AlgebraicGeometry.AlgebraicCycle
