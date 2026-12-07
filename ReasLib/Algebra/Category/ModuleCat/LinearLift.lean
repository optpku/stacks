module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.CategoryTheory.Linear.Functor
public import ReasLib.Algebra.Category.FGModuleCat.FiniteProducts

/-!
# The unique `R`-linear lift of a finite-product-preserving functor to types

A functor `L : C ⥤ Type v` from an `R`-linear category with finite products and a
zero object, with `L.obj 0` a singleton and `L` preserving finite products, lifts
uniquely to an `R`-linear functor `C ⥤ ModuleCat R` whose composite with the
forgetful functor is `L`.
-/

@[expose] public section

open CategoryTheory hiding Linear
open Limits ZeroObject

noncomputable section

universe u v w vL

namespace CategoryTheory.Functor

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasBinaryProducts C]

/-- The sum map `M ⨯ M ⟶ M` sending a pair to the sum of its projections. -/
def sumHom (M : C) : M ⨯ M ⟶ M :=
  prod.fst + prod.snd

/-- The sum map is the sum of the binary product projections. -/
theorem sumHom_eq (M : C) : sumHom M = prod.fst + prod.snd := rfl

variable {R : Type u} [CommRing R]
variable [CategoryTheory.Linear R C] [HasFiniteProducts C] [HasZeroObject C]
variable (L : C ⥤ Type vL) [PreservesFiniteProducts L] [Unique (L.obj 0)]

/-- Addition on the values of a finite-product-preserving functor to types. -/
instance instAdd (M : C) : Add (L.obj M) where
  add x y :=
    L.map (sumHom M)
      ((asIso (prodComparison L M M)).inv
        ((Types.binaryProductIso (L.obj M) (L.obj M)).inv (x, y)))

/-- The zero element on the values of a finite-product-preserving functor to types. -/
instance instZero (M : C) : Zero (L.obj M) where
  zero := L.map (0 : (0 : C) ⟶ M) (default : L.obj 0)

/-- Negation on the values of a finite-product-preserving functor to types. -/
instance instNeg (M : C) : Neg (L.obj M) where
  neg x := L.map (-𝟙 M) x

/-- Scalar multiplication on the values of a finite-product-preserving functor to types. -/
instance instSMul (M : C) : SMul R (L.obj M) where
  smul r x := L.map (r • 𝟙 M) x

/-- The inverse product comparison produces a point with the prescribed projections. -/
theorem linearLift_pair_exists {M N : C} (x : L.obj M) (y : L.obj N) :
    ∃ t : L.obj (M ⨯ N), L.map prod.fst t = x ∧ L.map prod.snd t = y := by
  refine ⟨(asIso (prodComparison L M N)).inv
    ((Types.binaryProductIso (L.obj M) (L.obj N)).inv (x, y)), ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (inv_prodComparison_map_fst L (A := M) (B := N))
      ((Types.binaryProductIso (L.obj M) (L.obj N)).inv (x, y))
    simpa using h
  · have h := ConcreteCategory.congr_hom (inv_prodComparison_map_snd L (A := M) (B := N))
      ((Types.binaryProductIso (L.obj M) (L.obj N)).inv (x, y))
    simpa using h

/-- A point of a preserved product is determined by its projections. -/
theorem linearLift_pair_ext {M N : C} {t t' : L.obj (M ⨯ N)}
    (h₁ : L.map prod.fst t = L.map prod.fst t')
    (h₂ : L.map prod.snd t = L.map prod.snd t') : t = t' := by
  apply (asIso (prodComparison L M N)).toEquiv.injective
  apply (Types.binaryProductIso (L.obj M) (L.obj N)).toEquiv.injective
  apply Prod.ext
  · change (↾_root_.Prod.fst) ((Types.binaryProductIso (L.obj M) (L.obj N)).hom
      ((asIso (prodComparison L M N)).hom t)) =
      (↾_root_.Prod.fst) ((Types.binaryProductIso (L.obj M) (L.obj N)).hom
        ((asIso (prodComparison L M N)).hom t'))
    simpa only [← ConcreteCategory.comp_apply, Category.assoc,
      Types.binaryProductIso_hom_comp_fst, asIso_hom, prodComparison_fst] using h₁
  · change (↾_root_.Prod.snd) ((Types.binaryProductIso (L.obj M) (L.obj N)).hom
      ((asIso (prodComparison L M N)).hom t)) =
      (↾_root_.Prod.snd) ((Types.binaryProductIso (L.obj M) (L.obj N)).hom
        ((asIso (prodComparison L M N)).hom t'))
    simpa only [← ConcreteCategory.comp_apply, Category.assoc,
      Types.binaryProductIso_hom_comp_snd, asIso_hom, prodComparison_snd] using h₂

/-- Applying the sum map to a product point adds its projections. -/
theorem linearLift_sum_apply (M : C) (t : L.obj (M ⨯ M)) :
    L.map (sumHom M) t = L.map prod.fst t + L.map prod.snd t := by
  change L.map (sumHom M) t = L.map (sumHom M) _
  congr 1
  apply linearLift_pair_ext L
  · have h := ConcreteCategory.congr_hom (inv_prodComparison_map_fst L (A := M) (B := M))
      ((Types.binaryProductIso (L.obj M) (L.obj M)).inv
        (L.map prod.fst t, L.map prod.snd t))
    simpa using h.symm
  · have h := ConcreteCategory.congr_hom (inv_prodComparison_map_snd L (A := M) (B := M))
      ((Types.binaryProductIso (L.obj M) (L.obj M)).inv
        (L.map prod.fst t, L.map prod.snd t))
    simpa using h.symm

/-- The image of a sum of arrows is the pointwise sum. -/
theorem linearLift_map_hom_add {M N : C} (f g : M ⟶ N) (x : L.obj M) :
    L.map (f + g) x = L.map f x + L.map g x := by
  have h : f + g = prod.lift f g ≫ sumHom N := by
    simp only [sumHom, Preadditive.comp_add, prod.lift_fst, prod.lift_snd]
  rw [h, L.map_comp_apply, linearLift_sum_apply]
  simp only [← L.map_comp_apply, prod.lift_fst, prod.lift_snd]

/-- Every zero arrow factors through the singleton value at the zero object. -/
theorem linearLift_map_zero_apply {M N : C} (x : L.obj M) :
    L.map (0 : M ⟶ N) x = 0 := by
  change L.map (0 : M ⟶ N) x = L.map (0 : (0 : C) ⟶ N) default
  have h : (0 : M ⟶ N) = (0 : M ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ N) := by simp
  rw [h, L.map_comp_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- Addition induced by the product comparison is associative. -/
theorem linearLift_add_assoc (M : C) (x y z : L.obj M) :
    x + y + z = x + (y + z) := by
  obtain ⟨t, ht₁, ht₂⟩ := linearLift_pair_exists L x y
  obtain ⟨q, hq₁, hq₂⟩ := linearLift_pair_exists L t z
  have hx : L.map (prod.fst ≫ prod.fst) q = x := by simp [L.map_comp_apply, hq₁, ht₁]
  have hy : L.map (prod.fst ≫ prod.snd) q = y := by simp [L.map_comp_apply, hq₁, ht₂]
  rw [← hx, ← hy, ← hq₂]
  simp only [← linearLift_map_hom_add, ← L.map_comp_apply]
  rw [add_assoc]

/-- The image of the unique point at the zero object is a left additive identity. -/
theorem linearLift_zero_add (M : C) (x : L.obj M) : 0 + x = x := by
  simpa [linearLift_map_zero_apply] using
    (linearLift_map_hom_add L (0 : M ⟶ M) (𝟙 M) x).symm

/-- The image of the unique point at the zero object is a right additive identity. -/
theorem linearLift_add_zero (M : C) (x : L.obj M) : x + 0 = x := by
  simpa [linearLift_map_zero_apply] using
    (linearLift_map_hom_add L (𝟙 M) (0 : M ⟶ M) x).symm

/-- The image of negative identity gives additive inverses. -/
theorem linearLift_neg_add_cancel (M : C) (x : L.obj M) : -x + x = 0 := by
  change L.map (-𝟙 M) x + x = 0
  simpa [linearLift_map_zero_apply] using
    (linearLift_map_hom_add L (-𝟙 M) (𝟙 M) x).symm

/-- Addition induced by the product comparison is commutative. -/
theorem linearLift_add_comm (M : C) (x y : L.obj M) : x + y = y + x := by
  obtain ⟨t, ht₁, ht₂⟩ := linearLift_pair_exists L x y
  rw [← ht₁, ← ht₂, ← linearLift_map_hom_add, ← linearLift_map_hom_add, add_comm]

/-- The additive group structure on `L.obj M`. -/
instance instAddCommGroup (M : C) : AddCommGroup (L.obj M) where
  add_assoc := linearLift_add_assoc L M
  zero_add := linearLift_zero_add L M
  add_zero := linearLift_add_zero L M
  nsmul := nsmulRec
  neg_add_cancel := linearLift_neg_add_cancel L M
  zsmul := zsmulRec
  add_comm := linearLift_add_comm L M

/-- The scalar action induced by scalar identity sends `1 • x` to `x`. -/
theorem linearLift_one_smul (M : C) (x : L.obj M) : (1 : R) • x = x := by
  change L.map ((1 : R) • 𝟙 M) x = x
  simp

/-- The scalar action induced by scalar identity respects multiplication of scalars. -/
theorem linearLift_mul_smul (M : C) (r s : R) (x : L.obj M) :
    (r * s) • x = r • (s • x) := by
  change L.map ((r * s) • 𝟙 M) x = L.map (r • 𝟙 M) (L.map (s • 𝟙 M) x)
  rw [← L.map_comp_apply]
  congr 1
  simp [CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp, mul_smul, mul_comm]

/-- The scalar action induced by scalar identity sends zero to zero. -/
theorem linearLift_smul_zero (M : C) (r : R) : r • (0 : L.obj M) = 0 := by
  change L.map (r • 𝟙 M) (L.map (0 : (0 : C) ⟶ M) default) = _
  rw [← L.map_comp_apply]
  simp only [zero_comp]
  rfl

/-- The scalar action induced by scalar identity distributes over addition of elements. -/
theorem linearLift_smul_add (M : C) (r : R) (x y : L.obj M) :
    r • (x + y) = r • x + r • y := by
  obtain ⟨t, ht₁, ht₂⟩ := linearLift_pair_exists L x y
  rw [← ht₁, ← ht₂, ← linearLift_map_hom_add]
  change L.map (r • 𝟙 M) (L.map (prod.fst + prod.snd) t) =
    L.map (r • 𝟙 M) (L.map prod.fst t) + L.map (r • 𝟙 M) (L.map prod.snd t)
  simp only [← L.map_comp_apply, ← linearLift_map_hom_add, Preadditive.add_comp]

/-- The scalar action induced by scalar identity distributes over addition of scalars. -/
theorem linearLift_add_smul (M : C) (r s : R) (x : L.obj M) :
    (r + s) • x = r • x + s • x := by
  change L.map ((r + s) • 𝟙 M) x = L.map (r • 𝟙 M) x + L.map (s • 𝟙 M) x
  rw [add_smul, linearLift_map_hom_add]

/-- The scalar action induced by scalar identity sends the zero scalar to zero. -/
theorem linearLift_zero_smul (M : C) (x : L.obj M) : (0 : R) • x = 0 := by
  change L.map ((0 : R) • 𝟙 M) x = 0
  simpa using linearLift_map_zero_apply L (N := M) x

/-- The `R`-module structure on `L.obj M`. -/
instance instModule (M : C) : Module R (L.obj M) where
  one_smul := linearLift_one_smul L M
  mul_smul := linearLift_mul_smul L M
  smul_zero := linearLift_smul_zero L M
  smul_add := linearLift_smul_add L M
  add_smul := linearLift_add_smul L M
  zero_smul := linearLift_zero_smul L M

/-- The map of `L` on a morphism preserves the induced addition. -/
theorem linearLift_map_add {M N : C} (f : M ⟶ N) (x y : L.obj M) :
    L.map f (x + y) = L.map f x + L.map f y := by
  obtain ⟨t, ht₁, ht₂⟩ := linearLift_pair_exists L x y
  rw [← ht₁, ← ht₂, ← linearLift_map_hom_add]
  rw [← L.map_comp_apply, Preadditive.add_comp, linearLift_map_hom_add]
  simp only [L.map_comp_apply]

/-- The map of `L` on a morphism preserves the induced scalar action. -/
theorem linearLift_map_smul {M N : C} (f : M ⟶ N) (r : R) (x : L.obj M) :
    L.map f (r • x) = r • L.map f x := by
  change L.map f (L.map (r • 𝟙 M) x) = L.map (r • 𝟙 N) (L.map f x)
  simp only [← L.map_comp_apply]
  congr 1
  simp

/-- The linear map on the values of `L` whose underlying function is `L.map f`. -/
def linearLiftMap {M N : C} (f : M ⟶ N) : L.obj M →ₗ[R] L.obj N where
  toFun := fun x ↦ L.map f x
  map_add' := linearLift_map_add L f
  map_smul' := linearLift_map_smul L f

/-- Packaging the lifted identity map gives the identity in `ModuleCat R`. -/
theorem linearLiftMap_id (M : C) :
    ModuleCat.ofHom (linearLiftMap L (𝟙 M)) = 𝟙 (ModuleCat.of R (L.obj M)) := by
  ext x
  exact L.map_id_apply M x

/-- Packaging lifted maps respects composition in `ModuleCat R`. -/
theorem linearLiftMap_comp {M N P : C} (f : M ⟶ N) (g : N ⟶ P) :
    ModuleCat.ofHom (linearLiftMap (R := R) L (f ≫ g)) =
      ModuleCat.ofHom (linearLiftMap L f) ≫ ModuleCat.ofHom (linearLiftMap L g) := by
  ext x
  exact L.map_comp_apply f g x

/-- The unique `R`-linear lift of `L` through the forgetful functor `ModuleCat R ⥤ Type`. -/
def linearLift : C ⥤ ModuleCat.{vL} R where
  obj M := ModuleCat.of R (L.obj M)
  map f := ModuleCat.ofHom (linearLiftMap L f)
  map_id := linearLiftMap_id L
  map_comp := linearLiftMap_comp L

/-- The lifted functor has object `ModuleCat.of R (L.obj M)` at `M`. -/
theorem linearLift_obj (M : C) :
    (linearLift L).obj M = ModuleCat.of R (L.obj M) := rfl

/-- The lifted functor acts on morphisms by the underlying map of `L`. -/
theorem linearLift_map {M N : C} (f : M ⟶ N) (x : L.obj M) :
    (linearLift L : C ⥤ ModuleCat.{vL} R).map f x = L.map f x := rfl

/-- The lift composes with the forgetful functor to recover `L`. -/
theorem linearLift_comp_forget :
    linearLift L ⋙ forget (ModuleCat.{vL} R) = L := by
  apply Functor.ext
  · intro M N f
    rfl
  · intro M
    rfl

/-- The lift is an additive functor. -/
instance instAdditive : (linearLift L : C ⥤ ModuleCat.{vL} R).Additive := by
  constructor
  intro M N f g
  ext x
  exact linearLift_map_hom_add L f g x

/-- The lift is an `R`-linear functor. -/
instance instLinear : Linear R (linearLift L : C ⥤ ModuleCat.{vL} R) := by
  constructor
  intro M N f r
  ext x
  change L.map (r • f) x = L.map (r • 𝟙 N) (L.map f x)
  rw [← L.map_comp_apply]
  congr 1
  simp

/-- The lift is module-linear over `R`. -/
instance instModuleLinear : ModuleLinear R (linearLift L : C ⥤ ModuleCat.{vL} R) :=
  ModuleLinear.ofAdditiveLinear (R := R) (linearLift L)

private theorem linearLift_moduleCat_eq_of_heq {S : Type u} [Ring S]
    {A B : ModuleCat.{vL} S}
    (hc : (A : Type vL) = (B : Type vL))
    (ha : HEq A.isAddCommGroup B.isAddCommGroup)
    (hm : HEq A.isModule B.isModule) : A = B := by
  cases A
  cases B
  cases hc
  cases ha
  cases hm
  rfl

private theorem linearLift_module_heq_of_addCommMonoid_eq {S : Type u} [Semiring S]
    {A : Type vL} {g₁ g₂ : AddCommMonoid A} (ha : g₁ = g₂)
    (m₁ : @Module S A _ g₁) (m₂ : @Module S A _ g₂)
    (hs : ∀ (r : S) (x : A),
      @SMul.smul S A (@Module.toDistribMulAction S A _ g₁ m₁).toMulAction.toSemigroupAction.toSMul r x =
        @SMul.smul S A (@Module.toDistribMulAction S A _ g₂ m₂).toMulAction.toSemigroupAction.toSMul r x) :
    HEq m₁ m₂ := by
  cases ha
  apply heq_of_eq
  apply Module.ext'
  intro r x
  exact hs r x

private theorem linearLift_eqToHom_apply_carrier {S : Type u} [Ring S]
    {A B : ModuleCat.{vL} S} (h : A = B)
    (hc : (A : Type vL) = (B : Type vL)) (x : A) :
    (eqToHom h : A ⟶ B) x = cast hc x := by
  cases h
  cases hc
  rfl

/-- A module-linear functor over `L` is equal to `linearLift L`. -/
theorem linearLift_unique (G : C ⥤ ModuleCat.{vL} R) [ModuleLinear R G]
    (hG : G ⋙ forget (ModuleCat.{vL} R) = L) :
    G = linearLift L := by
  cases hG
  have hobj : ∀ M, G.obj M = (G ⋙ forget (ModuleCat.{vL} R)).linearLift.obj M := by
    intro M
    have hadd : (G.obj M).isAddCommGroup =
        instAddCommGroup (G ⋙ forget (ModuleCat.{vL} R)) M := by
      apply AddCommGroup.ext
      funext x y
      obtain ⟨t, ht₁, ht₂⟩ :=
        linearLift_pair_exists (G ⋙ forget (ModuleCat.{vL} R)) x y
      change (G.obj (M ⨯ M)) at t
      have ht₁G := ht₁
      have ht₂G := ht₂
      change (ModuleCat.Hom.hom (G.map prod.fst)) t = x at ht₁G
      change (ModuleCat.Hom.hom (G.map prod.snd)) t = y at ht₂G
      have hcan := linearLift_sum_apply (G ⋙ forget (ModuleCat.{vL} R)) M t
      have h := ConcreteCategory.congr_hom
        (G.map_add (f := prod.fst) (g := prod.snd)) t
      have hfst :
          (ConcreteCategory.hom ((G ⋙ forget (ModuleCat.{vL} R)).map prod.fst)) t =
            (ModuleCat.Hom.hom (G.map prod.fst)) t := by
        rfl
      have hsnd :
          (ConcreteCategory.hom ((G ⋙ forget (ModuleCat.{vL} R)).map prod.snd)) t =
            (ModuleCat.Hom.hom (G.map prod.snd)) t := by
        rfl
      have hsum :
          (ConcreteCategory.hom ((G ⋙ forget (ModuleCat.{vL} R)).map (sumHom M))) t =
            (ModuleCat.Hom.hom (G.map (sumHom M))) t := by
        rfl
      have hsumG :
          (ModuleCat.Hom.hom (G.map (sumHom M))) t =
            (ConcreteCategory.hom (C := ModuleCat.{vL} R)
              (G.map prod.fst + G.map prod.snd)) t := by
        simpa only [sumHom] using h
      letI : AddCommGroup ((G ⋙ forget (ModuleCat.{vL} R)).obj M) :=
        (G.obj M).isAddCommGroup
      have hleft : x + y = (G ⋙ forget (ModuleCat.{vL} R)).map (sumHom M) t := by
        rw [hsum, hsumG]
        simp only [ModuleCat.hom_add, LinearMap.add_apply]
        rw [ht₁G, ht₂G]
      apply Eq.trans hleft
      rw [hfst, hsnd, ht₁G, ht₂G] at hcan
      exact hcan
    have hadd' : (G.obj M).isAddCommGroup.toAddCommMonoid =
        (instAddCommGroup (G ⋙ forget (ModuleCat.{vL} R)) M).toAddCommMonoid :=
      congrArg (fun g : AddCommGroup (G.obj M) => g.toAddCommMonoid) hadd
    have hmodule : HEq (G.obj M).isModule
        (instModule (R := R) (G ⋙ forget (ModuleCat.{vL} R)) M) := by
      apply linearLift_module_heq_of_addCommMonoid_eq hadd'
      intro r x
      have hsm := ConcreteCategory.congr_hom (G.map_smul r (𝟙 M)) x
      have hcan (y : (G ⋙ forget (ModuleCat.{vL} R)).obj M) :
          @SMul.smul R ((G ⋙ forget (ModuleCat.{vL} R)).obj M)
            (instSMul (G ⋙ forget (ModuleCat.{vL} R)) M) r y =
            (G ⋙ forget (ModuleCat.{vL} R)).map (r • 𝟙 M) y := by
        rfl
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, G.map_id_apply] at hsm
      have hmap :
          (ConcreteCategory.hom ((G ⋙ forget (ModuleCat.{vL} R)).map (r • 𝟙 M))) x =
            (ConcreteCategory.hom (G.map (r • 𝟙 M))) x := by
        rfl
      have hcan' := hcan x
      rw [hmap] at hcan'
      exact hsm.symm.trans hcan'.symm
    have hobj' : G.obj M =
        @ModuleCat.of R (inferInstance : Ring R)
          ((G ⋙ forget (ModuleCat.{vL} R)).obj M)
          (instAddCommGroup (G ⋙ forget (ModuleCat.{vL} R)) M)
          (instModule (R := R) (G ⋙ forget (ModuleCat.{vL} R)) M) := by
      apply linearLift_moduleCat_eq_of_heq (S := R)
      · rfl
      · exact heq_of_eq hadd
      · exact hmodule
    simpa only [linearLift] using hobj'
  refine Functor.ext hobj ?_
  intro X Y f
  apply ModuleCat.hom_ext
  ext x
  have hx : (G.obj X : Type vL) =
      ((linearLift (R := R) (G ⋙ forget (ModuleCat.{vL} R))).obj X : Type vL) := by
    rfl
  have hy : (G.obj Y : Type vL) =
      ((linearLift (R := R) (G ⋙ forget (ModuleCat.{vL} R))).obj Y : Type vL) := by
    rfl
  simp only [ModuleCat.comp_apply]
  rw [linearLift_eqToHom_apply_carrier (hobj X) hx]
  rw [linearLift_eqToHom_apply_carrier (hobj Y).symm hy.symm]
  simp only [linearLift_map]
  cases hx
  cases hy
  rfl

/-- Addition on the lift is induced by the sum map and the product comparison isomorphism. -/
theorem linearLift_add {M : C} (x y : L.obj M) :
    x + y =
      L.map (sumHom M)
        ((asIso (prodComparison L M M)).inv
          ((Types.binaryProductIso (L.obj M) (L.obj M)).inv (x, y))) := rfl

/-- Scalar multiplication on the lift is induced by `r • 𝟙 M`. -/
theorem linearLift_smul {M : C} (r : R) (x : L.obj M) :
    r • x = L.map (r • 𝟙 M) x := rfl

/-- The zero of the lift is the image of the unique point of `L.obj 0`. -/
theorem linearLift_zero (M : C) :
    (0 : L.obj M) = L.map (0 : (0 : C) ⟶ M) (default : L.obj 0) := rfl

end CategoryTheory.Functor

variable {R : Type u} [CommRing R]

namespace FGModuleCat

/-- A finite-product-preserving functor on finitely generated modules that sends zero
to a singleton has a unique module-linear lift with the same underlying functor. -/
theorem existsUnique_linearLift (L : FGModuleCat.{v} R ⥤ Type v)
    [PreservesFiniteProducts L] [Unique (L.obj 0)] :
    ∃! F : FGModuleCat.{v} R ⥤ ModuleCat.{v} R,
      F.ModuleLinear R ∧ F ⋙ forget (ModuleCat.{v} R) = L := by
  refine ⟨CategoryTheory.Functor.linearLift L,
    ⟨inferInstance, CategoryTheory.Functor.linearLift_comp_forget L⟩, ?_⟩
  intro F hF
  letI : CategoryTheory.Functor.ModuleLinear R F := hF.1
  exact CategoryTheory.Functor.linearLift_unique L F hF.2

end FGModuleCat

namespace ModuleCat

/-- A finite-product-preserving functor on modules that sends zero to a singleton
has a unique module-linear lift with the same underlying functor. -/
theorem existsUnique_linearLift (L : ModuleCat.{v} R ⥤ Type v)
    [PreservesFiniteProducts L] [Unique (L.obj 0)] :
    ∃! F : ModuleCat.{v} R ⥤ ModuleCat.{v} R,
      F.ModuleLinear R ∧ F ⋙ forget (ModuleCat.{v} R) = L := by
  refine ⟨CategoryTheory.Functor.linearLift L,
    ⟨inferInstance, CategoryTheory.Functor.linearLift_comp_forget L⟩, ?_⟩
  intro F hF
  letI : CategoryTheory.Functor.ModuleLinear R F := hF.1
  exact CategoryTheory.Functor.linearLift_unique L F hF.2

end ModuleCat
