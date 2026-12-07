module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Factorisation through the negative term of a two-term complex

This file records the canonical filtration of a complex supported in degrees `-1` and `0`.
The maps are defined by the universal constructors for single complexes.  Exactness is checked
degreewise, and factorisation is obtained from the Yoneda exactness of the resulting
distinguished triangle.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits ZeroObject Abelian Preadditive
open DerivedCategory Pretriangulated

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cochain complex together with its (strict) support in degrees `-1` and `0`. -/
structure TwoTermComplex (C : Type u) [Category.{v} C] [Abelian C] where
  K : CochainComplex C ℤ
  isStrictlyLE : K.IsStrictlyLE 0
  isStrictlyGE : K.IsStrictlyGE (-1)

namespace TwoTermComplex

private theorem shortExact_id_zero (X : C) :
    (ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)).ShortExact := by
  refine { exact := ShortComplex.exact_of_f_is_kernel _ ?_
           mono_f := by infer_instance
           epi_g := (isZero_zero C).epi _ }
  exact KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨k, by simp⟩)

private theorem shortExact_zero_id (X : C) :
    (ShortComplex.mk (0 : 0 ⟶ X) (𝟙 X) (by simp)).ShortExact := by
  refine { exact := ShortComplex.exact_of_g_is_cokernel _ ?_
           mono_f := (isZero_zero C).mono _
           epi_g := by infer_instance }
  exact CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ⟨k, by simp⟩)

private theorem shortExact_zero_zero :
    (ShortComplex.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0) (by simp)).ShortExact := by
  refine { exact := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
           mono_f := (isZero_zero C).mono _
           epi_g := (isZero_zero C).epi _ }

private theorem shortExact_iso_zero {X Y : C} (f : X ⟶ Y) [IsIso f] :
    (ShortComplex.mk f (0 : Y ⟶ 0) (by simp)).ShortExact := by
  refine { exact := ShortComplex.exact_of_f_is_kernel _ ?_
           mono_f := by infer_instance
           epi_g := (isZero_zero C).epi _ }
  exact KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨k ≫ inv f, by simp⟩)

private theorem shortExact_zero_iso {X Y : C} (g : X ⟶ Y) [IsIso g] :
    (ShortComplex.mk (0 : 0 ⟶ X) g (by simp)).ShortExact := by
  refine { exact := ShortComplex.exact_of_g_is_cokernel _ ?_
           mono_f := (isZero_zero C).mono _
           epi_g := by infer_instance }
  exact CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ⟨inv g ≫ k, by simp⟩)

variable (T : TwoTermComplex C)

local instance : T.K.IsStrictlyLE 0 := T.isStrictlyLE
local instance : T.K.IsStrictlyGE (-1) := T.isStrictlyGE

/-- The inclusion of the degree-zero term into a two-term complex. -/
noncomputable def inclusion :
    (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (T.K.X 0) ⟶ T.K :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) (fun k hk => by
    change (0 : ℤ) + 1 = k at hk
    have hz : IsZero (T.K.X k) := T.K.isZero_of_isStrictlyLE 0 k (by omega)
    exact hz.eq_of_tgt _ _)

/-- The projection of a two-term complex onto its degree `-1` term. -/
noncomputable def projection :
    T.K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj (T.K.X (-1)) :=
  HomologicalComplex.mkHomToSingle (𝟙 _) (fun i hi => by
    change i + 1 = (-1 : ℤ) at hi
    have hz : IsZero (T.K.X i) := T.K.isZero_of_isStrictlyGE (-1) i (by omega)
    exact hz.eq_of_src _ _)

/-- The map to the negative single complex induced by a morphism out of the negative term. -/
noncomputable def mapToNegativeSingle (f : T.K.X (-1) ⟶ G) :
    T.K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj G :=
  HomologicalComplex.mkHomToSingle f (fun i hi => by
    change i + 1 = (-1 : ℤ) at hi
    have hz : IsZero (T.K.X i) := T.K.isZero_of_isStrictlyGE (-1) i (by omega)
    exact hz.eq_of_src _ _)

theorem inclusion_projection_zero : inclusion T ≫ projection T = 0 := by
  apply HomologicalComplex.hom_ext _ _
  intro i
  by_cases hi0 : i = 0
  · subst i
    apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
      (-1) (T.K.X (-1)) 0 (by norm_num)).eq_of_tgt
  · by_cases him1 : i = (-1 : ℤ)
    · subst i
      apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        0 (T.K.X 0) (-1) (by norm_num)).eq_of_src
    · apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
        0 (T.K.X 0) i hi0).eq_of_src

/-- The canonical short complex of the two-term filtration. -/
noncomputable def canonicalShortComplex :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (inclusion T) (projection T) (inclusion_projection_zero T)

/-- The canonical filtration is short exact.  This is the sole exactness obligation of the
two-term construction and is exposed as a named proposition for downstream developments. -/
theorem canonicalShortComplex_shortExact :
    (canonicalShortComplex T).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  by_cases hi0 : i = 0
  · subst i
    let S := (canonicalShortComplex T).map (HomologicalComplex.eval C (ComplexShape.up ℤ) 0)
    letI : IsIso S.f := by
      change IsIso ((inclusion T).f 0)
      dsimp [inclusion]
      simp only [HomologicalComplex.mkHomFromSingle_f]
      infer_instance
    refine { exact := ShortComplex.exact_of_f_is_kernel S ?_
             mono_f := by infer_instance
             epi_g := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
               (-1) (T.K.X (-1)) 0 (by norm_num)).epi _ }
    exact KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨k ≫ inv S.f, by simp⟩)
  · by_cases him1 : i = (-1 : ℤ)
    · subst i
      let S := (canonicalShortComplex T).map
        (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1))
      letI : IsIso S.g := by
        change IsIso ((projection T).f (-1))
        dsimp [projection]
        simp only [HomologicalComplex.mkHomToSingle_f]
        infer_instance
      refine { exact := ShortComplex.exact_of_g_is_cokernel S ?_
               mono_f := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ)
                 0 (T.K.X 0) (-1) (by norm_num)).mono _
               epi_g := by infer_instance }
      exact CokernelCofork.IsColimit.ofπ' _ _
        (fun k hk => ⟨inv S.g ≫ k, by simp⟩)
    · let S := (canonicalShortComplex T).map
        (HomologicalComplex.eval C (ComplexShape.up ℤ) i)
      have hX₂ : IsZero S.X₂ := by
        by_cases hlt : i < (-1 : ℤ)
        · exact T.K.isZero_of_isStrictlyGE (-1) i hlt
        · exact T.K.isZero_of_isStrictlyLE 0 i (by omega)
      refine { exact := ShortComplex.exact_of_isZero_X₂ S hX₂
               mono_f := ?_
               epi_g := ?_ }
      · apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (T.K.X 0) i hi0).mono
      · apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) (T.K.X (-1)) i him1).epi

/-- The distinguished triangle attached to the canonical filtration. -/
noncomputable def canonicalTriangle [HasDerivedCategory C] :
    Triangle (DerivedCategory C) :=
  DerivedCategory.triangleOfSES (canonicalShortComplex_shortExact T)

theorem canonicalTriangle_distinguished [HasDerivedCategory C]
    : canonicalTriangle T ∈ distTriang (DerivedCategory C) := by
  exact DerivedCategory.triangleOfSES_distinguished (canonicalShortComplex_shortExact T)

/-- The shift comparison used to identify a degree `-1` single complex with a degree-zero
single complex shifted by `1`.  Its inverse has the direction used in factorisation formulas. -/
noncomputable def negativeSingleShiftIso [HasDerivedCategory C] (G : C) :
    (DerivedCategory.singleFunctor C (-1 : ℤ)).obj G ⟶
      ((DerivedCategory.singleFunctor C 0).obj G)⟦(1 : ℤ)⟧ :=
  ((DerivedCategory.singleFunctors C).shiftIso (1 : ℤ) (-1 : ℤ) 0 (by norm_num)).inv.app G

end TwoTermComplex

namespace DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- Hom factorisation for a two-term complex.  The hypothesis says that the morphism vanishes
on the degree-zero inclusion; the conclusion gives the unique possible degree `-1` map after
the canonical shift comparison. -/
theorem twoTerm_hom_factorization (T : TwoTermComplex C) (G : C)
    (ξ : Q.obj T.K ⟶ ((singleFunctor C 0).obj G)⟦(1 : ℤ)⟧)
    (hξ : Q.map (TwoTermComplex.inclusion T) ≫ ξ = 0) :
    ∃ f : T.K.X (-1) ⟶ G,
      ξ = Q.map (TwoTermComplex.mapToNegativeSingle T f) ≫
        ((singleFunctors C).shiftIso (1 : ℤ) (-1 : ℤ) 0 (by norm_num)).inv.app G := by
  let hT := TwoTermComplex.canonicalTriangle_distinguished T
  have hzero : (TwoTermComplex.canonicalTriangle T).mor₁ ≫ ξ = 0 := by
    change Q.map (TwoTermComplex.inclusion T) ≫ ξ = 0
    exact hξ
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT ξ hzero
  let e := (singleFunctors C).shiftIso (1 : ℤ) (-1 : ℤ) 0 (by norm_num)
  change (singleFunctor C (-1)).obj (T.K.X (-1)) ⟶
    ((singleFunctor C 0).obj G)⟦(1 : ℤ)⟧ at g
  obtain ⟨f, hf⟩ := (singleFunctor C (-1)).map_surjective (g ≫ e.hom.app G)
  have hg' : g = (singleFunctor C (-1)).map f ≫ e.inv.app G := by
    apply (cancel_mono (e.hom.app G)).1
    rw [Category.assoc, Iso.inv_hom_id_app, comp_id]
    exact hf.symm
  have hcomp :
      Q.map (TwoTermComplex.mapToNegativeSingle T f) =
        Q.map (TwoTermComplex.projection T) ≫ (singleFunctor C (-1)).map f := by
    change Q.map (TwoTermComplex.mapToNegativeSingle T f) =
      Q.map (TwoTermComplex.projection T) ≫
        Q.map ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).map f)
    rw [← Q.map_comp]
    congr 1
    apply HomologicalComplex.to_single_hom_ext
    simp [TwoTermComplex.mapToNegativeSingle, TwoTermComplex.projection,
      HomologicalComplex.mkHomToSingle_f, HomologicalComplex.single_map_f_self,
      Category.assoc]
  refine ⟨f, ?_⟩
  calc
    ξ = Q.map (TwoTermComplex.projection T) ≫ g := hg
    _ = Q.map (TwoTermComplex.projection T) ≫
        ((singleFunctor C (-1)).map f ≫ e.inv.app G) := by
      congr 1
    _ = (Q.map (TwoTermComplex.projection T) ≫ (singleFunctor C (-1)).map f) ≫
        e.inv.app G := by exact (Category.assoc _ _ _).symm
    _ = Q.map (TwoTermComplex.mapToNegativeSingle T f) ≫ e.inv.app G := by
      congr 1
      exact hcomp.symm

end DerivedCategory

end CategoryTheory
