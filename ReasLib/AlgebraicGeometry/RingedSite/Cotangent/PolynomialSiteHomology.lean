module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.AlternatingConst
public import ReasLib.RingTheory.CotangentComplex.PolynomialSite
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.IsIso
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteVanishing
public import ReasLib.RingTheory.CotangentComplex.Comparison
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteTor

/-!
# Spectral-sequence comparison of `𝒥/𝒥²` with the cotangent complex

The degree-two spectral-sequence differential on `C_{B/A}` is an
isomorphism; `ker(d)` and `coker(d)` are constant on the surjective subcategory `C'_{B/A}`.
These give the identifications `H_n(C_{B/A}, 𝒥/𝒥²) ≅ H^{-n}(L_{B/A})` for `n ≥ 2` and
`H^{-2}(L_{B/A}) ≅ H_0(C_{B/A}, Tor_1^O(𝒥, underline{B}))`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra
open Algebra.PolynomialSite
open Algebra.CotangentComplex
open CommAlgCat.Over.Polynomial
open CommAlgCat.Over.Polynomial.Site
open scoped CategoryTheory

noncomputable section

universe u q q'

namespace Algebra

/-- The object property on polynomial arrows `P ⟶ B` of having a surjective structure map. -/
abbrev isSurjectiveOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ObjectProperty (PolynomialOver A B) :=
  fun X ↦ Function.Surjective (algebraToBase X).algebraMap

/-- Membership in `isSurjectiveOver` is surjectivity of the structure map `P ⟶ B`. -/
theorem isSurjectiveOver_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : PolynomialOver A B) :
    isSurjectiveOver A B X ↔ Function.Surjective (algebraToBase X).algebraMap :=
  Iff.rfl

/-- The full subcategory of polynomial arrows `P ⟶ B` with surjective structure map. -/
abbrev PolynomialOverSurjective (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (isSurjectiveOver A B).FullSubcategory

end Algebra

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived (PolynomialSite A B) (ModuleCat.{u} B))
  (HomotopyCategory.quasiIso ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
    (ComplexShape.up ℤ))]

/-- Derived lower-shriek homology of a sheaf of `B`-modules on `C_{B/A}` in cohomological
degree `k`. -/
def lowerShriekHomology (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (k : ℤ) :
    ModuleCat.{u} B :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B) k).obj
    (((DerivedCategory.singleFunctor ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)) ⋙
        Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).obj F)

/-- Unfolding `lowerShriekHomology` recovers homology of `Lπ!` of the degree-zero single
complex. -/
theorem lowerShriekHomology_eq (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (k : ℤ) :
    lowerShriekHomology A B F k =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) k).obj
        (((DerivedCategory.singleFunctor
            ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)) ⋙
          Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).obj F) :=
  rfl

/-- Restriction of a sheaf on `C_{B/A}` along the inclusion of the surjective subcategory
`C'_{B/A}`. -/
def restrictSurjective (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    ((PolynomialOverSurjective A B)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} B :=
  (isSurjectiveOver A B).ι.op.op ⋙ F

/-- Unfolding `restrictSurjective` recovers precomposition with the double-opposite inclusion. -/
theorem restrictSurjective_eq (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    restrictSurjective A B F = (isSurjectiveOver A B).ι.op.op ⋙ F :=
  rfl

/-- The spectral-sequence differential
`H_2(C_{B/A}, 𝒥/𝒥²) ⟶ H_0(C_{B/A}, Tor_1^O(𝒥, underline{B}))` is an isomorphism. -/
theorem conormalHomology_two_isIsomorphic_kernelTorHomology_zero :
    IsIsomorphic (lowerShriekHomology A B (conormalSheaf A B) (-2))
      (lowerShriekHomology A B (kernelTorSheaf A B 1) 0) :=
  sorry

/-- On the full subcategory `C'_{B/A}` of surjective polynomial arrows
`P ⟶ B`, the kernel of `d : 𝒥/𝒥² ⟶ Ω` is the constant sheaf on `H^{-1}(L_{B/A})`. -/
theorem kernel_conormalToOmega_restrict_isIsomorphic_const :
    IsIsomorphic (restrictSurjective A B (kernel (conormalToOmega A B)))
      ((Functor.const _).obj ((cotangentComplex A B).homology (-1))) :=
  sorry

/-- On the full subcategory `C'_{B/A}` of surjective polynomial arrows
`P ⟶ B`, the cokernel of `d : 𝒥/𝒥² ⟶ Ω` is the constant sheaf on `H^{-2}(L_{B/A})`. -/
theorem coker_conormalToOmega_restrict_isIsomorphic_const :
    IsIsomorphic (restrictSurjective A B (cokernel (conormalToOmega A B)))
      ((Functor.const _).obj ((cotangentComplex A B).homology (-2 : ℤ))) :=
  sorry

/-- The kernel of `d : 𝒥/𝒥² ⟶ Ω` on the whole site `C_{B/A}` has vanishing
higher homology. -/
theorem kernel_conormalToOmega_higherHomology_isZero {n : ℕ} (hn : 0 < n) :
    IsZero (lowerShriekHomology A B (kernel (conormalToOmega A B)) (-n : ℤ)) := by
  let R := asPolynomialSimplicial (standardHom A B) (standard_isPolynomial A B)
  let s := SSet.modelCategoryQuillen.I.rlp.splitEpi (standardHom_rlp A B)
  have hsurj (m : SimplexCategoryᵒᵖ) : isSurjectiveOver A B (R.obj m) := by
    intro y
    refine ⟨s.section_.app m y, ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.id m) y
  let V : SimplexCategoryᵒᵖ ⥤ ((PolynomialOverSurjective A B)ᵒᵖ)ᵒᵖ :=
    { obj m := Opposite.op (Opposite.op ⟨R.obj m, hsurj m⟩)
      map f := (ObjectProperty.homMk (R.map f)).op.op
      map_id m := by
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact ObjectProperty.hom_ext (isSurjectiveOver A B) (R.map_id m)
      map_comp f g := by
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        exact ObjectProperty.hom_ext (isSurjectiveOver A B) (R.map_comp f g) }
  let H := (cotangentComplex A B).homology (-1)
  obtain ⟨e⟩ := kernel_conormalToOmega_restrict_isIsomorphic_const A B
  let eS : (CosimplicialObject.Evaluation.simplicial (ModuleCat.{u} B)
        (standardCosimplicial A B)).obj (kernel (conormalToOmega A B)) ≅
        (SimplicialObject.const (ModuleCat.{u} B)).obj H :=
    Functor.isoWhiskerLeft V e
  let eC := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} B)).mapIso eS ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app H
  let eE := (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).mapIso eC
  obtain ⟨eL⟩ := lowerShriek_standard_eval_module_obj A B (kernel (conormalToOmega A B))
  apply ((ChainComplex.alternatingConst_exactAt H n (Nat.ne_of_gt hn)).isZero_homology).of_iso
  exact (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-n : ℤ)).mapIso eL ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-n : ℤ)).app _ ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ)
      (-n : ℤ)).mapIso eE ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat (by simp)

/-- The cokernel of `d : 𝒥/𝒥² ⟶ Ω` on the whole site `C_{B/A}` has vanishing
higher homology. -/
theorem coker_conormalToOmega_higherHomology_isZero {n : ℕ} (hn : 0 < n) :
    IsZero (lowerShriekHomology A B (cokernel (conormalToOmega A B)) (-n : ℤ)) :=
  sorry

end Algebra.PolynomialSite

namespace Algebra.CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]
variable [Functor.HasLeftDerivedFunctor
  (categoryOverPointColimitToDerived (PolynomialSite A B) (ModuleCat.{u} B))
  (HomotopyCategory.quasiIso ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)
    (ComplexShape.up ℤ))]

open Algebra.PolynomialSite

/-- The canonical map `H_n(C_{B/A}, 𝒥/𝒥²) ⟶ H_n(C_{B/A}, Ω)` induced by `conormalToOmega`. -/
def conormalToOmega_lowerShriekHomology (n : ℕ) :
    lowerShriekHomology A B (conormalSheaf A B) (-n : ℤ) ⟶
      lowerShriekHomology A B (omegaSheaf A B) (-n : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-n : ℤ)).map
    ((Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).map
      ((DerivedCategory.singleFunctor
          ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)).map (conormalToOmega A B)))

/-- The canonical map `conormalToOmega_lowerShriekHomology` is homology of `Lπ!` of the
degree-zero single complex on `conormalToOmega`. -/
theorem conormalToOmega_lowerShriekHomology_fac (n : ℕ) :
    conormalToOmega_lowerShriekHomology A B n =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-n : ℤ)).map
        ((Lπ![(PolynomialSite A B), (ModuleCat.{u} B)]).map
          ((DerivedCategory.singleFunctor
              ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) (0 : ℤ)).map
            (conormalToOmega A B))) :=
  rfl

/-- For `n ≥ 2`, the canonical map
`H_n(C_{B/A}, 𝒥/𝒥²) ⟶ H_n(C_{B/A}, Ω)` is an isomorphism. -/
theorem conormalToOmega_lowerShriekHomology_isIso {n : ℕ} (hn : 2 ≤ n) :
    IsIso (conormalToOmega_lowerShriekHomology A B n) := by
  let E := CosimplicialObject.Evaluation.cochainEvaluation
    (ModuleCat.{u} B) (standardCosimplicial A B)
  obtain ⟨e⟩ := lowerShriek_standard_eval_module A B
  let eH (k : ℤ) :=
    Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor (ModuleCat.{u} B) k) ≪≫
      Functor.associator E DerivedCategory.Q
        (DerivedCategory.homologyFunctor (ModuleCat.{u} B) k) ≪≫
      Functor.isoWhiskerLeft E
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) k)
  -- Evaluation preserves short exact sequences degree by degree, and extending
  -- a nonnegative chain complex by zero preserves short exact sequences.
  have hE (S : ShortComplex ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B))
      (hS : S.ShortExact) : (S.map E).ShortExact := by
    have hC : (S.map (CosimplicialObject.Evaluation.complex
        (ModuleCat.{u} B) (standardCosimplicial A B))).ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro m
      exact hS.map_of_exact
        ((evaluation (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)).obj
          (Opposite.op ((standardCosimplicial A B).obj (SimplexCategory.mk m))))
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro k
    let T := S.map (CosimplicialObject.Evaluation.complex
      (ModuleCat.{u} B) (standardCosimplicial A B))
    by_cases hk : ∃ m, ComplexShape.embeddingDownNat.f m = k
    · obtain ⟨m, hm⟩ := hk
      let eT : (S.map E).map (HomologicalComplex.eval (ModuleCat.{u} B)
          (ComplexShape.up ℤ) k) ≅
          T.map (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) m) :=
        ShortComplex.isoMk
          (T.X₁.extendXIso ComplexShape.embeddingDownNat hm)
          (T.X₂.extendXIso ComplexShape.embeddingDownNat hm)
          (T.X₃.extendXIso ComplexShape.embeddingDownNat hm)
          (by
            change (T.X₁.extendXIso ComplexShape.embeddingDownNat hm).hom ≫ T.f.f m =
              (HomologicalComplex.extendMap T.f ComplexShape.embeddingDownNat).f k ≫
                (T.X₂.extendXIso ComplexShape.embeddingDownNat hm).hom
            rw [HomologicalComplex.extendMap_f _ _ hm]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
          (by
            change (T.X₂.extendXIso ComplexShape.embeddingDownNat hm).hom ≫ T.g.f m =
              (HomologicalComplex.extendMap T.g ComplexShape.embeddingDownNat).f k ≫
                (T.X₃.extendXIso ComplexShape.embeddingDownNat hm).hom
            rw [HomologicalComplex.extendMap_f _ _ hm]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      exact ShortComplex.shortExact_of_iso eT.symm
        (hC.map_of_exact (HomologicalComplex.eval _ _ m))
    · have hz (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
          IsZero ((E.obj F).X k) :=
        HomologicalComplex.isZero_extend_X _ _ _ (by simpa only [not_exists] using hk)
      exact { exact := ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂)
              mono_f := (hz S.X₁).mono _
              epi_g := (hz S.X₃).epi _ }
  let f := conormalToOmega A B
  have hK (m : ℕ) (hm : 0 < m) :
      IsZero ((E.obj (kernel f)).homology (-m : ℤ)) :=
    (kernel_conormalToOmega_higherHomology_isZero A B hm).of_iso
      ((eH (-m : ℤ)).app (kernel f)).symm
  have hQ (m : ℕ) (hm : 0 < m) :
      IsZero ((E.obj (cokernel f)).homology (-m : ℤ)) :=
    (coker_conormalToOmega_higherHomology_isZero A B hm).of_iso
      ((eH (-m : ℤ)).app (cokernel f)).symm
  let S₁ := ShortComplex.cokernelSequence (kernel.ι f)
  let S₂ := ShortComplex.kernelSequence (cokernel.π f)
  have hS₁ : S₁.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact (kernel.ι f)
      mono_f := by dsimp [S₁, ShortComplex.cokernelSequence]; infer_instance }
  have hS₂ : S₂.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact (cokernel.π f)
      epi_g := by dsimp [S₂, ShortComplex.kernelSequence]; infer_instance }
  have hT₁ := hE S₁ hS₁
  have hT₂ := hE S₂ hS₂
  have hπ : IsIso (HomologicalComplex.homologyMap (E.map (Abelian.coimage.π f))
      (-n : ℤ)) := by
    have : Mono (HomologicalComplex.homologyMap (E.map (Abelian.coimage.π f))
        (-n : ℤ)) :=
      (hT₁.homology_exact₂ (-n : ℤ)).mono_g ((hK n (by omega)).eq_of_src _ _)
    have : Epi (HomologicalComplex.homologyMap (E.map (Abelian.coimage.π f))
        (-n : ℤ)) :=
      (hT₁.homology_exact₃ (-n : ℤ) (-((n - 1 : ℕ) : ℤ)) (by
        change (-n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ)
        omega)).epi_f ((hK (n - 1) (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hι : IsIso (HomologicalComplex.homologyMap (E.map (Abelian.image.ι f))
      (-n : ℤ)) := by
    have : Mono (HomologicalComplex.homologyMap (E.map (Abelian.image.ι f))
        (-n : ℤ)) :=
      (hT₂.homology_exact₁ (-((n + 1 : ℕ) : ℤ)) (-n : ℤ) (by
        change (-((n + 1 : ℕ) : ℤ)) + 1 = -n
        omega)).mono_g ((hQ (n + 1) (by omega)).eq_of_src _ _)
    have : Epi (HomologicalComplex.homologyMap (E.map (Abelian.image.ι f))
        (-n : ℤ)) :=
      (hT₂.homology_exact₂ (-n : ℤ)).epi_f ((hQ n (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  have hf : IsIso ((E ⋙ HomologicalComplex.homologyFunctor
      (ModuleCat.{u} B) (ComplexShape.up ℤ) (-n : ℤ)).map f) := by
    letI : IsIso ((E ⋙ HomologicalComplex.homologyFunctor
        (ModuleCat.{u} B) (ComplexShape.up ℤ) (-n : ℤ)).map (Abelian.coimage.π f)) := hπ
    letI : IsIso ((E ⋙ HomologicalComplex.homologyFunctor
        (ModuleCat.{u} B) (ComplexShape.up ℤ) (-n : ℤ)).map (Abelian.image.ι f)) := hι
    rw [← Abelian.coimage_image_factorisation f]
    simp only [Functor.map_comp]
    infer_instance
  exact (NatIso.isIso_map_iff (eH (-n : ℤ)) f).2 hf

/-- For `n ≥ 2`, the homology `H_n(C_{B/A}, 𝒥/𝒥²)` identifies with `H^{-n}(L_{B/A})`. -/
theorem conormalHomology_isIsomorphic_cotangentHomology {n : ℕ} (hn : 2 ≤ n) :
    IsIsomorphic (lowerShriekHomology A B (conormalSheaf A B) (-n : ℤ))
      ((cotangentComplex A B).homology (-n : ℤ)) := by
  letI := conormalToOmega_lowerShriekHomology_isIso A B hn
  obtain ⟨e⟩ := lowerShriek_omega A B
  exact ⟨asIso (conormalToOmega_lowerShriekHomology A B n) ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-n : ℤ)).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-n : ℤ)).app
        (cotangentComplex A B)⟩

/-- Degree-minus-two cotangent homology is isomorphic to degree-zero lower-shriek homology
of the first Tor sheaf of the kernel ideal. -/
theorem cotangentHomology_negTwo_isIsomorphic_kernelTorHomology_zero :
    IsIsomorphic ((cotangentComplex A B).homology (-2))
      (lowerShriekHomology A B (kernelTorSheaf A B 1) 0) := by
  obtain ⟨e⟩ := conormalHomology_isIsomorphic_cotangentHomology A B (n := 2) (by decide)
  obtain ⟨e'⟩ := conormalHomology_two_isIsomorphic_kernelTorHomology_zero A B
  exact ⟨e.symm ≪≫ e'⟩

end Algebra.CotangentComplex
