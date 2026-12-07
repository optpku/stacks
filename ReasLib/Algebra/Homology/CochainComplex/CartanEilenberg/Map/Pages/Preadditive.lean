module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Preadditive

/-!
# Additive computations for Cartan--Eilenberg page maps

The page-one complexes and page-two entries are functorial images of resolution maps.  This leaf
records their additive computations so spectral-sequence and comparison code can stay at the page
API rather than unfolding homology-map implementations.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryWithHomology B]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

namespace First

/-- First page-one maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero first page-one map"]
theorem pageOne_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (Map.zero : Map I J) F q = 0 := by
  change ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map (0 : I.bicomplex ⟶ J.bicomplex)) = 0
  rw [Functor.map_zero, Functor.map_zero]

/-- First page-one maps preserve addition. -/
@[simp, stacks 015J "additive first page-one map"]
theorem pageOne_add (f g : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (f + g) F q = pageOne f F q + pageOne g F q := by
  change ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map (f.hom + g.hom)) = _
  rw [Functor.map_add, Functor.map_add]

/-- First page-one maps preserve additive inverses. -/
@[simp]
theorem pageOne_neg (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (-f) F q = -pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_neg f

/-- First page-one maps preserve subtraction. -/
@[simp]
theorem pageOne_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (f - g) F q = pageOne f F q - pageOne g F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_sub f g

/-- First page-one maps preserve natural-number scalar multiplication. -/
@[simp]
theorem pageOne_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (n • f) F q = n • pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_nsmul n f

/-- First page-one maps preserve integer scalar multiplication. -/
@[simp]
theorem pageOne_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (n • f) F q = n • pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_zsmul n f

/-- First page-two maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero first page-two map"]
theorem pageTwo_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (Map.zero : Map I J) F p q = 0 := by
  change HomologicalComplex.homologyMap (pageOne (Map.zero : Map I J) F q) p = 0
  rw [pageOne_zero, HomologicalComplex.homologyMap_zero]

/-- First page-two maps preserve addition. -/
@[simp, stacks 015J "additive first page-two map"]
theorem pageTwo_add (f g : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (f + g) F p q = pageTwo f F p q + pageTwo g F p q := by
  change HomologicalComplex.homologyMap (pageOne (f + g) F q) p = _
  rw [pageOne_add, HomologicalComplex.homologyMap_add]

/-- First page-two maps preserve additive inverses. -/
@[simp]
theorem pageTwo_neg (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (-f) F p q = -pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_neg f

/-- First page-two maps preserve subtraction. -/
@[simp]
theorem pageTwo_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (f - g) F p q = pageTwo f F p q - pageTwo g F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_sub f g

/-- First page-two maps preserve natural-number scalar multiplication. -/
@[simp]
theorem pageTwo_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (n • f) F p q = n • pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_nsmul n f

/-- First page-two maps preserve integer scalar multiplication. -/
@[simp]
theorem pageTwo_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (n • f) F p q = n • pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_zsmul n f

end First

namespace Second

/-- Second page-one maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero second page-one map"]
theorem pageOne_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (Map.zero : Map I J) F q = 0 := by
  change (CategoryTheory.CochainComplex.rescaleDifferential.functor
      (C := B) (q.negOnePow : ℤ)).map
    (((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map (0 : I.bicomplex ⟶ J.bicomplex)))) = 0
  have hF : (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map
      (0 : I.bicomplex ⟶ J.bicomplex) = 0 := by
    ext p q
    simp
  rw [hF]
  have hH : ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map (0 : I.mapBicomplex F ⟶ J.mapBicomplex F)) = 0 := by
    ext p
    change HomologicalComplex.homologyMap
      (((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        (0 : I.mapBicomplex F ⟶ J.mapBicomplex F)).f p) q = 0
    rw [show ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        (0 : I.mapBicomplex F ⟶ J.mapBicomplex F)).f p = 0 by rfl,
      HomologicalComplex.homologyMap_zero]
  rw [hH]
  rfl

/-- Second page-one maps preserve addition. -/
@[simp, stacks 015J "additive second page-one map"]
theorem pageOne_add (f g : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (f + g) F q = pageOne f F q + pageOne g F q := by
  change (CategoryTheory.CochainComplex.rescaleDifferential.functor
      (C := B) (q.negOnePow : ℤ)).map
    (((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map (f.hom + g.hom)))) = _
  have hF : (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map (f.hom + g.hom) =
      (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom +
        (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom := by
    ext p q
    simp
  rw [hF]
  have hH : ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
      ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom +
          (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom)) =
      ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
        ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
          ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom)) +
      ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex (up ℤ)).map
        ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
          ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom)) := by
    ext p
    change HomologicalComplex.homologyMap
      (((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom +
          (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom)).f p) q = _
    rw [show ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
        ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom +
          (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom)).f p =
        ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
            ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map f.hom)).f p +
          ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map
            ((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).map g.hom)).f p by rfl]
    exact HomologicalComplex.homologyMap_add _ _ _
  rw [hH]
  rfl

/-- Second page-one maps preserve additive inverses. -/
@[simp]
theorem pageOne_neg (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (-f) F q = -pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_neg f

/-- Second page-one maps preserve subtraction. -/
@[simp]
theorem pageOne_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (f - g) F q = pageOne f F q - pageOne g F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_sub f g

/-- Second page-one maps preserve natural-number scalar multiplication. -/
@[simp]
theorem pageOne_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (n • f) F q = n • pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_nsmul n f

/-- Second page-one maps preserve integer scalar multiplication. -/
@[simp]
theorem pageOne_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] (q : ℤ) :
    pageOne (n • f) F q = n • pageOne f F q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageOne g F q)
    (fun g h => pageOne_add g h F q)).map_zsmul n f

/-- Second page-two maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero second page-two map"]
theorem pageTwo_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (Map.zero : Map I J) F p q = 0 := by
  change HomologicalComplex.homologyMap (pageOne (Map.zero : Map I J) F q) p = 0
  rw [pageOne_zero, HomologicalComplex.homologyMap_zero]

/-- Second page-two maps preserve addition. -/
@[simp, stacks 015J "additive second page-two map"]
theorem pageTwo_add (f g : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (f + g) F p q = pageTwo f F p q + pageTwo g F p q := by
  change HomologicalComplex.homologyMap (pageOne (f + g) F q) p = _
  rw [pageOne_add, HomologicalComplex.homologyMap_add]

/-- Second page-two maps preserve additive inverses. -/
@[simp]
theorem pageTwo_neg (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (-f) F p q = -pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_neg f

/-- Second page-two maps preserve subtraction. -/
@[simp]
theorem pageTwo_sub (f g : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (f - g) F p q = pageTwo f F p q - pageTwo g F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_sub f g

/-- Second page-two maps preserve natural-number scalar multiplication. -/
@[simp]
theorem pageTwo_nsmul (n : ℕ) (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (n • f) F p q = n • pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_nsmul n f

/-- Second page-two maps preserve integer scalar multiplication. -/
@[simp]
theorem pageTwo_zsmul (n : ℤ) (f : Map I J) (F : A ⥤ B) [F.Additive] (p q : ℤ) :
    pageTwo (n • f) F p q = n • pageTwo f F p q := by
  exact (AddMonoidHom.mk' (fun g : Map I J => pageTwo g F p q)
    (fun g h => pageTwo_add g h F p q)).map_zsmul n f

end Second

end CochainComplex.CartanEilenbergResolution.Map
