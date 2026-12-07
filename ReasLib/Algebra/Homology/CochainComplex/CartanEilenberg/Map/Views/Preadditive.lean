module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Naturality

/-!
# Additive computations for Cartan--Eilenberg map views

Columns, rows, bidegree terms, and the induced cycles/image/homology maps are all additive
projections of a resolution map.  This leaf exposes their computation rules without requiring
downstream files to unfold the underlying homological-complex constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

private theorem imageMap_ι {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex A c} (φ : C ⟶ D) (i j : ι) :
    HomologicalComplex.imageMap φ i j ≫ image.ι (D.d i j) =
      image.ι (C.d i j) ≫ φ.f j :=
  image.map_ι (Arrow.homMk' (φ.f i) (φ.f j) (φ.comm i j))

section Basic

/-- A column view sends the zero resolution map to zero. -/
@[simp, stacks 015J "zero column map of a Cartan-Eilenberg resolution"]
theorem column_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (p : ℤ) :
    column (zero : Map I J) p = 0 := by
  change (zero : Map I J).hom.f p = 0
  simp

/-- Column views preserve addition. -/
@[simp, stacks 015J "additive column map of a Cartan-Eilenberg resolution"]
theorem column_add (f g : Map I J) (p : ℤ) :
    column (f + g) p = column f p + column g p := by
  change (f + g).hom.f p = f.hom.f p + g.hom.f p
  simp

/-- Column views preserve additive inverses. -/
@[simp]
theorem column_neg (f : Map I J) (p : ℤ) :
    column (-f) p = -column f p := by
  change (-f).hom.f p = -f.hom.f p
  simp

/-- Column views preserve subtraction. -/
@[simp]
theorem column_sub (f g : Map I J) (p : ℤ) :
    column (f - g) p = column f p - column g p := by
  change (f - g).hom.f p = f.hom.f p - g.hom.f p
  simp

/-- Column views preserve natural-number scalar multiplication. -/
@[simp]
theorem column_nsmul (n : ℕ) (f : Map I J) (p : ℤ) :
    column (n • f) p = n • column f p := by
  change (n • f).hom.f p = n • f.hom.f p
  simp

/-- Column views preserve integer scalar multiplication. -/
@[simp]
theorem column_zsmul (n : ℤ) (f : Map I J) (p : ℤ) :
    column (n • f) p = n • column f p := by
  change (n • f).hom.f p = n • f.hom.f p
  simp

/-- A row view sends the zero resolution map to zero. -/
@[simp, stacks 015J "zero row map of a Cartan-Eilenberg resolution"]
theorem row_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (q : ℤ) :
    row (zero : Map I J) q = 0 := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (0 : I.bicomplex ⟶ J.bicomplex)).f q = 0
  rfl

/-- Row views preserve addition. -/
@[simp, stacks 015J "additive row map of a Cartan-Eilenberg resolution"]
theorem row_add (f g : Map I J) (q : ℤ) :
    row (f + g) q = row f q + row g q := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (f.hom + g.hom)).f q =
    ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q +
      ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f q
  rfl

/-- Row views preserve additive inverses. -/
@[simp]
theorem row_neg (f : Map I J) (q : ℤ) :
    row (-f) q = -row f q := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (-f.hom)).f q =
    -((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q
  rfl

/-- Row views preserve subtraction. -/
@[simp]
theorem row_sub (f g : Map I J) (q : ℤ) :
    row (f - g) q = row f q - row g q := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (f.hom - g.hom)).f q =
    ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q -
      ((flipFunctor A (up ℤ) (up ℤ)).map g.hom).f q
  rfl

/-- Row views preserve natural-number scalar multiplication. -/
@[simp]
theorem row_nsmul (n : ℕ) (f : Map I J) (q : ℤ) :
    row (n • f) q = n • row f q := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom)).f q =
    n • ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q
  rfl

/-- Row views preserve integer scalar multiplication. -/
@[simp]
theorem row_zsmul (n : ℤ) (f : Map I J) (q : ℤ) :
    row (n • f) q = n • row f q := by
  change ((flipFunctor A (up ℤ) (up ℤ)).map (n • f.hom)).f q =
    n • ((flipFunctor A (up ℤ) (up ℤ)).map f.hom).f q
  rfl

/-- A bidegree term view sends the zero resolution map to zero. -/
@[simp, stacks 015J "zero bidegree map of a Cartan-Eilenberg resolution"]
theorem term_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (p q : ℤ) :
    term (zero : Map I J) p q = 0 := by
  change ((zero : Map I J).hom.f p).f q = 0
  simp

/-- Bidegree term views preserve addition. -/
@[simp, stacks 015J "additive bidegree map of a Cartan-Eilenberg resolution"]
theorem term_add (f g : Map I J) (p q : ℤ) :
    term (f + g) p q = term f p q + term g p q := by
  change ((f + g).hom.f p).f q = (f.hom.f p).f q + (g.hom.f p).f q
  simp

/-- Bidegree term views preserve additive inverses. -/
@[simp]
theorem term_neg (f : Map I J) (p q : ℤ) :
    term (-f) p q = -term f p q := by
  change ((-f).hom.f p).f q = -((f.hom.f p).f q)
  simp

/-- Bidegree term views preserve subtraction. -/
@[simp]
theorem term_sub (f g : Map I J) (p q : ℤ) :
    term (f - g) p q = term f p q - term g p q := by
  change ((f - g).hom.f p).f q = (f.hom.f p).f q - (g.hom.f p).f q
  simp

/-- Bidegree term views preserve natural-number scalar multiplication. -/
@[simp]
theorem term_nsmul (n : ℕ) (f : Map I J) (p q : ℤ) :
    term (n • f) p q = n • term f p q := by
  change ((n • f).hom.f p).f q = n • ((f.hom.f p).f q)
  simp

/-- Bidegree term views preserve integer scalar multiplication. -/
@[simp]
theorem term_zsmul (n : ℤ) (f : Map I J) (p q : ℤ) :
    term (n • f) p q = n • term f p q := by
  change ((n • f).hom.f p).f q = n • ((f.hom.f p).f q)
  simp

end Basic

section Homology

/-- Horizontal cycles maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero horizontal cycles map of a Cartan-Eilenberg resolution"]
theorem cyclesColumn_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (p : ℤ) :
    cyclesColumn (zero : Map I J) p = 0 := by
  change HomologicalComplex.cyclesMap (0 : I.bicomplex ⟶ J.bicomplex) p = 0
  exact HomologicalComplex.cyclesMap_zero _ _ _

/-- Horizontal cycles maps preserve addition. -/
@[simp, stacks 015J "additive horizontal cycles map of a Cartan-Eilenberg resolution"]
theorem cyclesColumn_add (f g : Map I J) (p : ℤ) :
    cyclesColumn (f + g) p = cyclesColumn f p + cyclesColumn g p := by
  change HomologicalComplex.cyclesMap (f.hom + g.hom) p =
    HomologicalComplex.cyclesMap f.hom p + HomologicalComplex.cyclesMap g.hom p
  apply (cancel_mono (J.bicomplex.iCycles p)).1
  simp only [Preadditive.add_comp, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.add_f_apply, Preadditive.comp_add]

/-- Horizontal cycles maps preserve additive inverses. -/
@[simp]
theorem cyclesColumn_neg (f : Map I J) (p : ℤ) :
    cyclesColumn (-f) p = -cyclesColumn f p := by
  change HomologicalComplex.cyclesMap (-f.hom) p =
    -HomologicalComplex.cyclesMap f.hom p
  apply (cancel_mono (J.bicomplex.iCycles p)).1
  simp only [Preadditive.neg_comp, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.neg_f_apply, Preadditive.comp_neg]

/-- Horizontal cycles maps preserve subtraction. -/
@[simp]
theorem cyclesColumn_sub (f g : Map I J) (p : ℤ) :
    cyclesColumn (f - g) p = cyclesColumn f p - cyclesColumn g p := by
  change HomologicalComplex.cyclesMap (f.hom - g.hom) p =
    HomologicalComplex.cyclesMap f.hom p - HomologicalComplex.cyclesMap g.hom p
  apply (cancel_mono (J.bicomplex.iCycles p)).1
  simp only [Preadditive.sub_comp, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.sub_f_apply, Preadditive.comp_sub]

/-- Horizontal cycles maps preserve natural-number scalar multiplication. -/
@[simp]
theorem cyclesColumn_nsmul (n : ℕ) (f : Map I J) (p : ℤ) :
    cyclesColumn (n • f) p = n • cyclesColumn f p := by
  change HomologicalComplex.cyclesMap (n • f.hom) p =
    n • HomologicalComplex.cyclesMap f.hom p
  apply (cancel_mono (J.bicomplex.iCycles p)).1
  simp only [Preadditive.nsmul_comp, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.nsmul_f_apply, Preadditive.comp_nsmul]

/-- Horizontal cycles maps preserve integer scalar multiplication. -/
@[simp]
theorem cyclesColumn_zsmul (n : ℤ) (f : Map I J) (p : ℤ) :
    cyclesColumn (n • f) p = n • cyclesColumn f p := by
  change HomologicalComplex.cyclesMap (n • f.hom) p =
    n • HomologicalComplex.cyclesMap f.hom p
  apply (cancel_mono (J.bicomplex.iCycles p)).1
  simp only [Preadditive.zsmul_comp, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.zsmul_f_apply, Preadditive.comp_zsmul]

/-- Horizontal image maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero horizontal image map of a Cartan-Eilenberg resolution"]
theorem imageColumn_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (p : ℤ) :
    imageColumn (zero : Map I J) p = 0 := by
  change HomologicalComplex.imageMap (0 : I.bicomplex ⟶ J.bicomplex) p (p + 1) = 0
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [imageMap_ι,
    HomologicalComplex.zero_f_apply, comp_zero, zero_comp]

/-- Horizontal image maps preserve addition. -/
@[simp, stacks 015J "additive horizontal image map of a Cartan-Eilenberg resolution"]
theorem imageColumn_add (f g : Map I J) (p : ℤ) :
    imageColumn (f + g) p = imageColumn f p + imageColumn g p := by
  change HomologicalComplex.imageMap (f.hom + g.hom) p (p + 1) =
    HomologicalComplex.imageMap f.hom p (p + 1) +
      HomologicalComplex.imageMap g.hom p (p + 1)
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [Preadditive.add_comp, imageMap_ι,
    HomologicalComplex.add_f_apply, Preadditive.comp_add]

/-- Horizontal image maps preserve additive inverses. -/
@[simp]
theorem imageColumn_neg (f : Map I J) (p : ℤ) :
    imageColumn (-f) p = -imageColumn f p := by
  change HomologicalComplex.imageMap (-f.hom) p (p + 1) =
    -HomologicalComplex.imageMap f.hom p (p + 1)
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [Preadditive.neg_comp, imageMap_ι,
    HomologicalComplex.neg_f_apply, Preadditive.comp_neg]

/-- Horizontal image maps preserve subtraction. -/
@[simp]
theorem imageColumn_sub (f g : Map I J) (p : ℤ) :
    imageColumn (f - g) p = imageColumn f p - imageColumn g p := by
  change HomologicalComplex.imageMap (f.hom - g.hom) p (p + 1) =
    HomologicalComplex.imageMap f.hom p (p + 1) -
      HomologicalComplex.imageMap g.hom p (p + 1)
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [Preadditive.sub_comp, imageMap_ι,
    HomologicalComplex.sub_f_apply, Preadditive.comp_sub]

/-- Horizontal image maps preserve natural-number scalar multiplication. -/
@[simp]
theorem imageColumn_nsmul (n : ℕ) (f : Map I J) (p : ℤ) :
    imageColumn (n • f) p = n • imageColumn f p := by
  change HomologicalComplex.imageMap (n • f.hom) p (p + 1) =
    n • HomologicalComplex.imageMap f.hom p (p + 1)
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [Preadditive.nsmul_comp, imageMap_ι,
    HomologicalComplex.nsmul_f_apply, Preadditive.comp_nsmul]

/-- Horizontal image maps preserve integer scalar multiplication. -/
@[simp]
theorem imageColumn_zsmul (n : ℤ) (f : Map I J) (p : ℤ) :
    imageColumn (n • f) p = n • imageColumn f p := by
  change HomologicalComplex.imageMap (n • f.hom) p (p + 1) =
    n • HomologicalComplex.imageMap f.hom p (p + 1)
  apply (cancel_mono (image.ι (J.bicomplex.d p (p + 1)))).1
  simp only [Preadditive.zsmul_comp, imageMap_ι,
    HomologicalComplex.zsmul_f_apply, Preadditive.comp_zsmul]

/-- Horizontal homology maps send the zero resolution map to zero. -/
@[simp, stacks 015J "zero horizontal homology map of a Cartan-Eilenberg resolution"]
theorem homologyColumn_zero (I : CartanEilenbergResolution K)
    (J : CartanEilenbergResolution L) (p : ℤ) :
    homologyColumn (zero : Map I J) p = 0 := by
  change HomologicalComplex.homologyMap (0 : I.bicomplex ⟶ J.bicomplex) p = 0
  exact HomologicalComplex.homologyMap_zero _ _ _

/-- Horizontal homology maps preserve addition. -/
@[simp, stacks 015J "additive horizontal homology map of a Cartan-Eilenberg resolution"]
theorem homologyColumn_add (f g : Map I J) (p : ℤ) :
    homologyColumn (f + g) p = homologyColumn f p + homologyColumn g p := by
  change HomologicalComplex.homologyMap (f.hom + g.hom) p =
    HomologicalComplex.homologyMap f.hom p + HomologicalComplex.homologyMap g.hom p
  exact HomologicalComplex.homologyMap_add _ _ _

/-- Horizontal homology maps preserve additive inverses. -/
@[simp]
theorem homologyColumn_neg (f : Map I J) (p : ℤ) :
    homologyColumn (-f) p = -homologyColumn f p := by
  change HomologicalComplex.homologyMap (-f.hom) p =
    -HomologicalComplex.homologyMap f.hom p
  exact HomologicalComplex.homologyMap_neg _ _

/-- Horizontal homology maps preserve subtraction. -/
@[simp]
theorem homologyColumn_sub (f g : Map I J) (p : ℤ) :
    homologyColumn (f - g) p = homologyColumn f p - homologyColumn g p := by
  change HomologicalComplex.homologyMap (f.hom - g.hom) p =
    HomologicalComplex.homologyMap f.hom p - HomologicalComplex.homologyMap g.hom p
  exact HomologicalComplex.homologyMap_sub _ _ _

/-- Horizontal homology maps preserve natural-number scalar multiplication. -/
@[simp]
theorem homologyColumn_nsmul (n : ℕ) (f : Map I J) (p : ℤ) :
    homologyColumn (n • f) p = n • homologyColumn f p := by
  change (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map (n • f.hom) =
    n • (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map f.hom
  exact (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map_nsmul

/-- Horizontal homology maps preserve integer scalar multiplication. -/
@[simp]
theorem homologyColumn_zsmul (n : ℤ) (f : Map I J) (p : ℤ) :
    homologyColumn (n • f) p = n • homologyColumn f p := by
  change (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map (n • f.hom) =
    n • (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map f.hom
  exact (HomologicalComplex.homologyFunctor (CochainComplex A ℤ) (up ℤ) p).map_zsmul

end Homology

end CochainComplex.CartanEilenbergResolution.Map
