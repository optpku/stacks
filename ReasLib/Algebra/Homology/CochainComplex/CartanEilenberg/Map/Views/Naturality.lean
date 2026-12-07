module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Views.Rows

/-!
# Canonical naturality for views of Cartan--Eilenberg resolution maps

The cycles, image, and homology views commute with their canonical inclusions and projections.
The rowwise views also agree with evaluating the corresponding columnwise complexes through the
standard row comparison isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

/-- A cycles-column map commutes with the canonical cycles inclusion. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg cycles-column map"]
theorem cyclesColumn_iCycles (f : Map I J) (p : ℤ) :
    cyclesColumn f p ≫ J.bicomplex.iCycles p =
      I.bicomplex.iCycles p ≫ column f p := by
  exact HomologicalComplex.cyclesMap_i f.hom p

/-- An image-column map commutes with the canonical image inclusion. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg image-column map"]
theorem imageColumn_image_ι (f : Map I J) (p : ℤ) :
    imageColumn f p ≫ image.ι (J.bicomplex.d p (p + 1)) =
      image.ι (I.bicomplex.d p (p + 1)) ≫ column f (p + 1) := by
  exact image.map_ι (Arrow.homMk' (f.hom.f p) (f.hom.f (p + 1)) (f.hom.comm p (p + 1)))

/-- A homology-column map commutes with the canonical projection from cycles. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg homology-column map"]
theorem homologyColumn_homologyπ (f : Map I J) (p : ℤ) :
    I.bicomplex.homologyπ p ≫ homologyColumn f p =
      cyclesColumn f p ≫ J.bicomplex.homologyπ p := by
  exact HomologicalComplex.homologyπ_naturality f.hom p

/-- A row-cycles map commutes with the canonical cycles inclusion. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg row-cycles map"]
theorem cyclesRow_iCycles (f : Map I J) (q p : ℤ) :
    cyclesRow f q p ≫ (J.row q).iCycles p =
      (I.row q).iCycles p ≫ term f p q := by
  exact HomologicalComplex.cyclesMap_i (row f q) p

/-- A row-image map commutes with the canonical image inclusion. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg row-image map"]
theorem imageRow_image_ι (f : Map I J) (q p : ℤ) :
    imageRow f q p ≫ image.ι ((J.row q).d p (p + 1)) =
      image.ι ((I.row q).d p (p + 1)) ≫ term f (p + 1) q := by
  exact image.map_ι
    (Arrow.homMk' ((row f q).f p) ((row f q).f (p + 1)) ((row f q).comm p (p + 1)))

/-- A row-homology map commutes with the canonical projection from row cycles. -/
@[reassoc (attr := simp), stacks 015J "naturality of a Cartan-Eilenberg row-homology map"]
theorem homologyRow_homologyπ (f : Map I J) (q p : ℤ) :
    (I.row q).homologyπ p ≫ homologyRow f q p =
      cyclesRow f q p ≫ (J.row q).homologyπ p := by
  exact HomologicalComplex.homologyπ_naturality (row f q) p

/-- The row-cycles map agrees with the evaluated cycles-column map under the row comparison. -/
@[reassoc, stacks 015J "row-column compatibility of Cartan-Eilenberg cycles maps"]
theorem cyclesRow_comparison (f : Map I J) (q p : ℤ) :
    cyclesRow f q p ≫ (J.bicomplex.rowCyclesIso p q).hom =
      (I.bicomplex.rowCyclesIso p q).hom ≫ (cyclesColumn f p).f q := by
  exact CategoryTheory.ShortComplex.mapCyclesIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (CochainComplex A ℤ) (up ℤ) p).map f.hom)
    (HomologicalComplex.eval A (up ℤ) q)

/-- Inverse naturality of the row-cycles comparison. -/
@[reassoc, stacks 015J "inverse row-column compatibility of Cartan-Eilenberg cycles maps"]
theorem cyclesRow_comparison_inv_naturality (f : Map I J) (q p : ℤ) :
    (cyclesColumn f p).f q ≫ (J.bicomplex.rowCyclesIso p q).inv =
      (I.bicomplex.rowCyclesIso p q).inv ≫ cyclesRow f q p := by
  rw [← cancel_epi (I.bicomplex.rowCyclesIso p q).hom,
    ← cyclesRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Conjugating the evaluated cycles-column map by the row comparison recovers the row-cycles map.
-/
@[reassoc, stacks 015J "computation of Cartan-Eilenberg row-cycles maps"]
theorem cyclesRow_comparison_naturality_inv (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowCyclesIso p q).hom ≫ (cyclesColumn f p).f q ≫
        (J.bicomplex.rowCyclesIso p q).inv =
      cyclesRow f q p := by
  rw [← cyclesRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the row-cycles map by the inverse row comparison recovers the evaluated
cycles-column map. -/
@[reassoc, stacks 015J "target-map computation of Cartan-Eilenberg row-cycles maps"]
theorem cyclesRow_comparison_target_map (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowCyclesIso p q).inv ≫ cyclesRow f q p ≫
        (J.bicomplex.rowCyclesIso p q).hom =
      (cyclesColumn f p).f q := by
  rw [cyclesRow_comparison, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem rowImageIso_hom_image_ι
    (D : HomologicalComplex₂ A (up ℤ) (up ℤ)) (p q : ℤ) :
    (D.rowImageIso p (p + 1) q).hom ≫ (image.ι (D.d p (p + 1))).f q =
      image.ι ((D.flip.X q).d p (p + 1)) := by
  let h := (HomologicalComplex₂.flip_X_d D q p (p + 1)).trans
    (HomologicalComplex.eval_map A (up ℤ) q (D.d p (p + 1))).symm
  simp only [HomologicalComplex.rowImageIso, Iso.trans_hom, eqToIso_refl,
    Iso.refl_hom, Category.comp_id, Category.assoc]
  change (image.eqToIso h).hom ≫
    ((PreservesImage.iso (HomologicalComplex.eval A (up ℤ) q) (D.d p (p + 1))).hom ≫
      (HomologicalComplex.eval A (up ℤ) q).map (image.ι (D.d p (p + 1)))) = _
  exact (congrArg (fun g => (image.eqToIso h).hom ≫ g)
    (PreservesImage.hom_comp_map_image_ι (HomologicalComplex.eval A (up ℤ) q)
      (D.d p (p + 1)))).trans (image.eq_fac h).symm

set_option backward.isDefEq.respectTransparency false in
/-- The row-image map agrees with the evaluated image-column map under the row comparison. -/
@[reassoc, stacks 015J "row-column compatibility of Cartan-Eilenberg image maps"]
theorem imageRow_comparison (f : Map I J) (q p : ℤ) :
    imageRow f q p ≫ (J.bicomplex.rowImageIso p (p + 1) q).hom =
      (I.bicomplex.rowImageIso p (p + 1) q).hom ≫ (imageColumn f p).f q := by
  apply (cancel_mono ((image.ι (J.bicomplex.d p (p + 1))).f q)).1
  calc
    (imageRow f q p ≫ (J.bicomplex.rowImageIso p (p + 1) q).hom) ≫
        (image.ι (J.bicomplex.d p (p + 1))).f q =
        image.ι ((I.row q).d p (p + 1)) ≫ term f (p + 1) q := by
      rw [Category.assoc, rowImageIso_hom_image_ι, imageRow_image_ι]
    _ = ((I.bicomplex.rowImageIso p (p + 1) q).hom ≫ (imageColumn f p).f q) ≫
        (image.ι (J.bicomplex.d p (p + 1))).f q := by
      rw [Category.assoc, ← HomologicalComplex.comp_f, imageColumn_image_ι,
        HomologicalComplex.comp_f, ← Category.assoc, rowImageIso_hom_image_ι]

/-- Inverse naturality of the row-image comparison. -/
@[reassoc, stacks 015J "inverse row-column compatibility of Cartan-Eilenberg image maps"]
theorem imageRow_comparison_inv_naturality (f : Map I J) (q p : ℤ) :
    (imageColumn f p).f q ≫ (J.bicomplex.rowImageIso p (p + 1) q).inv =
      (I.bicomplex.rowImageIso p (p + 1) q).inv ≫ imageRow f q p := by
  rw [← cancel_epi (I.bicomplex.rowImageIso p (p + 1) q).hom,
    ← imageRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Conjugating the evaluated image-column map by the row comparison recovers the row-image map. -/
@[reassoc, stacks 015J "computation of Cartan-Eilenberg row-image maps"]
theorem imageRow_comparison_naturality_inv (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowImageIso p (p + 1) q).hom ≫ (imageColumn f p).f q ≫
        (J.bicomplex.rowImageIso p (p + 1) q).inv =
      imageRow f q p := by
  rw [← imageRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the row-image map by the inverse row comparison recovers the evaluated
image-column map. -/
@[reassoc, stacks 015J "target-map computation of Cartan-Eilenberg row-image maps"]
theorem imageRow_comparison_target_map (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowImageIso p (p + 1) q).inv ≫ imageRow f q p ≫
        (J.bicomplex.rowImageIso p (p + 1) q).hom =
      (imageColumn f p).f q := by
  rw [imageRow_comparison, Iso.inv_hom_id_assoc]

/-- The row-homology map agrees with the evaluated homology-column map under the row comparison. -/
@[reassoc, stacks 015J "row-column compatibility of Cartan-Eilenberg homology maps"]
theorem homologyRow_comparison (f : Map I J) (q p : ℤ) :
    homologyRow f q p ≫ (J.bicomplex.rowHomologyIso p q).hom =
      (I.bicomplex.rowHomologyIso p q).hom ≫ (homologyColumn f p).f q := by
  exact CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (CochainComplex A ℤ) (up ℤ) p).map f.hom)
    (HomologicalComplex.eval A (up ℤ) q)

/-- Inverse naturality of the row-homology comparison. -/
@[reassoc, stacks 015J "inverse row-column compatibility of Cartan-Eilenberg homology maps"]
theorem homologyRow_comparison_inv_naturality (f : Map I J) (q p : ℤ) :
    (homologyColumn f p).f q ≫ (J.bicomplex.rowHomologyIso p q).inv =
      (I.bicomplex.rowHomologyIso p q).inv ≫ homologyRow f q p := by
  rw [← cancel_epi (I.bicomplex.rowHomologyIso p q).hom,
    ← homologyRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Conjugating the evaluated homology-column map by the row comparison recovers the row-homology
map. -/
@[reassoc, stacks 015J "computation of Cartan-Eilenberg row-homology maps"]
theorem homologyRow_comparison_naturality_inv (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowHomologyIso p q).hom ≫ (homologyColumn f p).f q ≫
        (J.bicomplex.rowHomologyIso p q).inv =
      homologyRow f q p := by
  rw [← homologyRow_comparison_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the row-homology map by the inverse row comparison recovers the evaluated
homology-column map. -/
@[reassoc, stacks 015J "target-map computation of Cartan-Eilenberg row-homology maps"]
theorem homologyRow_comparison_target_map (f : Map I J) (q p : ℤ) :
    (I.bicomplex.rowHomologyIso p q).inv ≫ homologyRow f q p ≫
        (J.bicomplex.rowHomologyIso p q).hom =
      (homologyColumn f p).f q := by
  rw [homologyRow_comparison, Iso.inv_hom_id_assoc]

end CochainComplex.CartanEilenbergResolution.Map
