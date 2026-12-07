module

public import ReasLib.Algebra.Homology.HomologicalComplex.Image
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Rowwise homology objects of a double complex

Evaluation at a row commutes canonically with cycles, differential images, and homology.  This
file packages those comparison isomorphisms and the maps induced by a morphism into a row of a
double complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w₁ w₂

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I₁ : Type w₁} {I₂ : Type w₂} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

/-- Cycles of a row are canonically the corresponding component of the cycles complex. -/
noncomputable def rowCyclesIso (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q : I₂) :
    ((HomologicalComplex₂.flip D).X q).cycles i ≅ (D.cycles i).X q :=
  (D.sc i).mapCyclesIso (HomologicalComplex.eval C c₂ q)

/-- The image of a differential in a row is canonically the corresponding component of the
image complex. -/
noncomputable def rowImageIso (D : HomologicalComplex₂ C c₁ c₂) (i j : I₁) (q : I₂) :
    image (((HomologicalComplex₂.flip D).X q).d i j) ≅ (image (D.d i j)).X q :=
  image.eqToIso ((HomologicalComplex₂.flip_X_d D q i j).trans
      (HomologicalComplex.eval_map C c₂ q (D.d i j)).symm) ≪≫
    CategoryTheory.PreservesImage.iso
      (HomologicalComplex.eval C c₂ q) (D.d i j) ≪≫
    (eqToIso (HomologicalComplex.eval_obj C c₂ q (image (D.d i j))) :
      (HomologicalComplex.eval C c₂ q).obj (image (D.d i j)) ≅
        (image (D.d i j)).X q)

/-- Homology of a row is canonically the corresponding component of the homology complex. -/
noncomputable def rowHomologyIso (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q : I₂) :
    ((HomologicalComplex₂.flip D).X q).homology i ≅ (D.homology i).X q :=
  (D.sc i).mapHomologyIso (HomologicalComplex.eval C c₂ q)

/-- The map on cycles induced by a morphism from a complex to a row of a double complex. -/
noncomputable def rowCyclesMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    K.cycles i ⟶ (D.cycles i).X q :=
  HomologicalComplex.cyclesMap φ i ≫ (D.rowCyclesIso i q).hom

/-- The map on differential images induced by a morphism from a complex to a row of a double
complex. -/
noncomputable def rowImageMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁) :
    image (K.d i j) ⟶ (image (D.d i j)).X q :=
  HomologicalComplex.imageMap φ i j ≫ (D.rowImageIso i j q).hom

/-- The map on homology induced by a morphism from a complex to a row of a double complex. -/
noncomputable def rowHomologyMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    K.homology i ⟶ (D.homology i).X q :=
  HomologicalComplex.homologyMap φ i ≫ (D.rowHomologyIso i q).hom

/-- The rowwise cycles map is characterized by the inclusion into the corresponding term. -/
@[reassoc (attr := simp)]
theorem rowCyclesMap_iCycles (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    D.rowCyclesMap φ i ≫ (D.iCycles i).f q = K.iCycles i ≫ φ.f i := by
  dsimp [rowCyclesMap, rowCyclesIso]
  rw [Category.assoc]
  erw [(D.sc i).mapCyclesIso_hom_iCycles (HomologicalComplex.eval C c₂ q)]
  exact HomologicalComplex.cyclesMap_i φ i

set_option backward.isDefEq.respectTransparency false in
/-- The row-image comparison preserves the canonical inclusion of the image. -/
@[reassoc (attr := simp)]
theorem rowImageIso_hom_image_ι (D : HomologicalComplex₂ C c₁ c₂)
    (i j : I₁) (q : I₂) :
    (D.rowImageIso i j q).hom ≫ (image.ι (D.d i j)).f q =
      image.ι ((D.flip.X q).d i j) := by
  unfold rowImageIso
  erw [Iso.trans_hom, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.assoc, PreservesImage.hom_comp_map_image_ι]
  exact (image.eq_fac _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Factoring a differential through its image commutes with the rowwise image map. -/
@[reassoc (attr := simp)]
theorem factorThruImage_rowImageMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁) :
    factorThruImage (K.d i j) ≫ D.rowImageMap φ i j =
      φ.f i ≫ (factorThruImage (D.d i j)).f q := by
  apply (cancel_mono ((image.ι (D.d i j)).f q)).1
  simp only [rowImageMap, Category.assoc, rowImageIso_hom_image_ι]
  rw [show imageMap φ i j ≫ image.ι ((D.flip.X q).d i j) =
      image.ι (K.d i j) ≫ φ.f j from image.map_ι _]
  rw [← Category.assoc, image.fac, ← comp_f, image.fac]
  exact (φ.comm i j).symm

/-- The rowwise image map commutes with the inclusion of the image. -/
@[reassoc (attr := simp)]
theorem rowImageMap_image_ι (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁) :
    D.rowImageMap φ i j ≫ (image.ι (D.d i j)).f q =
      image.ι (K.d i j) ≫ φ.f j := by
  dsimp only [rowImageMap]
  rw [Category.assoc, rowImageIso_hom_image_ι]
  exact image.map_ι _

set_option backward.isDefEq.respectTransparency false in
/-- Passing from cycles to homology commutes with the rowwise homology map. -/
@[reassoc (attr := simp)]
theorem homologyπ_rowHomologyMap (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    K.homologyπ i ≫ D.rowHomologyMap φ i =
      D.rowCyclesMap φ i ≫ (D.homologyπ i).f q := by
  dsimp only [rowHomologyMap, rowCyclesMap]
  rw [← Category.assoc, homologyπ_naturality]
  simp only [Category.assoc]
  apply congrArg (HomologicalComplex.cyclesMap φ i ≫ ·)
  let S := D.sc i
  let F := HomologicalComplex.eval C c₂ q
  change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
    (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
  rw [S.leftHomologyData.mapHomologyIso_eq F]
  erw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
    ShortComplex.LeftHomologyData.homologyIso_leftHomologyData,
    Iso.symm_inv, Category.assoc, ← F.map_comp]
  rfl

/-- A rowwise cycles map is uniquely determined by its composite with the cycles inclusion. -/
theorem rowCyclesMap_unique (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁)
    (g : K.cycles i ⟶ (D.cycles i).X q)
    (hg : g ≫ (D.iCycles i).f q = K.iCycles i ≫ φ.f i) :
    g = D.rowCyclesMap φ i := by
  apply (cancel_mono ((D.iCycles i).f q)).1
  rw [hg, rowCyclesMap_iCycles]

/-- A rowwise image map is uniquely determined by its composite with the image inclusion. -/
theorem rowImageMap_unique (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁)
    (g : image (K.d i j) ⟶ (image (D.d i j)).X q)
    (hg : g ≫ (image.ι (D.d i j)).f q = image.ι (K.d i j) ≫ φ.f j) :
    g = D.rowImageMap φ i j := by
  apply (cancel_mono ((image.ι (D.d i j)).f q)).1
  rw [hg, rowImageMap_image_ι]

/-- A rowwise homology map is uniquely determined by its precomposition with the homology
projection. -/
theorem rowHomologyMap_unique (D : HomologicalComplex₂ C c₁ c₂)
    {K : HomologicalComplex C c₁} {q : I₂}
    (φ : K ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁)
    (g : K.homology i ⟶ (D.homology i).X q)
    (hg : K.homologyπ i ≫ g = D.rowCyclesMap φ i ≫ (D.homologyπ i).f q) :
    g = D.rowHomologyMap φ i := by
  apply (cancel_epi (K.homologyπ i)).1
  rw [hg]
  exact (homologyπ_rowHomologyMap D φ i).symm

/-- Rowwise cycles maps are natural under precomposition of the source complex. -/
@[reassoc (attr := simp)]
theorem rowCyclesMap_comp (D : HomologicalComplex₂ C c₁ c₂)
    {K L : HomologicalComplex C c₁} {q : I₂}
    (ψ : K ⟶ L) (φ : L ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    D.rowCyclesMap (ψ ≫ φ) i =
      HomologicalComplex.cyclesMap ψ i ≫ D.rowCyclesMap φ i := by
  simp [rowCyclesMap, HomologicalComplex.cyclesMap_comp, Category.assoc]

/-- Rowwise image maps are natural under precomposition of the source complex. -/
@[reassoc (attr := simp)]
theorem rowImageMap_comp (D : HomologicalComplex₂ C c₁ c₂)
    {K L : HomologicalComplex C c₁} {q : I₂}
    (ψ : K ⟶ L) (φ : L ⟶ (HomologicalComplex₂.flip D).X q) (i j : I₁) :
    D.rowImageMap (ψ ≫ φ) i j =
      HomologicalComplex.imageMap ψ i j ≫ D.rowImageMap φ i j := by
  let a := Arrow.homMk' (ψ.f i) (ψ.f j) (ψ.comm i j)
  let b := Arrow.homMk' (φ.f i) (φ.f j) (φ.comm i j)
  change image.map (a ≫ b) ≫ (D.rowImageIso i j q).hom =
    image.map a ≫ image.map b ≫ (D.rowImageIso i j q).hom
  exact (congrArg (· ≫ (D.rowImageIso i j q).hom) (image.map_comp a b)).trans
    (Category.assoc _ _ _)

/-- Rowwise homology maps are natural under precomposition of the source complex. -/
@[reassoc (attr := simp)]
theorem rowHomologyMap_comp (D : HomologicalComplex₂ C c₁ c₂)
    {K L : HomologicalComplex C c₁} {q : I₂}
    (ψ : K ⟶ L) (φ : L ⟶ (HomologicalComplex₂.flip D).X q) (i : I₁) :
    D.rowHomologyMap (ψ ≫ φ) i =
      HomologicalComplex.homologyMap ψ i ≫ D.rowHomologyMap φ i := by
  simp [rowHomologyMap, HomologicalComplex.homologyMap_comp, Category.assoc]

/-- The row-homology comparison commutes with the differential in the other direction. -/
@[reassoc]
theorem rowHomologyIso_hom_d
    (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q r : I₂)
    (hqr : c₂.Rel q r) :
    (D.rowHomologyIso i q).hom ≫ (D.homology i).d q r =
      HomologicalComplex.homologyMap (D.flip.d q r) i ≫
        (D.rowHomologyIso i r).hom := by
  let δ : HomologicalComplex.eval C c₂ q ⟶ HomologicalComplex.eval C c₂ r :=
    { app := fun K => K.d q r
      naturality := fun K L f => f.comm q r }
  change ((D.sc i).mapHomologyIso (HomologicalComplex.eval C c₂ q)).hom ≫
      δ.app (D.sc i).homology =
    ShortComplex.homologyMap ((D.sc i).mapNatTrans δ) ≫
      ((D.sc i).mapHomologyIso (HomologicalComplex.eval C c₂ r)).hom
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Taking row homology and then varying the row is canonically the homology complex in the
first direction of the original double complex. -/
noncomputable def rowHomologyComplexIso
    (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) :
    ((HomologicalComplex.homologyFunctor C c₁ i).mapHomologicalComplex c₂).obj D.flip ≅
      D.homology i :=
  HomologicalComplex.Hom.isoOfComponents
    (D.rowHomologyIso i) (D.rowHomologyIso_hom_d i)

/-- The row-homology complex comparison evaluates to `rowHomologyIso`. -/
@[simp]
theorem rowHomologyComplexIso_hom_f
    (D : HomologicalComplex₂ C c₁ c₂) (i : I₁) (q : I₂) :
    (D.rowHomologyComplexIso i).hom.f q = (D.rowHomologyIso i q).hom := by
  rfl

end HomologicalComplex
