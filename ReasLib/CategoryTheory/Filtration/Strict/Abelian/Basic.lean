module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.Exact
public import ReasLib.CategoryTheory.Filtration.Functors
public import ReasLib.CategoryTheory.Filtration.Induced
public import ReasLib.CategoryTheory.Filtration.Strict
public import ReasLib.CategoryTheory.Filtration.Category
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic Abelian Constructions for Filtered Objects

This file owns the canonical filtered coimage-image comparison and its graded exact rows.
The generic induced-subobject and quotient-filtered-object constructions live in
`ReasLib.CategoryTheory.Filtration.Induced`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject

section SubobjectGraded

variable (A : DecreasingFilteredObject C) [Abelian C] (X : Subobject A.obj)

namespace Subobject.Graded

/-- The canonical graded-piece row associated to a filtered subobject and its quotient. -/
def shortComplex (p : ℤ) : ShortComplex C :=
  ShortComplex.mk
    (Hom.gradedPieceMap (A.subobjectι X) p)
    (Hom.gradedPieceMap (Subobject.quotientπ A X) p)
    (Hom.gradedPieceMap_comp_zero (A.subobjectι X) (Subobject.quotientπ A X)
      (Subobject.subobjectι_comp_quotientπ A X) p)

set_option backward.isDefEq.respectTransparency false in
/-- The map from a stage to its quotient-filtered stage is epic. -/
theorem stage_epi (p : ℤ) : Epi ((Subobject.quotientπ A X).stageMap p) := by
  let F := CategoryTheory.Subobject.imageFactorisation (cokernel.π X.arrow)
    (A.filtration.stage p)
  have he : (Subobject.quotientπ A X).stageMap p = F.F.e := by
    apply (cancel_mono ((Subobject.quotient A X).filtration.stage p).arrow).1
    exact (Hom.stageMap_arrow (Subobject.quotientπ A X) p).trans F.F.fac.symm
  rw [he]
  change Epi (factorThruImage ((A.filtration.stage p).arrow ≫ cokernel.π X.arrow) ≫
    (CategoryTheory.Subobject.existsIsoImage (cokernel.π X.arrow)
      (A.filtration.stage p)).inv)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inclusion of the induced filtration has monic graded pieces. -/
theorem mono (p : ℤ) : Mono (Hom.gradedPieceMap (A.subobjectι X) p) := by
  have hstage (q : ℤ) :
      IsPullback ((A.subobjectι X).stageMap q) ((A.subobject X).filtration.stage q).arrow
        (A.filtration.stage q).arrow X.arrow := by
    have heq : (A.subobjectι X).stageMap q =
        CategoryTheory.Subobject.pullbackπ X.arrow (A.filtration.stage q) := by
      apply (cancel_mono (A.filtration.stage q).arrow).1
      exact (Hom.stageMap_arrow (A.subobjectι X) q).trans
        (CategoryTheory.Subobject.isPullback X.arrow (A.filtration.stage q)).w.symm
    rw [heq]
    exact CategoryTheory.Subobject.isPullback X.arrow (A.filtration.stage q)
  have houter : IsPullback ((A.subobjectι X).stageMap (p + 1))
      ((A.subobject X).filtration.succInclusion p ≫
        ((A.subobject X).filtration.stage p).arrow)
      (A.filtration.succInclusion p ≫ (A.filtration.stage p).arrow) X.arrow := by
    rw [DecreasingFiltration.succInclusion_arrow, DecreasingFiltration.succInclusion_arrow]
    exact hstage (p + 1)
  have hsquare := IsPullback.of_bot houter
    (Hom.succInclusion_naturality (A.subobjectι X) p).symm (hstage p)
  exact Abelian.mono_cokernel_map_of_isPullback hsquare.flip

set_option backward.isDefEq.respectTransparency false in
/-- The associated-graded quotient row is exact, using actual stage lifts and refinements. -/
theorem exact (p : ℤ) : (shortComplex A X p).Exact := by
  let U := A.subobject X
  let Q := Subobject.quotient A X
  let j := A.subobjectι X
  let q := Subobject.quotientπ A X
  haveI : ∀ k : ℤ, Epi (q.stageMap k) := fun k ↦ stage_epi A X k
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T z hz
  obtain ⟨T₁, e₁, he₁, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π (A.filtration.succInclusion p)) z
  have hxq : (x ≫ q.stageMap p) ≫ cokernel.π (Q.filtration.succInclusion p) = 0 := by
    have hcomm : cokernel.π (A.filtration.succInclusion p) ≫ Hom.gradedPieceMap q p =
        q.stageMap p ≫ cokernel.π (Q.filtration.succInclusion p) := by
      simp only [Hom.gradedPieceMap, cokernel.π_desc]
      rfl
    rw [Category.assoc, ← hcomm, ← Category.assoc, ← hx, Category.assoc]
    change e₁ ≫ (z ≫ Hom.gradedPieceMap q p) = 0
    change z ≫ Hom.gradedPieceMap q p = 0 at hz
    rw [hz, comp_zero]
  let y := (ShortComplex.exact_cokernel (Q.filtration.succInclusion p)).lift
    (x ≫ q.stageMap p) hxq
  have hy : y ≫ Q.filtration.succInclusion p = x ≫ q.stageMap p :=
    (ShortComplex.exact_cokernel (Q.filtration.succInclusion p)).lift_f _ _
  obtain ⟨T₂, e₂, he₂, t, ht⟩ := surjective_up_to_refinements_of_epi (q.stageMap (p + 1)) y
  let d := e₂ ≫ x - t ≫ A.filtration.succInclusion p
  have hd : d ≫ q.stageMap p = 0 := by
    dsimp only [d]
    rw [Preadditive.sub_comp, sub_eq_zero]
    have hn : A.filtration.succInclusion p ≫ q.stageMap p =
        q.stageMap (p + 1) ≫ Q.filtration.succInclusion p :=
      Hom.succInclusion_naturality q p
    calc
      (e₂ ≫ x) ≫ q.stageMap p = e₂ ≫ (y ≫ Q.filtration.succInclusion p) := by
        rw [Category.assoc, hy]
      _ = (t ≫ q.stageMap (p + 1)) ≫ Q.filtration.succInclusion p := by
        rw [← Category.assoc, ht]
      _ = (t ≫ A.filtration.succInclusion p) ≫ q.stageMap p := by
        rw [Category.assoc, ← hn, ← Category.assoc]
  have hdX : (d ≫ (A.filtration.stage p).arrow) ≫ cokernel.π X.arrow = 0 := by
    rw [Category.assoc]
    change d ≫ ((A.filtration.stage p).arrow ≫ q.hom) = 0
    rw [← Hom.stageMap_arrow, ← Category.assoc, hd, zero_comp]
  let a := (ShortComplex.exact_cokernel X.arrow).lift
    (d ≫ (A.filtration.stage p).arrow) hdX
  have ha : a ≫ X.arrow = d ≫ (A.filtration.stage p).arrow :=
    (ShortComplex.exact_cokernel X.arrow).lift_f _ _
  let u := (CategoryTheory.Subobject.isPullback X.arrow (A.filtration.stage p)).lift
    d a ha.symm
  have hu : u ≫ j.stageMap p = d := by
    apply (cancel_mono (A.filtration.stage p).arrow).1
    rw [Category.assoc, Hom.stageMap_arrow]
    change u ≫ ((U.filtration.stage p).arrow ≫ X.arrow) = _
    rw [← Category.assoc]
    erw [(CategoryTheory.Subobject.isPullback X.arrow (A.filtration.stage p)).lift_snd]
    exact ha
  refine ⟨T₂, e₂ ≫ e₁, inferInstance,
    u ≫ cokernel.π (U.filtration.succInclusion p), ?_⟩
  change (e₂ ≫ e₁) ≫ z =
    (u ≫ cokernel.π (U.filtration.succInclusion p)) ≫ Hom.gradedPieceMap j p
  rw [Category.assoc, hx]
  dsimp only [U]
  simp only [Hom.gradedPieceMap, cokernel.map, cokernel.π_desc, Category.assoc]
  rw [← Category.assoc u, hu]
  dsimp only [d]
  simp only [Preadditive.sub_comp, Category.assoc, cokernel.condition, comp_zero,
    sub_zero]

/-- The associated-graded sequence of an induced subobject filtration and its quotient is short
exact in every degree. -/
@[stacks 05SP]
theorem shortExact (p : ℤ) :
    (shortComplex A X p).ShortExact := by
  haveI : Mono (shortComplex A X p).f := mono A X p
  haveI : Epi ((Subobject.quotientπ A X).stageMap p) := stage_epi A X p
  haveI : Epi (shortComplex A X p).g := by
    change Epi (cokernel.desc _
      ((Subobject.quotientπ A X).stageMap p ≫ cokernel.π _) _)
    infer_instance
  exact ⟨exact A X p⟩

end Subobject.Graded

end SubobjectGraded

end DecreasingFilteredObject

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

/-! ## Filtered coimages and images -/

/-- The filtered coimage, with quotient filtration induced from the source. -/
abbrev coimage (f : A ⟶ B) : DecreasingFilteredObject C :=
  { obj := Abelian.coimage f.hom
    filtration := A.filtration.quotient (Abelian.coimage.π f.hom) }

/-- The filtered image, obtained by transporting the induced filtration on the image subobject to
the canonical abelian image object. -/
abbrev image (f : A ⟶ B) : DecreasingFilteredObject C :=
  (B.subobject (imageSubobject f.hom)).ofIso
    (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm)

omit [Abelian C] in
set_option backward.isDefEq.respectTransparency false in
/-- A factorization of the stages descends through their canonical image factorization. -/
theorem quotient_factors [HasImages C] [HasImageMaps C] {X Y Z : C} (S : Subobject X) (T : Subobject Z)
    (q : X ⟶ Y) (r : Y ⟶ Z) (h : T.Factors (S.arrow ≫ q ≫ r)) :
    T.Factors (((Subobject.«exists» q).obj S).arrow ≫ r) := by
  let t := S.arrow ≫ q
  let sq : Arrow.mk t ⟶ Arrow.mk T.arrow :=
    Arrow.homMk (T.factorThru (S.arrow ≫ q ≫ r) h) r (by
      change T.factorThru (S.arrow ≫ q ≫ r) h ≫ T.arrow = (S.arrow ≫ q) ≫ r
      simpa only [Category.assoc] using T.factorThru_arrow _ h)
  let F := Subobject.imageFactorisation q S
  apply (Subobject.factors_iff _ _).2
  refine ⟨F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫ image.lift (MonoFactorisation.self T.arrow), ?_⟩
  change (F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫ image.lift (MonoFactorisation.self T.arrow)) ≫
      T.arrow = F.F.m ≫ r
  simp only [Category.assoc]
  change F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫ image.lift (MonoFactorisation.self T.arrow) ≫
      (MonoFactorisation.self T.arrow).m = _
  rw [image.lift_fac]
  change F.isImage.lift (Image.monoFactorisation t) ≫
    (HasImageMap.imageMap sq).map ≫ image.ι T.arrow = _
  erw [(HasImageMap.imageMap sq).map_ι]
  rw [← Category.assoc]
  exact F.isImage.lift_fac (Image.monoFactorisation t) =≫ r

omit [Abelian C] in
/-- Mapping a subobject carries its arrow to the mapped subobject. -/
theorem map_factors {X Y : C} (S : Subobject X) (q : X ⟶ Y) [Mono q] :
    ((Subobject.map q).obj S).Factors (S.arrow ≫ q) := by
  conv_lhs => rw [← Subobject.mk_arrow S, Subobject.map_mk]
  exact Subobject.mk_factors_self _

omit [Abelian C] in
/-- Inverse transport carries the transported stage back to the original stage. -/
theorem map_inv_factors {X Y : C} (S : Subobject X) (e : X ≅ Y) :
    S.Factors (((Subobject.map e.hom).obj S).arrow ≫ e.inv) := by
  have h := map_factors ((Subobject.map e.hom).obj S) e.inv
  simpa only [← Subobject.map_comp, e.hom_inv_id, Subobject.map_id] using h

omit [Abelian C] in
set_option backward.isDefEq.respectTransparency false in
/-- Transport quotient filtrations along an ambient isomorphism compatible with the
specified quotient maps.  Both filtered maps use that isomorphism's actual components. -/
def pushforwardIso [HasImages C] [HasImageMaps C] (A : DecreasingFilteredObject C)
    {Q R : C} (q : A.obj ⟶ Q) (r : A.obj ⟶ R) (e : Q ≅ R)
    (h : q ≫ e.hom = r) : A.pushforward q ≅ A.pushforward r where
  hom :=
    { hom := e.hom
      preserves := fun p ↦ by
        apply quotient_factors (A.filtration.stage p)
          ((A.pushforward r).filtration.stage p) q e.hom
        rw [h]
        exact A.toPushforward_preserves r p }
  inv :=
    { hom := e.inv
      preserves := fun p ↦ by
        apply quotient_factors (A.filtration.stage p)
          ((A.pushforward q).filtration.stage p) r e.inv
        rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]
        exact A.toPushforward_preserves q p }
  hom_inv_id := by apply Hom.ext; exact e.hom_inv_id
  inv_hom_id := by apply Hom.ext; exact e.inv_hom_id

namespace CoimageImageComparison
namespace Subobject

set_option backward.isDefEq.respectTransparency false in
/-- The canonical filtered morphism from the coimage to the literal image-subobject model. -/
def map (f : A ⟶ B) :
    coimage f ⟶ B.subobject (imageSubobject f.hom) where
  hom :=
    Abelian.coimageImageComparison f.hom ≫
      (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).inv
  preserves := by
    intro p
    let e := imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm
    apply (pullback_factors_iff (imageSubobject f.hom).arrow (B.filtration.stage p) _).2
    simp only [Category.assoc]
    apply quotient_factors (A.filtration.stage p) (B.filtration.stage p)
      (Abelian.coimage.π f.hom)
      (Abelian.coimageImageComparison f.hom ≫ e.inv ≫ (imageSubobject f.hom).arrow)
    have he : e.inv ≫ (imageSubobject f.hom).arrow = Abelian.image.ι f.hom := by
      simp only [e, Iso.trans_inv, Iso.symm_inv, Category.assoc,
        imageSubobject_arrow', Abelian.imageIsoImage_hom_comp_image_ι]
    rw [he, Abelian.coimage_image_factorisation]
    exact f.preserves p

set_option backward.isDefEq.respectTransparency false in
/-- The canonical coimage-to-image map carries each quotient stage to the image of the
corresponding source stage in the original target. -/
theorem stage_image (f : A ⟶ B) (p : ℤ) :
    imageSubobject (((coimage f).filtration.stage p).arrow ≫ (map f).hom ≫
      (imageSubobject f.hom).arrow) =
      imageSubobject ((A.filtration.stage p).arrow ≫ f.hom) := by
  let F := Subobject.imageFactorisation (Abelian.coimage.π f.hom) (A.filtration.stage p)
  haveI : Epi F.F.e := by
    change Epi (factorThruImage ((A.filtration.stage p).arrow ≫ Abelian.coimage.π f.hom) ≫
      (Subobject.existsIsoImage (Abelian.coimage.π f.hom) (A.filtration.stage p)).inv)
    infer_instance
  change imageSubobject (F.F.m ≫ (map f).hom ≫ (imageSubobject f.hom).arrow) = _
  rw [← imageSubobject_comp_eq_of_epi_left F.F.e]
  rw [← Category.assoc F.F.e, F.F.fac]
  congr 1
  let e := imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm
  have he : e.inv ≫ (imageSubobject f.hom).arrow = Abelian.image.ι f.hom := by
    simp only [e, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      imageSubobject_arrow', Abelian.imageIsoImage_hom_comp_image_ι]
  change ((A.filtration.stage p).arrow ≫ Abelian.coimage.π f.hom) ≫
    (Abelian.coimageImageComparison f.hom ≫ e.inv) ≫ (imageSubobject f.hom).arrow = _
  simp only [Category.assoc]
  rw [he, Abelian.coimage_image_factorisation]

end Subobject
end CoimageImageComparison

namespace Image

/-- The literal filtered image-subobject model is canonically isomorphic to the filtered abelian
image. -/
def subobjectIso (f : A ⟶ B) :
    B.subobject (imageSubobject f.hom) ≅ image f where
  hom :=
    { hom := (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).hom
      preserves := fun p => map_factors _ _ }
  inv :=
    { hom := (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).inv
      preserves := fun p => map_inv_factors _ _ }
  hom_inv_id := by
    apply Hom.ext
    exact (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    exact (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).inv_hom_id

end Image

/-- The canonical comparison from the filtered coimage to the filtered image. -/
def coimageImageComparison (f : A ⟶ B) : coimage f ⟶ image f :=
  CoimageImageComparison.Subobject.map f ≫ (Image.subobjectIso f).hom

/-- The underlying morphism of the filtered comparison is the abelian coimage-image comparison. -/
@[simp]
theorem coimageImageComparison_hom (f : A ⟶ B) :
    (coimageImageComparison f).hom = Abelian.coimageImageComparison f.hom := by
  change (Abelian.coimageImageComparison f.hom ≫
    (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).inv) ≫
      (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A filtered morphism is strict exactly when its filtered coimage-image comparison is an
isomorphism. -/
@[stacks 05SI]
theorem strict_iff_coimageImageComparison_isIso (f : A ⟶ B) :
    Strict f ↔ IsIso (coimageImageComparison f) := by
  let c := CoimageImageComparison.Subobject.map f
  let I := imageSubobject f.hom
  let e : (coimage f).obj ≅ I :=
    asIso (Abelian.coimageImageComparison f.hom) ≪≫
      (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm).symm
  have he : c.hom = e.hom := rfl
  have hstage (p : ℤ) :
      (Subobject.map I.arrow).obj ((Subobject.map e.hom).obj
        ((coimage f).filtration.stage p)) =
        imageSubobject ((A.filtration.stage p).arrow ≫ f.hom) := by
    rw [← Subobject.map_comp]
    conv_lhs => rw [← Subobject.mk_arrow ((coimage f).filtration.stage p),
      Subobject.map_mk]
    rw [← imageSubobject_mono]
    simpa only [Category.assoc, ← he] using
      CoimageImageComparison.Subobject.stage_image f p
  constructor
  · intro hf
    have hs (p : ℤ) :
        (Subobject.map e.hom).obj ((coimage f).filtration.stage p) =
          ((B.subobject I).filtration.stage p) := by
      apply Subobject.map_obj_injective I.arrow
      rw [hstage]
      change imageSubobject ((A.filtration.stage p).arrow ≫ f.hom) =
        (Subobject.map I.arrow).obj ((Subobject.pullback I.arrow).obj (B.filtration.stage p))
      rw [← Subobject.inf_eq_map_pullback]
      exact hf p
    let d : B.subobject I ⟶ coimage f :=
      { hom := e.inv
        preserves := fun p ↦ by
          rw [← hs p]
          exact map_inv_factors _ e }
    haveI : IsIso c := ⟨⟨d,
      by apply Hom.ext; exact e.hom_inv_id,
      by apply Hom.ext; exact e.inv_hom_id⟩⟩
    change IsIso (c ≫ (Image.subobjectIso f).hom)
    infer_instance
  · intro hf
    letI := hf
    haveI : IsIso c := by
      have hc : c = coimageImageComparison f ≫ (Image.subobjectIso f).inv := by
        simp only [coimageImageComparison, c, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [hc]
      infer_instance
    have hs (p : ℤ) :
        (Subobject.map e.hom).obj ((coimage f).filtration.stage p) =
          (B.subobject I).filtration.stage p := by
      haveI : IsIso c.hom := (DecreasingFilteredObject.forget.mapIso (asIso c)).isIso_hom
      have forward (p : ℤ) : (Subobject.map c.hom).obj
          ((coimage f).filtration.stage p) ≤ (B.subobject I).filtration.stage p := by
        conv_lhs => rw [← Subobject.mk_arrow ((coimage f).filtration.stage p),
          Subobject.map_mk]
        exact Subobject.mk_le_of_comm (c.stageMap p) (stageMap_arrow c p)
      haveI : IsIso (inv c).hom :=
        (DecreasingFilteredObject.forget.mapIso (asIso c).symm).isIso_hom
      have back : (Subobject.map (inv c).hom).obj
          ((B.subobject I).filtration.stage p) ≤ (coimage f).filtration.stage p := by
        conv_lhs => rw [← Subobject.mk_arrow ((B.subobject I).filtration.stage p),
          Subobject.map_mk]
        exact Subobject.mk_le_of_comm ((inv c).stageMap p) (stageMap_arrow (inv c) p)
      change (Subobject.map c.hom).obj ((coimage f).filtration.stage p) =
        (B.subobject I).filtration.stage p
      apply le_antisymm (forward p)
      have h := (Subobject.map c.hom).monotone back
      have hc : (inv c).hom ≫ c.hom = 𝟙 _ :=
        congrArg Hom.hom (IsIso.inv_hom_id c)
      simpa only [← Subobject.map_comp, hc, Subobject.map_id] using h
    intro p
    change imageSubobject ((A.filtration.stage p).arrow ≫ f.hom) =
      I ⊓ B.filtration.stage p
    rw [← hstage, hs]
    exact (Subobject.inf_eq_map_pullback I (B.filtration.stage p)).symm

end DecreasingFilteredObject.Hom

end CategoryTheory
