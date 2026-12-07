module

public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.CoimageImage
public import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Graded Exact Rows of Filtered Morphisms

This file owns the canonical graded kernel, coimage, image, and cokernel rows.  It separates the
degreewise exactness interface from the filtered constructions that supply those rows.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

namespace Graded

/-- A zero composite of ambient morphisms induces a zero composite on graded pieces. -/
theorem gradedPieceMap_comp_zero_of_hom [HasZeroMorphisms C] [HasCokernels C]
    {A B D : DecreasingFilteredObject C}
    (f : A ⟶ B) (g : B ⟶ D) (h : f.hom ≫ g.hom = 0) (p : ℤ) :
    gradedPieceMap f p ≫ gradedPieceMap g p = 0 := by
  have hstage : f.stageMap p ≫ g.stageMap p = 0 := by
    apply (cancel_mono (D.filtration.stage p).arrow).1
    simp only [Category.assoc, stageMap_arrow]
    rw [← Category.assoc, stageMap_arrow, Category.assoc, h, comp_zero, zero_comp]
  apply (cancel_epi (Limits.cokernel.π (A.filtration.succInclusion p))).1
  simp only [gradedPieceMap, Limits.cokernel.map, Limits.cokernel.π_desc,
    Limits.cokernel.π_desc_assoc, Category.assoc, comp_zero]
  rw [← Category.assoc, hstage, zero_comp]

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

namespace Kernel

/-- The graded row from the canonical kernel to the source and target of a filtered morphism. -/
def shortComplex (f : A ⟶ B) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap (kernelι f) p) (gradedPieceMap f p)
    (gradedPieceMap_comp_zero_of_hom (kernelι f) f (kernelSubobject_arrow_comp f.hom) p)

/-- The canonical map from the graded kernel is monic. -/
theorem mono (f : A ⟶ B) (p : ℤ) :
    Mono (gradedPieceMap (kernelι f) p) := by
  have hstage (q : ℤ) :
      IsPullback ((kernelι f).stageMap q) ((kernel f).filtration q).arrow
        (A.filtration q).arrow (kernelSubobject f.hom).arrow := by
    have heq : (kernelι f).stageMap q =
        Subobject.pullbackπ (kernelSubobject f.hom).arrow (A.filtration q) := by
      apply (cancel_mono (A.filtration q).arrow).1
      exact (stageMap_arrow (kernelι f) q).trans
        (Subobject.isPullback (kernelSubobject f.hom).arrow (A.filtration q)).w.symm
    rw [heq]
    exact Subobject.isPullback (kernelSubobject f.hom).arrow (A.filtration q)
  have houter : IsPullback ((kernelι f).stageMap (p + 1))
      ((kernel f).filtration.succInclusion p ≫ ((kernel f).filtration.stage p).arrow)
      (A.filtration.succInclusion p ≫ (A.filtration.stage p).arrow)
      (kernelSubobject f.hom).arrow := by
    rw [DecreasingFiltration.succInclusion_arrow, DecreasingFiltration.succInclusion_arrow]
    exact hstage (p + 1)
  have hsquare := IsPullback.of_bot houter
    (succInclusion_naturality (kernelι f) p).symm (hstage p)
  exact Abelian.mono_cokernel_map_of_isPullback hsquare.flip

/-- The associated-graded map of the canonical filtered kernel inclusion is monic. -/
theorem associated_mono (f : A ⟶ B) :
    Mono (associatedGradedMap (kernelι f)) := by
  letI : ∀ p : ℤ, Mono (associatedGradedMap (kernelι f) p) := fun p => mono f p
  exact GradedObject.mono_of_mono_apply _

/-- Exactness of the graded kernel row gives the canonical kernel universal property. -/
noncomputable def isKernel
    (f : A ⟶ B) (p : ℤ) (hExact : (shortComplex f p).Exact) :
    IsLimit
      (KernelFork.ofι
        (gradedPieceMap (kernelι f) p)
        (shortComplex f p).zero) := by
  letI : Mono (shortComplex f p).f := mono f p
  exact hExact.fIsKernel

end Kernel

namespace Cokernel

/-- The graded row from the source and target to the canonical cokernel of a filtered morphism. -/
def shortComplex (f : A ⟶ B) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap f p) (gradedPieceMap (toCokernel f) p)
    (gradedPieceMap_comp_zero_of_hom f (toCokernel f) (Limits.cokernel.condition f.hom) p)

/-- The canonical map to the graded cokernel is epic. -/
theorem epi (f : A ⟶ B) (p : ℤ) :
    Epi (gradedPieceMap (toCokernel f) p) := by
  let fac := Subobject.imageFactorisation (Limits.cokernel.π f.hom) (B.filtration p)
  have hepi : Epi fac.F.e := by
    change Epi (factorThruImage ((B.filtration p).arrow ≫ Limits.cokernel.π f.hom) ≫
      (Subobject.existsIsoImage (Limits.cokernel.π f.hom) (B.filtration p)).inv)
    infer_instance
  have heq : (toCokernel f).stageMap p = fac.F.e := by
    apply (cancel_mono ((cokernel f).filtration p).arrow).1
    exact (stageMap_arrow (toCokernel f) p).trans fac.F.fac.symm
  have : Epi ((toCokernel f).stageMap p) := heq.symm ▸ hepi
  change Epi (Limits.cokernel.desc _
    ((toCokernel f).stageMap p ≫ Limits.cokernel.π _) _)
  infer_instance

/-- The associated-graded map of the canonical filtered cokernel projection is epic. -/
theorem associated_epi (f : A ⟶ B) :
    Epi (associatedGradedMap (toCokernel f)) := by
  letI : ∀ p : ℤ, Epi (associatedGradedMap (toCokernel f) p) := fun p => epi f p
  exact GradedObject.epi_of_epi_apply _

/-- Exactness of the graded cokernel row gives the canonical cokernel universal property. -/
noncomputable def isCokernel
    (f : A ⟶ B) (p : ℤ) (hExact : (shortComplex f p).Exact) :
    IsColimit
      (CokernelCofork.ofπ
        (gradedPieceMap (toCokernel f) p)
        (shortComplex f p).zero) := by
  letI : Epi (shortComplex f p).g := epi f p
  exact hExact.gIsCokernel

end Cokernel

namespace Coimage

/-- The graded row from the canonical kernel to the filtered coimage. -/
def shortComplex (f : A ⟶ B) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap (kernelι f) p) (gradedPieceMap (toCoimage f) p)
    (gradedPieceMap_comp_zero (kernelι f) (toCoimage f) (kernelι_comp_toCoimage f) p)

set_option backward.isDefEq.respectTransparency false in
/-- The associated-graded kernel-coimage row is short exact in every degree. -/
@[stacks 05SP]
theorem shortExact (f : A ⟶ B) (p : ℤ) :
    (shortComplex f p).ShortExact := by
  let K := kernelSubobject f.hom
  let e : Limits.cokernel K.arrow ≅ Abelian.coimage f.hom :=
    Limits.cokernel.mapIso K.arrow (Limits.kernel.ι f.hom) (kernelSubobjectIso f.hom) (Iso.refl _)
      (by simp [K])
  have he : Limits.cokernel.π K.arrow ≫ e.hom = Abelian.coimage.π f.hom := by
    simp [e, Limits.cokernel.mapIso, Limits.cokernel.map]
  let E := pushforwardIso A (Limits.cokernel.π K.arrow) (Abelian.coimage.π f.hom) e he
  have hq : DecreasingFilteredObject.Subobject.quotientπ A K ≫ E.hom = toCoimage f := by
    apply Hom.ext
    exact he
  let eq : (DecreasingFilteredObject.Subobject.quotient A K).gradedPiece p ≅ (coimage f).gradedPiece p :=
    (associatedGradedFunctor ⋙ GradedObject.eval p).mapIso E
  let φ : DecreasingFilteredObject.Subobject.Graded.shortComplex A K p ≅ shortComplex f p :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eq
      (by simp [DecreasingFilteredObject.Subobject.Graded.shortComplex, shortComplex, kernel, kernelι, K])
      (by
        change 𝟙 _ ≫ gradedPieceMap (toCoimage f) p =
          gradedPieceMap (DecreasingFilteredObject.Subobject.quotientπ A K) p ≫ gradedPieceMap E.hom p
        rw [Category.id_comp, ← gradedPieceMap_comp, hq])
  exact ShortComplex.shortExact_of_iso φ (DecreasingFilteredObject.Subobject.Graded.shortExact A K p)

end Coimage

namespace Image

/-- The graded row from the filtered image to the canonical cokernel. -/
def shortComplex (f : A ⟶ B) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap (imageInclusion f) p) (gradedPieceMap (toCokernel f) p)
    (gradedPieceMap_comp_zero (imageInclusion f) (toCokernel f)
      (imageInclusion_comp_toCokernel f) p)

set_option backward.isDefEq.respectTransparency false in
/-- The associated-graded image-cokernel row is short exact in every degree. -/
@[stacks 05SP]
theorem shortExact (f : A ⟶ B) (p : ℤ) :
    (shortComplex f p).ShortExact := by
  let I := imageSubobject f.hom
  let e : Limits.cokernel I.arrow ≅ Limits.cokernel f.hom :=
    (cokernelEpiComp (factorThruImageSubobject f.hom) I.arrow).symm ≪≫
      cokernelIsoOfEq (imageSubobject_arrow_comp f.hom)
  have he : Limits.cokernel.π I.arrow ≫ e.hom = Limits.cokernel.π f.hom := by
    simp [e, cokernelEpiComp]
  let E := pushforwardIso B (Limits.cokernel.π I.arrow) (Limits.cokernel.π f.hom) e he
  have hq : DecreasingFilteredObject.Subobject.quotientπ B I ≫ E.hom = toCokernel f := by
    apply Hom.ext
    exact he
  have hj : (DecreasingFilteredObject.Hom.Image.subobjectIso f).hom ≫ imageInclusion f = B.subobjectι I := by
    apply Hom.ext
    let e' := imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm
    change e'.hom ≫ Abelian.image.ι f.hom = I.arrow
    have he' : e'.inv ≫ I.arrow = Abelian.image.ι f.hom := by
      simp only [I, e', Iso.trans_inv, Iso.symm_inv, Category.assoc,
        imageSubobject_arrow', Abelian.imageIsoImage_hom_comp_image_ι]
    rw [← he', Iso.hom_inv_id_assoc]
  let ei := (associatedGradedFunctor ⋙ GradedObject.eval p).mapIso
    (DecreasingFilteredObject.Hom.Image.subobjectIso f)
  let eq := (associatedGradedFunctor ⋙ GradedObject.eval p).mapIso E
  let φ : DecreasingFilteredObject.Subobject.Graded.shortComplex B I p ≅ shortComplex f p :=
    ShortComplex.isoMk ei (Iso.refl _) eq
      (by
        change gradedPieceMap (DecreasingFilteredObject.Hom.Image.subobjectIso f).hom p ≫
          gradedPieceMap (imageInclusion f) p = gradedPieceMap (B.subobjectι I) p ≫ 𝟙 _
        rw [Category.comp_id, ← gradedPieceMap_comp, hj])
      (by
        change 𝟙 _ ≫ gradedPieceMap (toCokernel f) p =
          gradedPieceMap (DecreasingFilteredObject.Subobject.quotientπ B I) p ≫ gradedPieceMap E.hom p
        rw [Category.id_comp, ← gradedPieceMap_comp, hq])
  exact ShortComplex.shortExact_of_iso φ (DecreasingFilteredObject.Subobject.Graded.shortExact B I p)

end Image

end Graded

end DecreasingFilteredObject.Hom

end CategoryTheory
