module

public import ReasLib.CategoryTheory.Filtration.KernelCokernel
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Basic

/-!
# Coimages and Images of Filtered Morphisms

This file provides the abelian coimage-image part of the canonical factorization of a morphism
between filtered objects. The induced-filtered kernel and quotient-filtered cokernel themselves
live in `ReasLib.CategoryTheory.Filtration.KernelCokernel`.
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

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

/-- The abelian coimage projection preserves the quotient filtration defining the filtered
coimage. -/
theorem toCoimage_preserves (f : A ⟶ B) (p : ℤ) :
    ((coimage f).filtration p).Factors
      ((A.filtration p).arrow ≫ Abelian.coimage.π f.hom) :=
  A.toPushforward_preserves (Abelian.coimage.π f.hom) p

/-- The canonical projection from a filtered object to the filtered coimage. -/
def toCoimage (f : A ⟶ B) : A ⟶ coimage f where
  hom := Abelian.coimage.π f.hom
  preserves := toCoimage_preserves f

/-- The underlying map of the filtered coimage projection is the abelian coimage projection. -/
@[simp]
theorem toCoimage_hom (f : A ⟶ B) :
    (toCoimage f).hom = Abelian.coimage.π f.hom := rfl

/-- The filtered kernel inclusion followed by the filtered coimage projection is zero. -/
theorem kernelι_comp_toCoimage (f : A ⟶ B) :
    kernelι f ≫ toCoimage f = 0 := by
  apply Hom.ext
  change (kernelSubobject f.hom).arrow ≫ Limits.cokernel.π (Limits.kernel.ι f.hom) = 0
  rw [← kernelSubobject_arrow]
  simp only [Category.assoc, Limits.cokernel.condition, comp_zero]

/-- The canonical abelian image inclusion preserves the filtered image filtration. -/
theorem imageInclusion_preserves (f : A ⟶ B) (p : ℤ) :
    (B.filtration p).Factors (((image f).filtration p).arrow ≫ Abelian.image.ι f.hom) := by
  change (B.filtration.stage p).Factors
    (((image f).filtration.stage p).arrow ≫ Abelian.image.ι f.hom)
  let e := imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm
  have he : e.inv ≫ (imageSubobject f.hom).arrow = Abelian.image.ι f.hom := by
    simp only [e, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      imageSubobject_arrow', Abelian.imageIsoImage_hom_comp_image_ι]
  have h := ((Image.subobjectIso f).inv ≫ B.subobjectι (imageSubobject f.hom)).preserves p
  change (B.filtration.stage p).Factors
    (((image f).filtration.stage p).arrow ≫ e.inv ≫ (imageSubobject f.hom).arrow) at h
  erw [he] at h
  exact h

/-- The canonical inclusion of the filtered image into the target. -/
def imageInclusion (f : A ⟶ B) : image f ⟶ B where
  hom := Abelian.image.ι f.hom
  preserves := imageInclusion_preserves f

/-- The filtered image inclusion followed by the filtered cokernel projection is zero. -/
theorem imageInclusion_comp_toCokernel (f : A ⟶ B) :
    imageInclusion f ≫ toCokernel f = 0 := by
  apply Hom.ext
  exact Limits.kernel.condition (Limits.cokernel.π f.hom)

namespace CoimageImageComparison

/-- The canonical filtered coimage-image factorization recovers the original morphism. -/
theorem factorization (f : A ⟶ B) :
    toCoimage f ≫ coimageImageComparison f ≫ imageInclusion f = f := by
  apply Hom.ext
  change Abelian.coimage.π f.hom ≫ (coimageImageComparison f).hom ≫
    Abelian.image.ι f.hom = f.hom
  rw [coimageImageComparison_hom]
  exact Abelian.coimage_image_factorisation f.hom

end CoimageImageComparison

end DecreasingFilteredObject.Hom

end CategoryTheory
