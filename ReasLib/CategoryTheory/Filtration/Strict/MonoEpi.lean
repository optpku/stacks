module

public import ReasLib.CategoryTheory.Filtration.Strict
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

noncomputable section

/-!
# Strict Monomorphisms and Epimorphisms

For a monomorphism, strictness says that the source filtration is induced.  Dually, for an
epimorphism it says that the target filtration is the quotient filtration.
-/

namespace CategoryTheory
namespace DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C] [HasEqualizers C]
variable {A B : DecreasingFilteredObject C} (f : A ⟶ B)

-- Proof sketch: pull back the stagewise strictness identity along the monomorphism `f.hom`.
-- Because pullback along a mono inverts the forward-map functor on subobjects, the left side
-- becomes the source filtration stage; the right side becomes the pullback of the target stage.
/-- For an injective morphism of filtered objects, strictness is equivalent to
the source filtration agreeing stagewise with the induced filtration. We keep the right-hand side
on `A.obj`, so it is written in the pullback form underlying `DecreasingFiltration.induced`. -/
@[stacks 0124]
theorem strict_iff_induced_filtration_of_mono [Mono f.hom] :
    Strict f ↔
      A.filtration = (Subobject.pullback f.hom).toOrderHom.comp B.filtration := by
  constructor
  · intro hf
    apply DFunLike.ext
    intro i
    apply Subobject.map_obj_injective f.hom
    change (Subobject.map f.hom).obj (A.filtration i) =
      (Subobject.map f.hom).obj ((Subobject.pullback f.hom).obj (B.filtration i))
    have hinf := Subobject.inf_eq_map_pullback' (MonoOver.mk f.hom) (B.filtration i)
    change Subobject.mk f.hom ⊓ B.filtration i =
      (Subobject.map f.hom).obj ((Subobject.pullback f.hom).obj (B.filtration i)) at hinf
    rw [← hinf]
    conv_lhs => rw [← Subobject.mk_arrow (A.filtration i), Subobject.map_mk]
    have hi := hf (OrderDual.ofDual i)
    change imageSubobject ((A.filtration i).arrow ≫ f.hom) =
      imageSubobject f.hom ⊓ B.filtration i at hi
    simpa only [imageSubobject_mono] using hi
  · intro hf i
    change imageSubobject ((A.filtration.stage i).arrow ≫ f.hom) = _
    rw [← IndexedFiltration.quotient_eq_image A.filtration f.hom i]
    change (Subobject.exists f.hom).obj (A.filtration i) = _
    rw [Subobject.exists_iso_map, hf]
    have hinf := Subobject.inf_eq_map_pullback' (MonoOver.mk f.hom) (B.filtration i)
    change Subobject.mk f.hom ⊓ B.filtration.stage i =
      (Subobject.map f.hom).obj ((Subobject.pullback f.hom).obj (B.filtration.stage i)) at hinf
    change (Subobject.map f.hom).obj ((Subobject.pullback f.hom).obj (B.filtration.stage i)) =
      imageSubobject f.hom ⊓ B.filtration.stage i
    rw [← hinf, imageSubobject_mono]

-- Proof sketch: when `f.hom` is epi, `imageSubobject f.hom = ⊤`, so the stagewise strictness
-- equality becomes the statement that each target filtration stage is the image of the
-- corresponding source filtration stage under `f.hom`.
/-- For a surjective morphism of filtered objects, strictness is equivalent to
the target filtration agreeing stagewise with the quotient filtration. -/
@[stacks 0124]
theorem strict_iff_quotient_filtration_of_epi [Balanced C] [Epi f.hom] :
    Strict f ↔ B.filtration = A.filtration.quotient f.hom := by
  rw [strict_iff_quotient_eq_inf]
  simp only [imageSubobject_eq_top_of_epi, top_inf_eq]
  constructor
  · intro h
    apply DFunLike.ext
    intro i
    exact (h i).symm
  · intro h i
    exact (congrArg (fun F : DecreasingFiltration B.obj => F i) h).symm

end DecreasingFilteredObject.Hom
end CategoryTheory
