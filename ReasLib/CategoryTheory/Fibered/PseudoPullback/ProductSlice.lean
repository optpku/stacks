module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Product-slice functor for explicit pseudo-pullbacks

This leaf owns the base-level construction sending an explicit pseudo-pullback
of slice-based categories to the slice over the binary product.  It is stated
for arbitrary based categories: neither fibred-in-groupoids hypotheses nor
relative-representability data are needed for the construction.

The groupoid-specific `TwoFibreProduct.toProductSlice` bridge lives in the
two-fibre-product hierarchy and imports this neutral owner.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory

variable {C : Type u} [Category.{v} C]

section PseudoPullbackProductSlice

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Limits.HasBinaryProducts C]
variable {U V : C}
variable {S : BasedCategory C}
variable (F : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ S)
variable (G : BasedCategory.ofFunctor (Over.forget V) ⥤ᵇ S)

namespace BasedCategory.PseudoPullback.ProductSlice

namespace Implementation

omit [Limits.HasBinaryProducts C] in
/-- The `U`-slice component of a morphism in the explicit pseudo-pullback is compatible with
its stored base arrow. -/
private theorem fstBaseComp
    {P Q : (BasedCategory.PseudoPullback F G).obj} (φ : P ⟶ Q) :
    BasedCategory.PseudoPullback.baseMap φ ≫
        ((BasedCategory.PseudoPullback.fstBaseIso Q).inv ≫
          (BasedCategory.PseudoPullback.fiberObj Q).fst.1.hom) =
      (BasedCategory.PseudoPullback.fstBaseIso P).inv ≫
        (BasedCategory.PseudoPullback.fiberObj P).fst.1.hom := by
  rw [← Category.assoc, BasedCategory.PseudoPullback.fstBaseIso.invNaturality,
    Category.assoc]
  change (BasedCategory.PseudoPullback.fstBaseIso P).inv ≫
      (BasedCategory.PseudoPullback.fstMap φ).left ≫
        (BasedCategory.PseudoPullback.fiberObj Q).fst.1.hom = _
  have h := congrArg
    (fun k => (BasedCategory.PseudoPullback.fstBaseIso P).inv ≫ k)
    (Over.w (BasedCategory.PseudoPullback.fstMap φ))
  convert h using 1 <;> rfl
/- Proof strategy: eliminate the stored object equalities, identify `φ.base` with the underlying
arrow of `φ.a` via `IsHomLift.eq_of_isHomLift`, and apply `Over.w φ.a`. -/

omit [Limits.HasBinaryProducts C] in
/-- The `V`-slice component of a morphism in the explicit pseudo-pullback is compatible with
its stored base arrow. -/
private theorem sndBaseComp
    {P Q : (BasedCategory.PseudoPullback F G).obj} (φ : P ⟶ Q) :
    BasedCategory.PseudoPullback.baseMap φ ≫
        ((BasedCategory.PseudoPullback.sndBaseIso Q).inv ≫
          (BasedCategory.PseudoPullback.fiberObj Q).snd.1.hom) =
      (BasedCategory.PseudoPullback.sndBaseIso P).inv ≫
        (BasedCategory.PseudoPullback.fiberObj P).snd.1.hom := by
  rw [← Category.assoc, BasedCategory.PseudoPullback.sndBaseIso.invNaturality,
    Category.assoc]
  change (BasedCategory.PseudoPullback.sndBaseIso P).inv ≫
      (BasedCategory.PseudoPullback.sndMap φ).left ≫
        (BasedCategory.PseudoPullback.fiberObj Q).snd.1.hom = _
  have h := congrArg
    (fun k => (BasedCategory.PseudoPullback.sndBaseIso P).inv ≫ k)
    (Over.w (BasedCategory.PseudoPullback.sndMap φ))
  convert h using 1 <;> rfl
/- Proof strategy: eliminate the stored object equalities, identify `φ.base` with the underlying
arrow of `φ.b` via `IsHomLift.eq_of_isHomLift`, and apply `Over.w φ.b`. -/

/-- The product-slice object associated to an object of the explicit pseudo-pullback. -/
private noncomputable def object
    (P : (BasedCategory.PseudoPullback F G).obj) : Over (Limits.prod U V) :=
  Over.mk (Limits.prod.lift
    ((BasedCategory.PseudoPullback.fstBaseIso P).inv ≫
      (BasedCategory.PseudoPullback.fiberObj P).fst.1.hom)
    ((BasedCategory.PseudoPullback.sndBaseIso P).inv ≫
      (BasedCategory.PseudoPullback.fiberObj P).snd.1.hom))

/-- Compatibility of a stored base morphism with the induced product-slice arrows. -/
private theorem map_comm
    {P Q : (BasedCategory.PseudoPullback F G).obj} (φ : P ⟶ Q) :
    BasedCategory.PseudoPullback.baseMap φ ≫
        (object (U := U) (V := V) (S := S) F G Q).hom =
      (object (U := U) (V := V) (S := S) F G P).hom := by
  apply Limits.prod.hom_ext
  · simpa [object, Limits.prod.lift_fst, Category.assoc] using
      fstBaseComp (U := U) (V := V) (S := S) F G φ
  · simpa [object, Limits.prod.lift_snd, Category.assoc] using
      sndBaseComp (U := U) (V := V) (S := S) F G φ
/- Proof strategy: apply `Limits.prod.hom_ext`; the projection equations are `fstBaseComp` and
`sndBaseComp`. -/

/-- The product-slice morphism induced by a morphism of the explicit pseudo-pullback. -/
private noncomputable def map
    {P Q : (BasedCategory.PseudoPullback F G).obj} (φ : P ⟶ Q) :
    object (U := U) (V := V) (S := S) F G P ⟶ object (U := U) (V := V) (S := S) F G Q :=
  Over.homMk (BasedCategory.PseudoPullback.baseMap φ)
    (map_comm (U := U) (V := V) (S := S) F G φ)

/-- The product-slice map preserves identities. -/
private theorem map_id
    (P : (BasedCategory.PseudoPullback F G).obj) :
    map (U := U) (V := V) (S := S) F G (𝟙 P) =
      𝟙 (object (U := U) (V := V) (S := S) F G P) := by
  apply Over.OverMorphism.ext
  change BasedCategory.PseudoPullback.baseMap (𝟙 P) = 𝟙 _
  simp
/- Proof strategy: apply `Over.OverMorphism.ext`; the underlying morphism is an identity. -/

/-- The product-slice map preserves composition. -/
private theorem map_comp
    {P Q R : (BasedCategory.PseudoPullback F G).obj}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    map (U := U) (V := V) (S := S) F G (φ ≫ ψ) =
      map (U := U) (V := V) (S := S) F G φ ≫ map (U := U) (V := V) (S := S) F G ψ := by
  apply Over.OverMorphism.ext
  change BasedCategory.PseudoPullback.baseMap (φ ≫ ψ) =
    BasedCategory.PseudoPullback.baseMap φ ≫
      BasedCategory.PseudoPullback.baseMap ψ
  simp
/- Proof strategy: apply `Over.OverMorphism.ext`; both sides have underlying arrow
`φ.base ≫ ψ.base`. -/

end Implementation

/-- The explicit pseudo-pullback of two slice-based functors maps canonically to the product
slice: an object over `T` with arrows `T ⟶ U` and `T ⟶ V` is sent to `T ⟶ U × V`. -/
@[stacks 0040 "product-slice functor for an explicit pseudo-pullback"]
noncomputable def toProduct :
    (BasedCategory.PseudoPullback F G).obj ⥤ Over (Limits.prod U V) where
  obj P := Implementation.object (U := U) (V := V) (S := S) F G P
  map φ := Implementation.map (U := U) (V := V) (S := S) F G φ
  map_id := Implementation.map_id (U := U) (V := V) (S := S) F G
  map_comp := Implementation.map_comp (U := U) (V := V) (S := S) F G

/-- The product-slice functor retains the common base object as the domain of the resulting
slice arrow. -/
@[simp]
theorem toProduct.obj.left (P : (BasedCategory.PseudoPullback F G).obj) :
    (toProduct (U := U) (V := V) (S := S) F G |>.obj P).left =
      BasedCategory.PseudoPullback.baseObj P := by rfl

/-- The first product projection of the product-slice arrow is the transported `U`-slice
component of the explicit pseudo-pullback object. -/
@[simp]
theorem toProduct.obj.hom.fst (P : (BasedCategory.PseudoPullback F G).obj) :
    (toProduct (U := U) (V := V) (S := S) F G |>.obj P).hom ≫ Limits.prod.fst =
      (BasedCategory.PseudoPullback.fstBaseIso P).inv ≫
        (BasedCategory.PseudoPullback.fiberObj P).fst.1.hom := by
  exact Limits.prod.lift_fst _ _

/-- The second product projection of the product-slice arrow is the transported `V`-slice
component of the explicit pseudo-pullback object. -/
@[simp]
theorem toProduct.obj.hom.snd (P : (BasedCategory.PseudoPullback F G).obj) :
    (toProduct (U := U) (V := V) (S := S) F G |>.obj P).hom ≫ Limits.prod.snd =
      (BasedCategory.PseudoPullback.sndBaseIso P).inv ≫
        (BasedCategory.PseudoPullback.fiberObj P).snd.1.hom := by
  exact Limits.prod.lift_snd _ _

/-- On morphisms, the product-slice functor retains the common base map as the underlying slice
map. -/
@[simp]
theorem toProduct.map.left
    {P Q : (BasedCategory.PseudoPullback F G).obj} (φ : P ⟶ Q) :
    (toProduct (U := U) (V := V) (S := S) F G |>.map φ).left =
      BasedCategory.PseudoPullback.baseMap φ := by rfl

/-- Forgetting `toProduct` recovers the base projection of the explicit pseudo-pullback
strictly. -/
@[simp]
theorem toProduct.comp_forget :
    toProduct (U := U) (V := V) (S := S) F G ⋙ Over.forget (Limits.prod U V) =
      (BasedCategory.PseudoPullback F G).p := by
  refine Functor.hext (fun P => rfl) ?_
  intro P Q φ
  rfl
/- Proof strategy: apply `Functor.ext`; object and morphism components are definitionally the
stored base object and base arrow. -/

/-- The product-slice construction as a morphism in the category of categories over `C`.

This is the bundled consumer API for `toProduct`: it retains the strict projection equation, so it
can be composed and passed to constructions formulated in `BasedCategory` without repeatedly
rebuilding `BasedFunctor.ofFunctor` at each use site. -/
@[stacks 0040 "based product-slice functor for an explicit pseudo-pullback"]
noncomputable def toProduct.basedFunctor :
    BasedCategory.PseudoPullback F G ⥤ᵇ
      BasedCategory.ofFunctor (Over.forget (Limits.prod U V)) :=
  { toFunctor := toProduct (U := U) (V := V) (S := S) F G
    w := toProduct.comp_forget (U := U) (V := V) (S := S) F G }

/-- The underlying functor of `toProduct.basedFunctor` is the explicit product-slice functor. -/
@[simp]
theorem toProduct.basedFunctor.toFunctor :
    (toProduct.basedFunctor (U := U) (V := V) (S := S) F G).toFunctor =
      toProduct (U := U) (V := V) (S := S) F G := by rfl

/-- The bundled product-slice functor is strictly over the common base. -/
@[simp]
theorem toProduct.basedFunctor.comp_forget :
    (toProduct.basedFunctor (U := U) (V := V) (S := S) F G).toFunctor ⋙
        Over.forget (Limits.prod U V) =
      (BasedCategory.PseudoPullback F G).p := by
  exact toProduct.comp_forget (U := U) (V := V) (S := S) F G

end BasedCategory.PseudoPullback.ProductSlice

end PseudoPullbackProductSlice

end CategoryTheory
