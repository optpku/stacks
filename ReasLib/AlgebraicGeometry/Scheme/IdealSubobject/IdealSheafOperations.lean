module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Subobject.Quotient
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Multiplication
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Operations on ideal-sheaf data and their module subobjects

The inputs `IdealSheafData` already describe quasi-coherent ideals. Their sums and
intersections give the ideals of scheme-theoretic intersections and unions (Stacks,
Morphisms, Definition 0C4H). Products are images of multiplication, as required when
factoring tensor-power actions through ordinary ideal powers in `Modules.CartierTwist`.
No new carrier for ideals is introduced.

Inverse-image ideals are images of pulled-back inclusions, via the existing
`toSubobject_comap`. Sum and product commute with arbitrary inverse image. Intersection
has only a comparison inequality in general; the equality below explicitly requires
`Flat f` (apply Stacks, Algebra, `lemma-flat-intersect-ideals` on stalks).

The section formulas for sums and products are stated only on affine opens: taking
sections on an arbitrary open need not preserve sums or images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance 2000] IdealSheafData.quotientSiteWEqualsLocallyBijective

namespace IdealSubobject

-- Test containment on the affine basis using the cokernel of the target inclusion.
set_option backward.isDefEq.respectTransparency false in
private theorem le_of_affine_sections {X : Scheme.{u}} (I K : X.IdealSubobject)
    (h : ∀ U : X.affineOpens,
      SheafOfModules.RingedSite.IdealSheaf.sections I (op U.1) ≤
        SheafOfModules.RingedSite.IdealSheaf.sections K (op U.1)) : I ≤ K := by
  have hz : I.arrow ≫ cokernel.π K.arrow = 0 := by
    ext U s
    let N := cokernel K.arrow
    change (I.arrow ≫ cokernel.π K.arrow).val.app U s = (0 : N.val.obj U)
    apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.unop.2
    refine ⟨V, hVU, hxV, ?_⟩
    have hi := h ⟨V, hV⟩
      (SheafOfModules.Subobject.inclusionApp_mem_sections I (op V)
        (I.toModule.val.map (homOfLE hVU).op s))
    obtain ⟨t, ht⟩ := hi
    change N.val.map (homOfLE hVU).op
      ((I.arrow ≫ cokernel.π K.arrow).val.app U s) = N.val.map (homOfLE hVU).op 0
    rw [← PresheafOfModules.naturality_apply (I.arrow ≫ cokernel.π K.arrow).val, map_zero]
    change (cokernel.π K.arrow).val.app (op V)
      (I.arrow.val.app (op V) (I.toModule.val.map (homOfLE hVU).op s)) = 0
    rw [← ht]
    exact congrArg (fun e ↦ e.val.app (op V) t) (cokernel.condition K.arrow)
  exact Subobject.le_of_comm (Abelian.monoLift K.arrow I.arrow hz)
    (Abelian.monoLift_comp K.arrow I.arrow hz)

/-- Multiplication of two ideal modules into the structure module. It is the action of
the first ideal on the second, followed by the second ideal inclusion. -/
def multiplicationMap {X : Scheme.{u}} (I J : X.IdealSubobject) :=
  SheafOfModules.RingedSite.IdealSheaf.productMap (O := X.sheaf) I J

/-- The product of module ideal subobjects is the image of their specified multiplication
map. This uses the existing subobject carrier. -/
def product {X : Scheme.{u}} (I J : X.IdealSubobject) : X.IdealSubobject :=
  SheafOfModules.RingedSite.IdealSheaf.product (O := X.sheaf) I J

/-- The specified multiplication map factors through its actual image. -/
def productFactor {X : Scheme.{u}} (I J : X.IdealSubobject) :=
  SheafOfModules.RingedSite.IdealSheaf.productFactor (O := X.sheaf) I J

/-- Composing the image factor with the product inclusion recovers multiplication. -/
@[reassoc (attr := simp)]
theorem productFactor_arrow {X : Scheme.{u}} (I J : X.IdealSubobject) :
    productFactor I J ≫ (product I J).arrow = multiplicationMap I J := by
  exact imageSubobject_arrow_comp (multiplicationMap I J)

end IdealSubobject

namespace IdealSheafData

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem sections_toSubobject (I : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections I.toSubobject (op U.1) = I.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap I.subschemeι.toShHom)
      (op U.1)).trans (I.ker_subschemeι_app U)

private theorem toSubobject_mono {I J : X.IdealSheafData} (h : I ≤ J) :
    I.toSubobject ≤ J.toSubobject := by
  apply IdealSubobject.le_of_affine_sections
  intro U
  rw [sections_toSubobject, sections_toSubobject]
  exact h U

/-- Sum of quasi-coherent ideal-sheaf data represents the categorical sum of their
module subobjects. No finiteness or separatedness hypothesis on the scheme is needed. -/
theorem toSubobject_sup (I J : X.IdealSheafData) :
    (I ⊔ J).toSubobject = I.toSubobject ⊔ J.toSubobject := by
  apply le_antisymm
  · apply IdealSubobject.le_of_affine_sections
    intro U
    rw [sections_toSubobject]
    exact sup_le
      ((sections_toSubobject I U) ▸
        SheafOfModules.Subobject.sections_mono le_sup_left (op U.1))
      ((sections_toSubobject J U) ▸
        SheafOfModules.Subobject.sections_mono le_sup_right (op U.1))
  · exact sup_le
      (toSubobject_mono le_sup_left)
      (toSubobject_mono le_sup_right)

/-- Intersection of two quasi-coherent ideals represents the categorical intersection.
This is an operation on a fixed scheme, so no flatness hypothesis is needed. -/
theorem toSubobject_inf (I J : X.IdealSheafData) :
    (I ⊓ J).toSubobject = I.toSubobject ⊓ J.toSubobject := by
  apply le_antisymm
  · exact le_inf
      (toSubobject_mono inf_le_left)
      (toSubobject_mono inf_le_right)
  · apply IdealSubobject.le_of_affine_sections
    intro U
    rw [sections_toSubobject]
    exact le_inf
      ((sections_toSubobject I U) ▸
        SheafOfModules.Subobject.sections_mono inf_le_left (op U.1))
      ((sections_toSubobject J U) ▸
        SheafOfModules.Subobject.sections_mono inf_le_right (op U.1))

/-- The ordinary ideal product is the image of multiplication of the two ideal modules.
In particular, this does not identify a tensor product with its image. -/
theorem toSubobject_mul (I J : X.IdealSheafData) :
    (I * J).toSubobject = IdealSubobject.product I.toSubobject J.toSubobject := by
  sorry

/-- The ordinary square is the image of multiplication of the ideal module with itself. -/
theorem toSubobject_sq (I : X.IdealSheafData) :
    (I ^ 2).toSubobject = IdealSubobject.product I.toSubobject I.toSubobject := by
  simpa only [pow_two] using toSubobject_mul I I

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, sum is computed by sum of the section ideals. -/
theorem toSubobject_sup_sections (I J : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections (I ⊔ J).toSubobject (op U.1) =
      I.ideal U ⊔ J.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap (I ⊔ J).subschemeι.toShHom)
      (op U.1)).trans ((I ⊔ J).ker_subschemeι_app U)

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, intersection is computed by intersection of the section ideals. -/
theorem toSubobject_inf_sections (I J : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections (I ⊓ J).toSubobject (op U.1) =
      I.ideal U ⊓ J.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap (I ⊓ J).subschemeι.toShHom)
      (op U.1)).trans ((I ⊓ J).ker_subschemeι_app U)

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, product is computed by product of the section ideals. -/
theorem toSubobject_mul_sections (I J : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections (I * J).toSubobject (op U.1) =
      I.ideal U * J.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap (I * J).subschemeι.toShHom)
      (op U.1)).trans ((I * J).ker_subschemeι_app U)

/-- On an affine open, the actual image product of quasi-coherent ideal subobjects
has the ordinary product ideal as its sections. -/
theorem product_sections (I J : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections
        (IdealSubobject.product I.toSubobject J.toSubobject) (op U.1) =
      I.ideal U * J.ideal U := by
  rw [← toSubobject_mul]
  exact toSubobject_mul_sections I J U

/-- The actual image square is computed by the ordinary square on affine opens. -/
theorem product_self_sections (I : X.IdealSheafData) (U : X.affineOpens) :
    SheafOfModules.RingedSite.IdealSheaf.sections
        (IdealSubobject.product I.toSubobject I.toSubobject) (op U.1) =
      I.ideal U ^ 2 := by
  exact (product_sections I I U).trans (pow_two (I.ideal U)).symm

/-- Arbitrary pullback preserves the sum of ideal subobjects represented by data. -/
theorem pullback_toSubobject_sup (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    LocallyRingedSpace.IdealSubobject.pullback (I.toSubobject ⊔ J.toSubobject) f.toLRSHom =
      (I.comap f).toSubobject ⊔ (J.comap f).toSubobject := by
  rw [← toSubobject_sup, ← toSubobject_comap, comap_sup, toSubobject_sup]

/-- Extension of ideals commutes with product for every scheme morphism. -/
theorem comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f := by
  sorry

/-- Arbitrary pullback preserves products when products are interpreted as multiplication
images, without a monomorphism claim for pulled-back ideal modules. -/
theorem pullback_toSubobject_product (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    LocallyRingedSpace.IdealSubobject.pullback
        (IdealSubobject.product I.toSubobject J.toSubobject) f.toLRSHom =
      IdealSubobject.product (I.comap f).toSubobject (J.comap f).toSubobject := by
  rw [← toSubobject_mul, ← toSubobject_comap, comap_mul, toSubobject_mul]

/-- Without flatness, inverse image of an intersection is only contained in the
intersection of the inverse-image ideals. -/
theorem comap_inf_le (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I ⊓ J).comap f ≤ I.comap f ⊓ J.comap f := by
  exact le_inf (comap_mono f inf_le_left) (comap_mono f inf_le_right)

/-- Flatness suffices for extension to preserve intersection. It is explicitly present
in the declaration type, rather than an unused section assumption. -/
theorem comap_inf_of_flat (I J : Y.IdealSheafData) (f : X ⟶ Y) [Flat f] :
    (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  sorry

/-- Flat pullback preserves intersections of the module ideal subobjects represented by
quasi-coherent ideal-sheaf data. -/
theorem pullback_toSubobject_inf_of_flat (I J : Y.IdealSheafData) (f : X ⟶ Y) [Flat f] :
    LocallyRingedSpace.IdealSubobject.pullback (I.toSubobject ⊓ J.toSubobject) f.toLRSHom =
      (I.comap f).toSubobject ⊓ (J.comap f).toSubobject := by
  rw [← toSubobject_inf, ← toSubobject_comap, comap_inf_of_flat, toSubobject_inf]

end IdealSheafData

end AlgebraicGeometry.Scheme
