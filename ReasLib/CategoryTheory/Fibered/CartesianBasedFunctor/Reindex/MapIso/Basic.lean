module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison

/-!
# Cartesian-functor reindexing comparison

This module constructs the objectwise comparison between the fiber functors induced by a
`CartesianBasedFunctor` and the reindexing functors induced by supplied cleavages.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

universe uS₁ vS₁ uS₂ vS₂

namespace CartesianBasedFunctor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

section ReindexMapIsoImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- The ambient comparison uses mathlib's strongly cartesian universal properties. Its source
certificate is supplied by `Map.stronglyCartesianOfLift`; the base, factorization, and inverse
laws below are proved from the native comparison and fiber extensionality. -/
/-- The ambient-domain comparison of the two strongly cartesian arrows to `F(x)`. This is a
construction-level implementation of `Reindex.mapIso`; downstream statements should normally
use the bundled comparison.

Mathlib constructs its two maps with `IsStronglyCartesian.map`, i.e. `Classical.choose` applied to
the cartesian universal property. Uniqueness makes this a canonical API-level choice, but the
construction is intentionally noncomputable. -/
private noncomputable def mapIsoAmbient
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    (f⁎[χ₂] ((F.fiberFunctor U).obj x)).1 ≅
      ((F.fiberFunctor V).obj (f⁎[χ₁] x)).1 :=
  Functor.IsStronglyCartesian.DomainIso.ofBaseIso (g := Iso.refl V) p₂
    (Category.id_comp f).symm
    (F.toFunctor.map (χ₁.cartesianHom f x))
    (χ₂.cartesianHom f ((F.fiberFunctor U).obj x))
    (Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f x)
      (Functor.Cleavage.cartesianHom.isStronglyCartesian χ₁ f x))
    (Functor.Cleavage.cartesianHom.isStronglyCartesian χ₂ f ((F.fiberFunctor U).obj x))

/-- The forward ambient comparison lies over the identity of the pullback base. -/
private theorem mapIsoAmbientHomIsHomLift
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    p₂.IsHomLift (𝟙 V) (mapIsoAmbient F χ₁ χ₂ f x).hom := by
  letI : p₂.IsStronglyCartesian f (F.toFunctor.map (χ₁.cartesianHom f x)) :=
    Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f x)
    (Functor.Cleavage.cartesianHom.isStronglyCartesian χ₁ f x)
  letI : p₂.IsStronglyCartesian f (χ₂.cartesianHom f ((F.fiberFunctor U).obj x)) :=
    Functor.Cleavage.cartesianHom.isStronglyCartesian χ₂ f ((F.fiberFunctor U).obj x)
  dsimp [mapIsoAmbient, Functor.IsStronglyCartesian.DomainIso.ofBaseIso]
  exact Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift p₂
    (g := Iso.refl V) (Category.id_comp f).symm
    (F.toFunctor.map (χ₁.cartesianHom f x))
    (χ₂.cartesianHom f ((F.fiberFunctor U).obj x))
/- Proof strategy: unfold `mapIsoAmbient` and apply
`IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift` to the identity base isomorphism. -/

/-- The inverse ambient comparison lies over the identity of the pullback base. -/
private theorem mapIsoAmbientInvIsHomLift
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    p₂.IsHomLift (𝟙 V) (mapIsoAmbient F χ₁ χ₂ f x).inv := by
  letI : p₂.IsStronglyCartesian f (F.toFunctor.map (χ₁.cartesianHom f x)) :=
    Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f x)
    (Functor.Cleavage.cartesianHom.isStronglyCartesian χ₁ f x)
  letI : p₂.IsStronglyCartesian f (χ₂.cartesianHom f ((F.fiberFunctor U).obj x)) :=
    Functor.Cleavage.cartesianHom.isStronglyCartesian χ₂ f ((F.fiberFunctor U).obj x)
  dsimp [mapIsoAmbient, Functor.IsStronglyCartesian.DomainIso.ofBaseIso]
  exact Functor.IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift p₂
    (g := Iso.refl V) (Category.id_comp f).symm
    (F.toFunctor.map (χ₁.cartesianHom f x))
    (χ₂.cartesianHom f ((F.fiberFunctor U).obj x))
/- Proof strategy: unfold `mapIsoAmbient` and apply
`IsStronglyCartesian.domainUniqueUpToIso_hom_isHomLift` to the identity base isomorphism. -/

/-- The forward comparison packaged as a morphism in the fiber over `V`. -/
private noncomputable def mapHom
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    f⁎[χ₂] ((F.fiberFunctor U).obj x) ⟶
      (F.fiberFunctor V).obj (f⁎[χ₁] x) :=
  Functor.Fiber.Hom.mk (mapIsoAmbient F χ₁ χ₂ f x).hom
    (mapIsoAmbientHomIsHomLift F χ₁ χ₂ f x)

/-- The inverse comparison packaged as a morphism in the fiber over `V`. -/
private noncomputable def mapInv
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    (F.fiberFunctor V).obj (f⁎[χ₁] x) ⟶
      f⁎[χ₂] ((F.fiberFunctor U).obj x) :=
  Functor.Fiber.Hom.mk (mapIsoAmbient F χ₁ χ₂ f x).inv
    (mapIsoAmbientInvIsHomLift F χ₁ χ₂ f x)

/-- The construction-level comparison maps compose to the identity in the forward order. -/
private theorem mapHomInvId
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    mapHom F χ₁ χ₂ f x ≫ mapInv F χ₁ χ₂ f x = 𝟙 _ := by
  apply Functor.Fiber.hom_ext
  exact (mapIsoAmbient F χ₁ χ₂ f x).hom_inv_id
/- Proof strategy: use `Functor.Fiber.hom_ext` and the ambient isomorphism's `hom_inv_id`. -/

/-- The construction-level comparison maps compose to the identity in the reverse order. -/
private theorem mapInvHomId
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    mapInv F χ₁ χ₂ f x ≫ mapHom F χ₁ χ₂ f x = 𝟙 _ := by
  apply Functor.Fiber.hom_ext
  exact (mapIsoAmbient F χ₁ χ₂ f x).inv_hom_id
/- Proof strategy: use `Functor.Fiber.hom_ext` and the ambient isomorphism's `inv_hom_id`. -/

end Implementation

/-- The canonical comparison `f⁎[χ₂] (F x) ≅ F (f⁎[χ₁] x)` for a universe-polymorphic
cartesian based functor. Its ambient isomorphism is `IsStronglyCartesian.domainIsoOfBaseIso`; its
maps are selected from the universal property and characterized uniquely, so no project-local raw
existential witness is exposed. -/
noncomputable def Reindex.mapIso
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    f⁎[χ₂] ((F.fiberFunctor U).obj x) ≅
      (F.fiberFunctor V).obj (f⁎[χ₁] x) where
  hom := Implementation.mapHom F χ₁ χ₂ f x
  inv := Implementation.mapInv F χ₁ χ₂ f x
  hom_inv_id := Implementation.mapHomInvId F χ₁ χ₂ f x
  inv_hom_id := Implementation.mapInvHomId F χ₁ χ₂ f x

end ReindexMapIsoImplementation

/-- The forward reindexing comparison is a fiber morphism over the identity of the
reindexed base object. This is the stable total-category readout of its fiber packaging. -/
theorem Reindex.mapIso.hom.isHomLift
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    p₂.IsHomLift (𝟙 V) (Reindex.mapIso F χ₁ χ₂ f x).hom.1 := (Reindex.mapIso F χ₁ χ₂ f x).hom.2

/-- The inverse reindexing comparison is a fiber morphism over the identity of the
reindexed base object. This is the stable total-category readout of its fiber packaging. -/
theorem Reindex.mapIso.inv.isHomLift
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    p₂.IsHomLift (𝟙 V) (Reindex.mapIso F χ₁ χ₂ f x).inv.1 := (Reindex.mapIso F χ₁ χ₂ f x).inv.2

/-- The forward reindexing comparison is characterized by its factorization through the image of
the chosen source cartesian arrow. -/
theorem Reindex.mapIso.hom.fac
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    (Reindex.mapIso F χ₁ χ₂ f x).hom.1 ≫ F.toFunctor.map (χ₁.cartesianHom f x) =
      χ₂.cartesianHom f ((F.fiberFunctor U).obj x) := by
  letI : p₂.IsStronglyCartesian f (F.toFunctor.map (χ₁.cartesianHom f x)) :=
    Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f x)
    (Functor.Cleavage.cartesianHom.isStronglyCartesian χ₁ f x)
  letI : p₂.IsStronglyCartesian f (χ₂.cartesianHom f ((F.fiberFunctor U).obj x)) :=
    Functor.Cleavage.cartesianHom.isStronglyCartesian χ₂ f ((F.fiberFunctor U).obj x)
  dsimp [Reindex.mapIso, Implementation.mapHom, Implementation.mapIsoAmbient,
    Functor.IsStronglyCartesian.DomainIso.ofBaseIso,
    Functor.IsStronglyCartesian.domainIsoOfBaseIso]
  exact Functor.IsStronglyCartesian.fac p₂ f (F.toFunctor.map (χ₁.cartesianHom f x))
    (Category.id_comp f).symm (χ₂.cartesianHom f ((F.fiberFunctor U).obj x))
/- Proof strategy: unfold only the construction-level ambient comparison, apply
`IsStronglyCartesian.domainIsoOfBaseIso_hom`, and forget the fiber packaging. -/

/-- The inverse reindexing comparison followed by the chosen target cartesian arrow recovers the
image of the chosen source cartesian arrow. -/
theorem Reindex.mapIso.inv.fac
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    (Reindex.mapIso F χ₁ χ₂ f x).inv.1 ≫
        χ₂.cartesianHom f ((F.fiberFunctor U).obj x) =
      F.toFunctor.map (χ₁.cartesianHom f x) := by
  have h := Reindex.mapIso.hom.fac F χ₁ χ₂ f x
  let e := Reindex.mapIso F χ₁ χ₂ f x
  have hi : e.inv.1 ≫ e.hom.1 = 𝟙 _ := congrArg Subtype.val e.inv_hom_id
  have hc : e.inv.1 ≫ (e.hom.1 ≫ F.toFunctor.map (χ₁.cartesianHom f x)) =
      e.inv.1 ≫ χ₂.cartesianHom f ((F.fiberFunctor U).obj x) :=
    congrArg (fun k => e.inv.1 ≫ k) h
  simpa only [← Category.assoc, hi, Category.id_comp] using hc.symm
/- Proof strategy: precompose `Reindex.mapIso.hom.fac` with the inverse comparison and
cancel the inverse-hom pair. -/

end CartesianBasedFunctor

end CategoryTheory
