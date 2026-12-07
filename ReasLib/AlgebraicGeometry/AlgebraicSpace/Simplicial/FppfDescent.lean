module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfHypercovering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesian
public import ReasLib.CategoryTheory.Sites.Topos.Abelian

/-! # Descent of étale sheaves along fppf hypercoverings -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Functor
open scoped Simplicial

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- Total augmentation inverse image has invertible transitions in every degree. -/
theorem inverseImage_isCartesian
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    EtaleCartesian.IsCartesian U ((spacesEtaleAugmentation U a).inverseImage.obj F) :=
  sorry

/-- The underlying sheaf of total augmentation abelian inverse image is cartesian. -/
theorem abelianInverseImage_isCartesian
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    EtaleCartesian.IsCartesianAbelian U
      ((spacesEtaleAugmentation U a).abelianInverseImage.obj F) :=
  sorry

/-- Inverse image along an fppf hypercovering is fully faithful on étale sheaves of sets,
with cartesian essential image; its adjunction unit and its counit on cartesian sheaves
are invertible. -/
theorem sheaf_fppfHypercovering_descent (ha : IsFppfHypercovering a) :
    (spacesEtaleAugmentation U a).inverseImage.Full ∧
    (spacesEtaleAugmentation U a).inverseImage.Faithful ∧
    (∀ G : Sheaf (spacesEtaleTotalTopology U) (Type (u + 1)),
      (spacesEtaleAugmentation U a).inverseImage.essImage G ↔ EtaleCartesian.IsCartesian U G) ∧
    (∀ F : Sheaf (spacesEtaleTopology X) (Type (u + 1)),
      IsIso ((spacesEtaleAugmentation U a).adjunction.unit.app F)) ∧
    (∀ G : Sheaf (spacesEtaleTotalTopology U) (Type (u + 1)),
      EtaleCartesian.IsCartesian U G →
        IsIso ((spacesEtaleAugmentation U a).adjunction.counit.app G)) := sorry

/-- A total étale sheaf of sets descends along an fppf hypercovering exactly when it is cartesian. -/
theorem sheaf_mem_essImage_iff_isCartesian (ha : IsFppfHypercovering a)
    (G : Sheaf (spacesEtaleTotalTopology U) (Type (u + 1))) :
    (spacesEtaleAugmentation U a).inverseImage.essImage G ↔ EtaleCartesian.IsCartesian U G :=
  (sheaf_fppfHypercovering_descent a ha).2.2.1 G

/-- Inverse image along an fppf hypercovering is fully faithful on abelian étale sheaves,
with cartesian essential image; its adjunction unit and its counit on cartesian sheaves
are invertible. -/
theorem abelian_fppfHypercovering_descent (ha : IsFppfHypercovering a) :
    (spacesEtaleAugmentation U a).abelianInverseImage.Full ∧
    (spacesEtaleAugmentation U a).abelianInverseImage.Faithful ∧
    (∀ G : Sheaf (spacesEtaleTotalTopology U) AddCommGrpCat.{u + 1},
      (spacesEtaleAugmentation U a).abelianInverseImage.essImage G ↔
        EtaleCartesian.IsCartesianAbelian U G) ∧
    (∀ F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1},
      IsIso ((spacesEtaleAugmentation U a).abelianAdjunction.unit.app F)) ∧
    (∀ G : Sheaf (spacesEtaleTotalTopology U) AddCommGrpCat.{u + 1},
      EtaleCartesian.IsCartesianAbelian U G →
        IsIso ((spacesEtaleAugmentation U a).abelianAdjunction.counit.app G)) := sorry

/-- An abelian total étale sheaf descends along an fppf hypercovering exactly when it is cartesian. -/
theorem abelian_mem_essImage_iff_isCartesian (ha : IsFppfHypercovering a)
    (G : Sheaf (spacesEtaleTotalTopology U) AddCommGrpCat.{u + 1}) :
    (spacesEtaleAugmentation U a).abelianInverseImage.essImage G ↔
      EtaleCartesian.IsCartesianAbelian U G :=
  (abelian_fppfHypercovering_descent a ha).2.2.1 G

/-- Total augmentation inverse image, corestricted to cartesian sheaves. -/
def cartesianFunctor :
    Sheaf (spacesEtaleTopology X) (Type (u + 1)) ⥤ EtaleCartesian.Cartesian U :=
  ObjectProperty.lift (EtaleCartesian.IsCartesian U)
    (spacesEtaleAugmentation U a).inverseImage (inverseImage_isCartesian a)

/-- Total augmentation direct image, restricted to cartesian sheaves. -/
def cartesianInverse :
    EtaleCartesian.Cartesian U ⥤ Sheaf (spacesEtaleTopology X) (Type (u + 1)) :=
  ObjectProperty.ι (EtaleCartesian.IsCartesian U) ⋙ (spacesEtaleAugmentation U a).pushforward

/-- The corestricted functor has exactly the all-stage inverse-image objects. -/
theorem cartesianFunctor_obj (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    ((cartesianFunctor a).obj F).obj =
      (spacesEtaleAugmentation U a).inverseImage.obj F := rfl

/-- The restricted inverse applies total direct image to the underlying sheaf. -/
theorem cartesianInverse_obj (G : EtaleCartesian.Cartesian U) :
    (cartesianInverse a).obj G =
      (spacesEtaleAugmentation U a).pushforward.obj G.obj := rfl

/-- On morphisms, the corestriction is the actual total augmentation inverse image. -/
theorem cartesianFunctor_map
    {F G : Sheaf (spacesEtaleTopology X) (Type (u + 1))} (f : F ⟶ G) :
    ((cartesianFunctor a).map f).hom =
      (spacesEtaleAugmentation U a).inverseImage.map f := rfl

/-- On morphisms, descent uses total direct image of the underlying map. -/
theorem cartesianInverse_map {F G : EtaleCartesian.Cartesian U} (f : F ⟶ G) :
    (cartesianInverse a).map f =
      (spacesEtaleAugmentation U a).pushforward.map f.hom := rfl

/-- The specified total augmentation unit is invertible for an fppf hypercovering. -/
theorem cartesianUnit_app_isIso (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    IsIso ((spacesEtaleAugmentation U a).adjunction.unit.app F) :=
  (sheaf_fppfHypercovering_descent a ha).2.2.2.1 F

/-- The specified total augmentation counit is invertible on cartesian sheaves. -/
theorem cartesianCounit_app_isIso (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.Cartesian U) :
    IsIso ((spacesEtaleAugmentation U a).adjunction.counit.app G.obj) :=
  (sheaf_fppfHypercovering_descent a ha).2.2.2.2 G.obj G.property

/-- The unit isomorphism uses the unique inverse of the specified total augmentation unit.
Its named invertibility certificate retains the fppf descent proof obligation. -/
def cartesianUnitIso (ha : IsFppfHypercovering a) :
    𝟭 (Sheaf (spacesEtaleTopology X) (Type (u + 1))) ≅
      cartesianFunctor a ⋙ cartesianInverse a :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ ((spacesEtaleAugmentation U a).adjunction.unit.app F)
      (cartesianUnit_app_isIso a ha F))
    (fun f ↦ (spacesEtaleAugmentation U a).adjunction.unit.naturality f)

/-- The counit isomorphism uses the unique inverse of the specified total augmentation counit.
Its named invertibility certificate retains the fppf descent proof obligation. -/
def cartesianCounitIso (ha : IsFppfHypercovering a) :
    cartesianInverse a ⋙ cartesianFunctor a ≅ 𝟭 (EtaleCartesian.Cartesian U) :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk (EtaleCartesian.IsCartesian U)
      (@asIso _ _ _ _ ((spacesEtaleAugmentation U a).adjunction.counit.app G.obj)
        (cartesianCounit_app_isIso a ha G)))
    (fun f ↦ by
      apply ObjectProperty.hom_ext
      exact (spacesEtaleAugmentation U a).adjunction.counit.naturality f.hom)

/-- The forward unit component is the canonical unit, not a chosen comparison. -/
theorem cartesianUnitIso_hom_app (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    (cartesianUnitIso a ha).hom.app F =
      (spacesEtaleAugmentation U a).adjunction.unit.app F := rfl

/-- The forward counit component is the canonical counit. -/
theorem cartesianCounitIso_hom_app (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.Cartesian U) :
    ((cartesianCounitIso a ha).hom.app G).hom =
      (spacesEtaleAugmentation U a).adjunction.counit.app G.obj := rfl

/-- The inverse unit component is the unique inverse of the specified canonical unit. -/
theorem cartesianUnitIso_inv_app (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    (cartesianUnitIso a ha).inv.app F =
      @inv _ _ _ _ ((spacesEtaleAugmentation U a).adjunction.unit.app F)
        (cartesianUnit_app_isIso a ha F) := rfl

/-- The inverse counit component is the unique inverse of the specified canonical counit. -/
theorem cartesianCounitIso_inv_app (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.Cartesian U) :
    ((cartesianCounitIso a ha).inv.app G).hom =
      @inv _ _ _ _ ((spacesEtaleAugmentation U a).adjunction.counit.app G.obj)
        (cartesianCounit_app_isIso a ha G) := rfl

/-- Descent along an fppf hypercovering, using total augmentation on both sides. -/
def cartesianEquivalence (ha : IsFppfHypercovering a) :
    Sheaf (spacesEtaleTopology X) (Type (u + 1)) ≌ EtaleCartesian.Cartesian U :=
  CategoryTheory.Equivalence.mk (cartesianFunctor a) (cartesianInverse a)
    (cartesianUnitIso a ha) (cartesianCounitIso a ha)

/-- The descent equivalence uses the all-stage inverse image. -/
theorem cartesianEquivalence_functor (ha : IsFppfHypercovering a) :
    (cartesianEquivalence a ha).functor = cartesianFunctor a := rfl

/-- Its inverse is total direct image restricted to cartesian sheaves. -/
theorem cartesianEquivalence_inverse (ha : IsFppfHypercovering a) :
    (cartesianEquivalence a ha).inverse = cartesianInverse a := rfl

/-- Total augmentation inverse image, corestricted to cartesian sheaves. -/
def abelianCartesianFunctor :
    Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} ⥤ EtaleCartesian.CartesianAbelian U :=
  ObjectProperty.lift (EtaleCartesian.IsCartesianAbelian U)
    (spacesEtaleAugmentation U a).abelianInverseImage (abelianInverseImage_isCartesian a)

/-- Total augmentation direct image, restricted to cartesian sheaves. -/
def abelianCartesianInverse :
    EtaleCartesian.CartesianAbelian U ⥤ Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} :=
  ObjectProperty.ι (EtaleCartesian.IsCartesianAbelian U) ⋙ (spacesEtaleAugmentation U a).abelianDirectImage

/-- The corestricted functor has exactly the all-stage inverse-image objects. -/
theorem abelianCartesianFunctor_obj (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    ((abelianCartesianFunctor a).obj F).obj =
      (spacesEtaleAugmentation U a).abelianInverseImage.obj F := rfl

/-- The restricted inverse applies total direct image to the underlying sheaf. -/
theorem abelianCartesianInverse_obj (G : EtaleCartesian.CartesianAbelian U) :
    (abelianCartesianInverse a).obj G =
      (spacesEtaleAugmentation U a).abelianDirectImage.obj G.obj := rfl

/-- The abelian corestriction maps morphisms by total augmentation inverse image. -/
theorem abelianCartesianFunctor_map
    {F G : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}} (f : F ⟶ G) :
    ((abelianCartesianFunctor a).map f).hom =
      (spacesEtaleAugmentation U a).abelianInverseImage.map f := rfl

/-- Abelian descent maps morphisms by total direct image. -/
theorem abelianCartesianInverse_map {F G : EtaleCartesian.CartesianAbelian U} (f : F ⟶ G) :
    (abelianCartesianInverse a).map f =
      (spacesEtaleAugmentation U a).abelianDirectImage.map f.hom := rfl

/-- The specified total augmentation unit is invertible for an fppf hypercovering. -/
theorem abelianCartesianUnit_app_isIso (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    IsIso ((spacesEtaleAugmentation U a).abelianAdjunction.unit.app F) :=
  (abelian_fppfHypercovering_descent a ha).2.2.2.1 F

/-- The specified total augmentation counit is invertible on cartesian sheaves. -/
theorem abelianCartesianCounit_app_isIso (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.CartesianAbelian U) :
    IsIso ((spacesEtaleAugmentation U a).abelianAdjunction.counit.app G.obj) :=
  (abelian_fppfHypercovering_descent a ha).2.2.2.2 G.obj G.property

/-- The unit isomorphism uses the unique inverse of the specified total augmentation unit.
Its named invertibility certificate retains the fppf descent proof obligation. -/
def abelianCartesianUnitIso (ha : IsFppfHypercovering a) :
    𝟭 (Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) ≅
      abelianCartesianFunctor a ⋙ abelianCartesianInverse a :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ ((spacesEtaleAugmentation U a).abelianAdjunction.unit.app F)
      (abelianCartesianUnit_app_isIso a ha F))
    (fun f ↦ (spacesEtaleAugmentation U a).abelianAdjunction.unit.naturality f)

/-- The counit isomorphism uses the unique inverse of the specified total augmentation counit.
Its named invertibility certificate retains the fppf descent proof obligation. -/
def abelianCartesianCounitIso (ha : IsFppfHypercovering a) :
    abelianCartesianInverse a ⋙ abelianCartesianFunctor a ≅ 𝟭 (EtaleCartesian.CartesianAbelian U) :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk (EtaleCartesian.IsCartesianAbelian U)
      (@asIso _ _ _ _ ((spacesEtaleAugmentation U a).abelianAdjunction.counit.app G.obj)
        (abelianCartesianCounit_app_isIso a ha G)))
    (fun f ↦ by
      apply ObjectProperty.hom_ext
      exact (spacesEtaleAugmentation U a).abelianAdjunction.counit.naturality f.hom)

/-- The forward unit component is the canonical unit, not a chosen comparison. -/
theorem abelianCartesianUnitIso_hom_app (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (abelianCartesianUnitIso a ha).hom.app F =
      (spacesEtaleAugmentation U a).abelianAdjunction.unit.app F := rfl

/-- The forward counit component is the canonical counit. -/
theorem abelianCartesianCounitIso_hom_app (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.CartesianAbelian U) :
    ((abelianCartesianCounitIso a ha).hom.app G).hom =
      (spacesEtaleAugmentation U a).abelianAdjunction.counit.app G.obj := rfl

/-- The inverse unit component is the unique inverse of the specified canonical unit. -/
theorem abelianCartesianUnitIso_inv_app (ha : IsFppfHypercovering a)
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (abelianCartesianUnitIso a ha).inv.app F =
      @inv _ _ _ _ ((spacesEtaleAugmentation U a).abelianAdjunction.unit.app F)
        (abelianCartesianUnit_app_isIso a ha F) := rfl

/-- The inverse counit component is the unique inverse of the specified canonical counit. -/
theorem abelianCartesianCounitIso_inv_app (ha : IsFppfHypercovering a)
    (G : EtaleCartesian.CartesianAbelian U) :
    ((abelianCartesianCounitIso a ha).inv.app G).hom =
      @inv _ _ _ _ ((spacesEtaleAugmentation U a).abelianAdjunction.counit.app G.obj)
        (abelianCartesianCounit_app_isIso a ha G) := rfl

/-- Descent along an fppf hypercovering, using total augmentation on both sides. -/
def abelianCartesianEquivalence (ha : IsFppfHypercovering a) :
    Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} ≌ EtaleCartesian.CartesianAbelian U :=
  CategoryTheory.Equivalence.mk (abelianCartesianFunctor a) (abelianCartesianInverse a)
    (abelianCartesianUnitIso a ha) (abelianCartesianCounitIso a ha)

/-- The descent equivalence uses the all-stage inverse image. -/
theorem abelianCartesianEquivalence_functor (ha : IsFppfHypercovering a) :
    (abelianCartesianEquivalence a ha).functor = abelianCartesianFunctor a := rfl

/-- Its inverse is total direct image restricted to cartesian sheaves. -/
theorem abelianCartesianEquivalence_inverse (ha : IsFppfHypercovering a) :
    (abelianCartesianEquivalence a ha).inverse = abelianCartesianInverse a := rfl

end AlgebraicGeometry.AlgebraicSpace.Simplicial
