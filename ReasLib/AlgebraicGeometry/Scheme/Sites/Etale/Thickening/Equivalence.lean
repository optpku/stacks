module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening.Global

/-!
# The equivalence given by actual étale lifts

The inverse object is the gluing of affine lifts. Morphisms are the unique lifts
of the conjugated morphisms between reductions; the formulas below specify both
object and morphism transport, independently of a choice from essential surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i]

local instance : (smallEtalePullback i).Full :=
  AlgebraicGeometry.Etale.etaleOverPullback_full_of_isThickening i

local instance : (smallEtalePullback i).Faithful :=
  AlgebraicGeometry.Etale.etaleOverPullback_faithful_of_isThickening i

/-- The inverse of thickening base change, with the actual glued object formula. -/
def etaleOverPullbackLift : S₀.Etale ⥤ S.Etale where
  obj Y := AlgebraicGeometry.Etale.ThickeningLift.obj i Y
  map {Y Z} f := (smallEtalePullback i).preimage
    ((AlgebraicGeometry.Etale.ThickeningLift.comparison i Y).hom ≫ f ≫
      (AlgebraicGeometry.Etale.ThickeningLift.comparison i Z).inv)
  map_id Y := by
    apply (smallEtalePullback i).map_injective
    simp
  map_comp f g := by
    apply (smallEtalePullback i).map_injective
    simp [Category.assoc]

/-- Reduction of the lifted object is the prescribed object, through the actual
comparison supplied by gluing. -/
def etaleOverPullbackLift_objIso (Y : S₀.Etale) :
    (smallEtalePullback i).obj ((etaleOverPullbackLift i).obj Y) ≅ Y :=
  AlgebraicGeometry.Etale.ThickeningLift.comparison i Y

@[reassoc (attr := simp)]
theorem etaleOverPullbackLift_map {Y Z : S₀.Etale} (f : Y ⟶ Z) :
    (smallEtalePullback i).map ((etaleOverPullbackLift i).map f) =
      (etaleOverPullbackLift_objIso i Y).hom ≫ f ≫
        (etaleOverPullbackLift_objIso i Z).inv :=
  (smallEtalePullback i).map_preimage _

/-- Reducing the inverse functor recovers the identity, naturally in objects and maps. -/
def etaleOverPullbackLift_counit :
    etaleOverPullbackLift i ⋙ smallEtalePullback i ≅ 𝟭 S₀.Etale :=
  NatIso.ofComponents (etaleOverPullbackLift_objIso i) (by
    intro Y Z f
    change (smallEtalePullback i).map ((etaleOverPullbackLift i).map f) ≫
      (etaleOverPullbackLift_objIso i Z).hom =
      (etaleOverPullbackLift_objIso i Y).hom ≫ f
    simp)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison upstairs is the unique inverse image of the inverse reduction comparison. -/
def etaleOverPullbackLift_unit :
    𝟭 S.Etale ≅ smallEtalePullback i ⋙ etaleOverPullbackLift i :=
  NatIso.ofComponents
    (fun X ↦ (smallEtalePullback i).preimageIso
      (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).symm) (by
      intro X Z f
      apply (smallEtalePullback i).map_injective
      change (smallEtalePullback i).map
          (f ≫ (smallEtalePullback i).preimage
            (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj Z)).inv) =
        (smallEtalePullback i).map
          ((smallEtalePullback i).preimage
            (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).inv ≫
            (smallEtalePullback i).preimage
              ((etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).hom ≫
                (smallEtalePullback i).map f ≫
                (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj Z)).inv))
      simp only [Functor.map_comp, Functor.map_preimage]
      simp)

/-- An equivalence with the prescribed forward base-change functor and the actual
inverse obtained by gluing. -/
def thickeningEtaleEquivalence : S.Etale ≌ S₀.Etale where
  functor := smallEtalePullback i
  inverse := etaleOverPullbackLift i
  unitIso := etaleOverPullbackLift_unit i
  counitIso := etaleOverPullbackLift_counit i
  functor_unitIso_comp X := by
    change (smallEtalePullback i).map
      ((smallEtalePullback i).preimage
        (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).inv) ≫
      (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).hom = 𝟙 _
    simp

@[simp]
theorem etaleOverPullbackLift_obj_left (Y : S₀.Etale) :
    ((etaleOverPullbackLift i).obj Y).left =
      AlgebraicGeometry.Etale.ThickeningLift.glued i Y := rfl

@[simp]
theorem etaleOverPullbackLift_obj_hom (Y : S₀.Etale) :
    ((etaleOverPullbackLift i).obj Y).hom =
      AlgebraicGeometry.Etale.ThickeningLift.hom i Y := rfl

@[simp]
theorem etaleOverPullbackLift_counit_hom_app (Y : S₀.Etale) :
    (etaleOverPullbackLift_counit i).hom.app Y =
      (etaleOverPullbackLift_objIso i Y).hom := rfl

@[simp]
theorem etaleOverPullbackLift_unit_hom_map (X : S.Etale) :
    (smallEtalePullback i).map ((etaleOverPullbackLift_unit i).hom.app X) =
      (etaleOverPullbackLift_objIso i ((smallEtalePullback i).obj X)).inv :=
  (smallEtalePullback i).map_preimage _

/-- The equivalence certificate is proved from the actual two-sided construction. -/
theorem etaleOverPullbackLift_isEquivalence : (smallEtalePullback i).IsEquivalence :=
  (thickeningEtaleEquivalence i).isEquivalence_functor

end AlgebraicGeometry.Scheme
