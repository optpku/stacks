module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Group
public import ReasLib.CategoryTheory.RepresentablePresheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [Projective X.hom]

/-- The degree-zero Picard component is a group object. -/
instance instComponentZeroGrpObj : GrpObj (component X 0) :=
  componentZeroGrpObj X

/-- The structure morphism of the degree-zero Picard component is geometrically integral. -/
instance instGeometricallyIntegral_componentZero :
    GeometricallyIntegral (component X 0).hom := by
  letI : GeometricallyReduced (component X 0).hom :=
    (SchemeOverField.geometricallyReduced_iff_morphismGeometricallyReduced
      (component X 0)).mp
      (SchemeOverField.geometricallyReduced_of_isReduced_of_perfectField
        (component X 0))
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- The degree-zero Picard component of a smooth projective curve is an abelian variety. -/
instance instAbelianVariety_componentZero : AbelianVariety (component X 0) :=
  inferInstance

/-- Pullback along a curve endomorphism on the Picard presheaf. -/
def pullbackPresheaf (φ : X ⟶ X) : presheaf X ⟶ presheaf X where
  app T := TypeCat.ofHom (Scheme.Hom.picardPullback ((T.unop ◁ φ).left))
  naturality T U g := by
    ext x
    change Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ x) =
      Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ x)
    rw [← Scheme.Hom.picardPullback_comp_apply,
      ← Scheme.Hom.picardPullback_comp_apply]
    congr 2
    exact congrArg (fun h : U.unop ⊗ X ⟶ T.unop ⊗ X ↦ h.left)
      (MonoidalCategory.whisker_exchange g.unop φ)

/-- Pullback of Picard classes is computed by `Scheme.Hom.picardPullback`. -/
theorem pullbackPresheaf_app (φ : X ⟶ X) (T : (Over (Spec (CommRingCat.of k)))ᵒᵖ)
    (x : (presheaf X).obj T) :
    (pullbackPresheaf X φ).app T x =
      Scheme.Hom.picardPullback ((T.unop ◁ φ).left) x := rfl

/-- Pullback along the identity is the identity of the Picard presheaf. -/
theorem pullbackPresheaf_id : pullbackPresheaf X (𝟙 X) = 𝟙 (presheaf X) := by
  ext T x
  change Scheme.Hom.picardPullback _ x = x
  simp
  rfl

/-- Picard pullback is contravariant under composition of curve endomorphisms. -/
theorem pullbackPresheaf_comp (φ ψ : X ⟶ X) :
    pullbackPresheaf X (φ ≫ ψ) =
      pullbackPresheaf X ψ ≫ pullbackPresheaf X φ := by
  ext T x
  change Scheme.Hom.picardPullback _ x =
    Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ x)
  rw [← Scheme.Hom.picardPullback_comp_apply]
  congr 2
  exact congrArg (fun h : T.unop ⊗ X ⟶ T.unop ⊗ X ↦ h.left)
    (MonoidalCategory.whiskerLeft_comp T.unop φ ψ)

/-- Sheafification of Picard pullback along a curve endomorphism. -/
def pullbackFunctor (φ : X ⟶ X) : functor X ⟶ functor X :=
  (plusPlusSheaf
      (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) (Type (u + 1))).map
    (pullbackPresheaf X φ)

/-- Picard pullback preserves the degree-zero subfunctor. -/
theorem pullbackFunctor_range_degreeZero (φ : X ⟶ X) :
    Subfunctor.range ((degreeSubfunctor X 0).ι ≫ (pullbackFunctor X φ).hom) ≤
      degreeSubfunctor X 0 := sorry

/-- The degree-zero subfunctor map induced by Picard pullback. -/
def pullbackDegreeZero (φ : X ⟶ X) :
    (degreeSubfunctor X 0).toFunctor ⟶ (degreeSubfunctor X 0).toFunctor :=
  Subfunctor.lift ((degreeSubfunctor X 0).ι ≫ (pullbackFunctor X φ).hom)
    (pullbackFunctor_range_degreeZero X φ)

/-- The Jacobian endomorphism induced by pullback along a curve endomorphism. -/
def pullbackComponentHom (φ : X ⟶ X) : component X 0 ⟶ component X 0 :=
  (componentRepresentation X 0).map (componentRepresentation X 0)
    (pullbackDegreeZero X φ)

/-- Identity endomorphisms induce the identity on the Jacobian. -/
theorem pullbackComponentHom_id :
    pullbackComponentHom X (𝟙 X) = 𝟙 (component X 0) := by
  have h : pullbackDegreeZero X (𝟙 X) = 𝟙 _ := by
    apply (cancel_mono (degreeSubfunctor X 0).ι).1
    simp [pullbackDegreeZero, pullbackFunctor, pullbackPresheaf_id]
    exact Category.comp_id _
  simp only [pullbackComponentHom, h, Functor.RepresentableBy.map_id]

/-- Jacobian pullback is contravariant in the curve endomorphism. -/
theorem pullbackComponentHom_comp (φ ψ : X ⟶ X) :
    pullbackComponentHom X (φ ≫ ψ) =
      pullbackComponentHom X ψ ≫ pullbackComponentHom X φ := by
  have h : pullbackDegreeZero X (φ ≫ ψ) =
      pullbackDegreeZero X ψ ≫ pullbackDegreeZero X φ := by
    apply (cancel_mono (degreeSubfunctor X 0).ι).1
    simp [pullbackDegreeZero, Category.assoc, pullbackFunctor, pullbackPresheaf_comp]
    rfl
  simp only [pullbackComponentHom, h]
  exact Functor.RepresentableBy.map_comp _ _ _ _ _

/-- Pullback along a curve endomorphism preserves degree-zero Picard classes. -/
theorem picardPullback_mem_degreeClasses_zero (φ : X ⟶ X)
    (x : degreeClasses X 0) :
    Scheme.Hom.picardPullback φ.left x.1 ∈ degreeClasses X 0 := sorry

/-- On rational points of `Pic^0`, Jacobian pullback agrees with Picard pullback. -/
theorem pullbackComponentHom_picardPullback (φ : X ⟶ X)
    (x : degreeClasses X 0) :
    degreeClassToComponentPoint X 0 x ≫ pullbackComponentHom X φ =
      degreeClassToComponentPoint X 0
        ⟨Scheme.Hom.picardPullback φ.left x.1,
          picardPullback_mem_degreeClasses_zero X φ x⟩ := by
  apply (componentRepresentation X 0).homEquiv.injective
  dsimp only [pullbackComponentHom]
  rw [Functor.RepresentableBy.homEquiv_map]
  simp only [degreeClassToComponentPoint, Equiv.apply_symm_apply]
  apply Subtype.ext
  change ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafifyMap (pullbackPresheaf X φ)).app _
      (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify (presheaf X)).app _
        (Scheme.Hom.picardPullback (λ_ X).hom.left x.1)) =
    ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify (presheaf X)).app _
      (Scheme.Hom.picardPullback (λ_ X).hom.left
        (Scheme.Hom.picardPullback φ.left x.1))
  have hn := ConcreteCategory.congr_hom (congr_app
      ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify_naturality
        (pullbackPresheaf X φ)) (op (𝟙_ (SchemeOverField k))))
    (Scheme.Hom.picardPullback (λ_ X).hom.left x.1)
  change ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify (presheaf X)).app _
      ((pullbackPresheaf X φ).app _ (Scheme.Hom.picardPullback (λ_ X).hom.left x.1)) =
    ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafifyMap (pullbackPresheaf X φ)).app _
      (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify (presheaf X)).app _
        (Scheme.Hom.picardPullback (λ_ X).hom.left x.1)) at hn
  rw [← hn]
  have hp : (pullbackPresheaf X φ).app (op (𝟙_ (SchemeOverField k)))
      (Scheme.Hom.picardPullback (λ_ X).hom.left x.1) =
      Scheme.Hom.picardPullback (λ_ X).hom.left
        (Scheme.Hom.picardPullback φ.left x.1) := by
    change Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ x.1) =
      Scheme.Hom.picardPullback _ (Scheme.Hom.picardPullback _ x.1)
    rw [← Scheme.Hom.picardPullback_comp_apply,
      ← Scheme.Hom.picardPullback_comp_apply]
    congr 2
    exact congrArg (fun f : (𝟙_ (SchemeOverField k)) ⊗ X ⟶ X ↦ f.left)
      (MonoidalCategory.leftUnitor_naturality φ)
  exact congrArg (fun z => ConcreteCategory.hom
      (((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).toSheafify
        (presheaf X)).app (op (𝟙_ (SchemeOverField k)))) z) hp

/-- Picard pullback with the additive group structure retained. -/
def pullbackGroupPresheaf (φ : X ⟶ X) : groupPresheaf X ⟶ groupPresheaf X where
  app T := AddCommGrpCat.ofHom (Scheme.Hom.picardPullback ((T.unop ◁ φ).left))
  naturality T U g := by
    apply (forget AddCommGrpCat).map_injective
    exact (pullbackPresheaf X φ).naturality g

/-- The group-valued sheafification of Picard pullback. -/
def pullbackGroupFunctor (φ : X ⟶ X) : groupFunctor X ⟶ groupFunctor X :=
  Functor.whiskerRight
    ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafifyMap
      (pullbackGroupPresheaf X φ))
    (AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the group-valued pullback gives the type-valued Picard pullback. -/
theorem pullbackGroupFunctor_forget (φ : X ⟶ X) :
    Functor.whiskerRight (pullbackGroupFunctor X φ) (forget GrpCat) ≫
        (groupFunctorForgetIso X).hom =
      (groupFunctorForgetIso X).hom ≫ (pullbackFunctor X φ).hom := by
  have hn := ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafificationWhiskerRightIso (forget AddCommGrpCat.{u + 1})).hom.naturality
      (pullbackGroupPresheaf X φ)
  have hforget : (groupFunctorForgetIso X).hom =
      ((Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafifyCompIso
        (forget AddCommGrpCat.{u + 1}) (groupPresheaf X)).hom := by
    change (𝟙 _ ≫ _ ≫
      (Scheme.fppfTopology.over (Spec (CommRingCat.of k))).sheafifyMap (𝟙 (presheaf X)) ≫ 𝟙 _) = _
    simp
  rw [hforget]
  exact hn

set_option backward.isDefEq.respectTransparency false in
/-- Jacobian pullback of a curve endomorphism is a group-scheme morphism. -/
instance instIsMonHom_pullbackComponentHom (φ : X ⟶ X) :
    IsMonHom (pullbackComponentHom X φ) := by
  let a := degreeZeroGroupRepresentation X
  have h {T : SchemeOverField k} (f : T ⟶ component X 0) :
      (a.homEquiv (f ≫ pullbackComponentHom X φ)).val =
        (pullbackGroupFunctor X φ).app (op T) (a.homEquiv f).val := by
    apply ((groupFunctorForgetIso X).app (op T)).toEquiv.injective
    change (groupFunctorForgetIso X).hom.app (op T)
        ((groupFunctorForgetIso X).inv.app (op T)
          (((componentRepresentation X 0).homEquiv
            (f ≫ pullbackComponentHom X φ)).val)) = _
    simp only [← Iso.app_hom, ← Iso.app_inv, Iso.inv_hom_id_apply]
    rw [pullbackComponentHom, Functor.RepresentableBy.homEquiv_map]
    change (pullbackFunctor X φ).hom.app (op T)
        ((componentRepresentation X 0).homEquiv f).val = _
    have hn := ConcreteCategory.congr_hom
      (congr_app (pullbackGroupFunctor_forget X φ).symm (op T)) (a.homEquiv f).val
    change (pullbackFunctor X φ).hom.app (op T)
        ((groupFunctorForgetIso X).hom.app (op T) (a.homEquiv f).val) =
      (groupFunctorForgetIso X).hom.app (op T)
        ((pullbackGroupFunctor X φ).app (op T) (a.homEquiv f).val) at hn
    have he : (groupFunctorForgetIso X).hom.app (op T) (a.homEquiv f).val =
        ((componentRepresentation X 0).homEquiv f).val := by
      change (groupFunctorForgetIso X).hom.app (op T)
        ((groupFunctorForgetIso X).inv.app (op T)
          (((componentRepresentation X 0).homEquiv f).val)) = _
      simp only [← Iso.app_hom, ← Iso.app_inv, Iso.inv_hom_id_apply]
    rw [he] at hn
    exact hn
  have hone {T : SchemeOverField k} : a.homEquiv (1 : T ⟶ component X 0) = 1 := by
    change a.homEquiv' (CartesianMonoidalCategory.toUnit T ≫ a.homEquiv'.symm 1) = 1
    simp only [a.homEquiv'_comp, Equiv.apply_symm_apply, map_one]
  have hmul {T : SchemeOverField k} (f g : T ⟶ component X 0) :
      a.homEquiv (f * g) = a.homEquiv f * a.homEquiv g := by
    change a.homEquiv' (CartesianMonoidalCategory.lift f g ≫
      a.homEquiv'.symm (a.homEquiv' (CartesianMonoidalCategory.fst _ _) *
        a.homEquiv' (CartesianMonoidalCategory.snd _ _))) = _
    simp only [a.homEquiv'_comp, Equiv.apply_symm_apply, map_mul]
    simp only [← a.homEquiv'_comp, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd]
    rfl
  constructor
  · simp only [MonObj.one_eq_one]
    apply a.homEquiv.injective
    apply Subtype.ext
    rw [h]
    change (pullbackGroupFunctor X φ).app _ (a.homEquiv (1 : _ ⟶ _)).val =
      (a.homEquiv (1 : _ ⟶ _)).val
    rw [hone]
    exact ((pullbackGroupFunctor X φ).app _).hom.map_one
  · simp only [MonObj.mul_eq_mul, MonObj.comp_mul,
      CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd]
    apply a.homEquiv.injective
    apply Subtype.ext
    change (a.homEquiv
        ((CartesianMonoidalCategory.fst _ _ * CartesianMonoidalCategory.snd _ _) ≫
          pullbackComponentHom X φ)).val =
      (a.homEquiv
        ((CartesianMonoidalCategory.fst _ _ ≫ pullbackComponentHom X φ) *
          (CartesianMonoidalCategory.snd _ _ ≫ pullbackComponentHom X φ))).val
    rw [h, hmul, hmul]
    change (pullbackGroupFunctor X φ).app _
        ((a.homEquiv (CartesianMonoidalCategory.fst _ _)).val *
          (a.homEquiv (CartesianMonoidalCategory.snd _ _)).val) = _
    rw [((pullbackGroupFunctor X φ).app _).hom.map_mul]
    change _ = (a.homEquiv (_ ≫ pullbackComponentHom X φ)).val *
      (a.homEquiv (_ ≫ pullbackComponentHom X φ)).val
    rw [h, h]

end AlgebraicGeometry.RelativePicard
