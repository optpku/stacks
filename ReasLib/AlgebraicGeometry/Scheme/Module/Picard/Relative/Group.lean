module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Components
public import ReasLib.CategoryTheory.Sites.Sheafification.AddCommGrp

/-!
# Group structure on the relative Picard scheme

This file retains the Picard functor's group structure and identifies the degree-zero
component as an open and closed subgroup scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonObj CategoryTheory.ConcreteCategory Opposite
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.RelativePicard

/-- The Picard presheaf with its pointwise additive commutative group structure retained. -/
noncomputable def groupPresheaf {S : Scheme.{u}} (X : Over S) :
    (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of (T.unop ⊗ X).left.PicardGroup
  map g := AddCommGrpCat.ofHom (Scheme.Hom.picardPullback ((g.unop ▷ X).left))
  map_id := by
    intro T
    ext L
    exact congrArg (fun f ↦ f L) ((presheaf X).map_id T)
  map_comp := by
    intro T U V f g
    ext L
    exact congrArg (fun h ↦ h L) ((presheaf X).map_comp f g)

/-- Forgetting the group structure on `groupPresheaf X` recovers the Picard presheaf. -/
noncomputable def groupPresheafForgetIso {S : Scheme.{u}} (X : Over S) :
    groupPresheaf X ⋙ forget AddCommGrpCat ≅ presheaf X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by rfl)

/-- The group-valued fppf sheafification of the Picard presheaf. -/
noncomputable def groupFunctor {S : Scheme.{u}} (X : Over S) :
    (Over S)ᵒᵖ ⥤ GrpCat.{u + 1} :=
  (Scheme.fppfTopology.over S).sheafify (groupPresheaf X) ⋙
    AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat

/-- Forgetting the multiplicative presentation of `groupFunctor X` gives the underlying
type-valued functor of its additive sheafification. -/
noncomputable def groupFunctorToAdditiveForgetIso {S : Scheme.{u}} (X : Over S) :
    groupFunctor X ⋙ forget GrpCat ≅
      (Scheme.fppfTopology.over S).sheafify (groupPresheaf X) ⋙ forget AddCommGrpCat :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by rfl)

/-- The type-valued sheafification used in `functor X` has the same underlying values as the
corresponding sheafification functor. -/
noncomputable def functorSheafificationIso {S : Scheme.{u}} (X : Over S) :
    ((Scheme.fppfTopology.over S).sheafification (Type (u + 1))).obj (presheaf X) ≅
      (functor X).obj :=
  eqToIso (functor_val X).symm

/-- Forgetting the group structure on `groupFunctor X` recovers the relative Picard functor. -/
noncomputable def groupFunctorForgetIso {S : Scheme.{u}} (X : Over S) :
    groupFunctor X ⋙ forget GrpCat ≅ (functor X).obj :=
  groupFunctorToAdditiveForgetIso X ≪≫
    (Scheme.fppfTopology.over S).sheafifyCompIso
      (forget AddCommGrpCat.{u + 1}) (groupPresheaf X) ≪≫
    (eqToIso ((Scheme.fppfTopology.over S).sheafification_obj
      (Type (u + 1)) (groupPresheaf X ⋙ forget AddCommGrpCat))).symm ≪≫
    ((Scheme.fppfTopology.over S).sheafification (Type (u + 1))).mapIso
      (groupPresheafForgetIso X) ≪≫ functorSheafificationIso X

/-- The relative Picard scheme represents the underlying functor of `groupFunctor X`. -/
noncomputable def groupRepresentation {S : Scheme.{u}} (X : Over S)
    [(functor X).obj.IsRepresentable] :
    (groupFunctor X ⋙ forget GrpCat).RepresentableBy (scheme X) :=
  (schemeRepresentation X).ofIso (groupFunctorForgetIso X).symm

/-- The canonical group-object structure on the relative Picard scheme. -/
@[implicit_reducible]
noncomputable def schemeGrpObj {S : Scheme.{u}} (X : Over S)
    [(functor X).obj.IsRepresentable] : GrpObj (scheme X) :=
  GrpObj.ofRepresentableBy (scheme X) (groupFunctor X) (groupRepresentation X)

/-- Explicit closure laws required to regard the degree-zero locus as a group.
For higher-dimensional schemes an Euler-characteristic difference need not be
additive on line bundles, so this hypothesis must not be omitted. -/
class DegreeZeroIsSubgroup {S : Scheme.{u}} (X : Over S) : Prop where
  one_mem : ∀ T : (Over S)ᵒᵖ,
    (groupFunctorForgetIso X).hom.app T 1 ∈ (degreeSubfunctor X 0).obj T
  mul_mem : ∀ (T : (Over S)ᵒᵖ) (a b : (groupFunctor X).obj T),
    (groupFunctorForgetIso X).hom.app T a ∈ (degreeSubfunctor X 0).obj T →
    (groupFunctorForgetIso X).hom.app T b ∈ (degreeSubfunctor X 0).obj T →
    (groupFunctorForgetIso X).hom.app T (a * b) ∈ (degreeSubfunctor X 0).obj T
  inv_mem : ∀ (T : (Over S)ᵒᵖ) (a : (groupFunctor X).obj T),
    (groupFunctorForgetIso X).hom.app T a ∈ (degreeSubfunctor X 0).obj T →
    (groupFunctorForgetIso X).hom.app T a⁻¹ ∈ (degreeSubfunctor X 0).obj T

/-- On proper curves, degree is additive under tensor product and changes sign
under duality; these properties descend to the fppf Picard sheaf. -/
instance degreeZeroIsSubgroup_of_properCurve {k : Type u} [Field k]
    (X : SchemeOverField k) [Curve X] [IsProper X.hom] :
    DegreeZeroIsSubgroup X := by
  sorry

/-- At every test scheme, the degree-zero sections form a subgroup of the Picard group. -/
noncomputable def degreeZeroSectionSubgroup {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    (T : (Over S)ᵒᵖ) : Subgroup ((groupFunctor X).obj T) where
  carrier := {x | (groupFunctorForgetIso X).hom.app T x ∈ (degreeSubfunctor X 0).obj T}
  one_mem' := DegreeZeroIsSubgroup.one_mem T
  mul_mem' := fun ha hb ↦ DegreeZeroIsSubgroup.mul_mem T _ _ ha hb
  inv_mem' := fun ha ↦ DegreeZeroIsSubgroup.inv_mem T _ ha

/-- The group-valued functor of degree-zero sections of the relative Picard functor. -/
noncomputable def degreeZeroGroupFunctor {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X] :
    (Over S)ᵒᵖ ⥤ GrpCat.{u + 1} where
  obj T := GrpCat.of (degreeZeroSectionSubgroup X T)
  map f := GrpCat.ofHom
    { toFun := fun x ↦
        ⟨(groupFunctor X).map f x.1, by
          change (groupFunctorForgetIso X).hom.app _ ((groupFunctor X).map f x.1) ∈
            (degreeSubfunctor X 0).obj _
          exact ((groupFunctorForgetIso X).hom.naturality_apply f x.1).symm ▸
            (degreeSubfunctor X 0).map f x.2⟩
      map_one' := by
        apply Subtype.ext
        exact ((groupFunctor X).map f).hom.map_one
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact ((groupFunctor X).map f).hom.map_mul x.1 y.1 }
  map_id := by
    intro T
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f ↦ f x.1) ((groupFunctor X).map_id T)
  map_comp := by
    intro T U V f g
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun h ↦ h x.1) ((groupFunctor X).map_comp f g)

/-- Forgetting the group structure on `degreeZeroGroupFunctor X` recovers the degree-zero
Picard subfunctor. -/
noncomputable def degreeZeroGroupFunctorForgetIso {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X] :
    degreeZeroGroupFunctor X ⋙ forget GrpCat ≅ (degreeSubfunctor X 0).toFunctor :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso
      (((groupFunctorForgetIso X).app T).toEquiv.subtypeEquivOfSubtype
        (p := fun x ↦ x ∈ (degreeSubfunctor X 0).obj T)))
    (fun f ↦ by
      ext x
      apply Subtype.ext
      exact (groupFunctorForgetIso X).hom.naturality_apply f x.1)

/-- The degree-zero component represents the underlying functor of
`degreeZeroGroupFunctor X`. -/
noncomputable def degreeZeroGroupRepresentation {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    [(degreeSubfunctor X 0).toFunctor.IsRepresentable] :
    (degreeZeroGroupFunctor X ⋙ forget GrpCat).RepresentableBy (component X 0) :=
  (componentRepresentation X 0).ofIso (degreeZeroGroupFunctorForgetIso X).symm

/-- The canonical group-object structure on the degree-zero Picard component. -/
@[implicit_reducible]
noncomputable def componentZeroGrpObj {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    [(degreeSubfunctor X 0).toFunctor.IsRepresentable] : GrpObj (component X 0) :=
  GrpObj.ofRepresentableBy (component X 0) (degreeZeroGroupFunctor X)
    (degreeZeroGroupRepresentation X)

/-- The represented component inclusion forgets membership in the section subgroup. -/
theorem componentInclusion_group_homEquiv {S : Scheme.{u}} (X : Over S)
    [DegreeZeroIsSubgroup X] [(degreeSubfunctor X 0).toFunctor.IsRepresentable]
    [(functor X).obj.IsRepresentable] {T : Over S} (f : T ⟶ component X 0) :
    (groupRepresentation X).homEquiv (f ≫ componentInclusion X 0) =
      ((degreeZeroGroupRepresentation X).homEquiv f).val := by
  apply ((groupFunctorForgetIso X).app (op T)).toEquiv.injective
  change (groupFunctorForgetIso X).hom.app (op T)
      ((groupFunctorForgetIso X).inv.app (op T)
        ((schemeRepresentation X).homEquiv (f ≫ componentInclusion X 0))) =
    (groupFunctorForgetIso X).hom.app (op T)
      ((groupFunctorForgetIso X).inv.app (op T)
        (((componentRepresentation X 0).homEquiv f).val))
  simp only [← Iso.app_hom, ← Iso.app_inv, Iso.inv_hom_id_apply]
  exact (componentRepresentation X 0).homEquiv_map
    (schemeRepresentation X) (degreeSubfunctor X 0).ι f

set_option backward.isDefEq.respectTransparency false in
/-- The unit, multiplication, and inverse of the degree-zero component factor the
corresponding operations on the Picard scheme through its component inclusion. -/
noncomputable def componentZeroFactorization {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    [(degreeSubfunctor X 0).toFunctor.IsRepresentable]
    [(functor X).obj.IsRepresentable] :
    @GrpObj.Factorization (Over S) _ _ (component X 0) (scheme X)
      (schemeGrpObj X) (componentInclusion X 0) := by
  -- Local instance justification (proof-local temporary data): the explicit Picard group object is installed only while constructing its operation factorization.
  letI := schemeGrpObj X
  letI := componentZeroGrpObj X
  let a := degreeZeroGroupRepresentation X
  let b := groupRepresentation X
  have h {T : Over S} (f : T ⟶ component X 0) :
      b.homEquiv' (f ≫ componentInclusion X 0) = (a.homEquiv' f).val :=
    componentInclusion_group_homEquiv X f
  exact
    { one := (componentZeroGrpObj X).toMonObj.one
      mul := (componentZeroGrpObj X).toMonObj.mul
      inv := (componentZeroGrpObj X).inv
      one_hom := by
        apply b.homEquiv'.injective
        rw [h]
        change (a.homEquiv' (a.homEquiv'.symm 1)).val =
          b.homEquiv' (b.homEquiv'.symm 1)
        simp only [Equiv.apply_symm_apply]
        rfl
      mul_hom := by
        apply b.homEquiv'.injective
        rw [h]
        change (a.homEquiv' (a.homEquiv'.symm
          (a.homEquiv' (CartesianMonoidalCategory.fst _ _) *
            a.homEquiv' (CartesianMonoidalCategory.snd _ _)))).val =
          b.homEquiv' ((componentInclusion X 0 ⊗ₘ componentInclusion X 0) ≫
            b.homEquiv'.symm (b.homEquiv' (CartesianMonoidalCategory.fst _ _) *
              b.homEquiv' (CartesianMonoidalCategory.snd _ _)))
        simp only [Equiv.apply_symm_apply, b.homEquiv'_comp, map_mul]
        simp only [← b.homEquiv'_comp]
        simp only [CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.tensorHom_snd]
        exact congrArg₂ (· * ·)
          (componentInclusion_group_homEquiv X (CartesianMonoidalCategory.fst _ _)).symm
          (componentInclusion_group_homEquiv X (CartesianMonoidalCategory.snd _ _)).symm
      inv_hom := by
        apply b.homEquiv'.injective
        rw [h]
        change (a.homEquiv' (a.homEquiv'.symm (a.homEquiv' (𝟙 _))⁻¹)).val =
          b.homEquiv' (componentInclusion X 0 ≫
            b.homEquiv'.symm (b.homEquiv' (𝟙 _))⁻¹)
        simp only [Equiv.apply_symm_apply, b.homEquiv'_comp, map_inv]
        simp only [← b.homEquiv'_comp, Category.comp_id]
        exact congrArg Inv.inv
          (by simpa only [Category.id_comp] using (h (𝟙 (component X 0))).symm) }

/-- The component-zero factorization satisfies the unit, multiplication, and inverse
compatibility equations. -/
theorem componentZeroFactorization_spec {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    [(degreeSubfunctor X 0).toFunctor.IsRepresentable]
    [(functor X).obj.IsRepresentable] :
    @GrpObj.Factorization.one (Over S) _ _ (component X 0) (scheme X)
        (schemeGrpObj X) (componentInclusion X 0) (componentZeroFactorization X) ≫
        componentInclusion X 0 =
        (schemeGrpObj X).toMonObj.one ∧
      @GrpObj.Factorization.mul (Over S) _ _ (component X 0) (scheme X)
          (schemeGrpObj X) (componentInclusion X 0) (componentZeroFactorization X) ≫
          componentInclusion X 0 =
        (componentInclusion X 0 ⊗ₘ componentInclusion X 0) ≫
          (schemeGrpObj X).toMonObj.mul ∧
      @GrpObj.Factorization.inv (Over S) _ _ (component X 0) (scheme X)
          (schemeGrpObj X) (componentInclusion X 0) (componentZeroFactorization X) ≫
          componentInclusion X 0 =
        componentInclusion X 0 ≫ (schemeGrpObj X).inv := by
  letI := schemeGrpObj X
  exact (componentZeroFactorization X).spec

/-- The inclusion of the degree-zero component preserves the Picard group-object
operations. -/
theorem componentZeroInclusion_isMonHom {S : Scheme.{u}} (X : Over S) [DegreeZeroIsSubgroup X]
    [(degreeSubfunctor X 0).toFunctor.IsRepresentable]
    [(functor X).obj.IsRepresentable] :
    @IsMonHom (Over S) _ _ (component X 0) (scheme X)
      (componentZeroGrpObj X).toMonObj (schemeGrpObj X).toMonObj
      (componentInclusion X 0) := by
  letI := schemeGrpObj X
  letI := componentZeroGrpObj X
  exact
    { one_hom := (componentZeroFactorization X).one_hom
      mul_hom := (componentZeroFactorization X).mul_hom }

/-- The degree-zero component is the closed subgroup scheme of the Picard scheme whose
inclusion is `componentInclusion X 0`. -/
noncomputable def degreeZeroClosedSubgroup
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] :
    @Scheme.ClosedSubgroup _ (scheme X) (schemeGrpObj X) := by
  -- Local instance justification (proof-local temporary data): the explicit Picard group object is installed only for the closed-subgroup constructor.
  letI := schemeGrpObj X
  -- Local instance justification (proof-local temporary data): the explicit degree-zero group object is installed only for the closed-subgroup constructor.
  letI := componentZeroGrpObj X
  -- Local instance justification (proof-local temporary data): the named preservation theorem is installed only for the closed-subgroup constructor.
  letI : IsMonHom (componentInclusion X 0) := componentZeroInclusion_isMonHom X
  exact Scheme.ClosedSubgroup.mk (componentInclusion X 0)

/-- The closed subgroup scheme's underlying inclusion is the degree-zero component
inclusion. -/
theorem degreeZeroClosedSubgroup_inclusion
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] :
    @Scheme.ClosedSubgroup.inclusion _ (scheme X) (schemeGrpObj X)
      (degreeZeroClosedSubgroup X) = componentInclusion X 0 := by
  rfl

/-- The inclusion of the degree-zero closed subgroup scheme is also an open immersion. -/
instance degreeZeroClosedSubgroup_isOpenImmersion
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] :
    IsOpenImmersion
      (@Scheme.ClosedSubgroup.inclusion _ (scheme X) (schemeGrpObj X)
        (degreeZeroClosedSubgroup X)).left := by
  change IsOpenImmersion (componentInclusion X 0).left
  infer_instance

-- Specialize the proved Picard representative instance to the scheme-module presentation.
local instance picardRepresentative_invertible {Y : Scheme.{u}} (x : Y.PicardGroup) :
    Scheme.Modules.Invertible (Scheme.PicardGroup.repr x) :=
  MonoidalCategory.PicardGroup.reprIsInvertible x

/-- Curve degree is invariant under isomorphism of invertible modules. -/
theorem curveDegreeOfInvertible_eq_of_iso {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hdim : topologicalKrullDim Y ≤ 1)
    {L M : Y.Modules} [Scheme.Modules.Invertible L] [Scheme.Modules.Invertible M]
    (e : L ≅ M) :
    Scheme.Modules.curveDegreeOfInvertible f hdim L =
      Scheme.Modules.curveDegreeOfInvertible f hdim M := by
  simp only [Scheme.Modules.curveDegreeOfInvertible, Scheme.Modules.curveDegree,
    Nat.cast_one, _root_.one_mul]
  congr 1
  unfold Scheme.Hom.eulerCharacteristic GradedObject.eulerChar
  apply finsum_congr
  intro i
  rw [LinearEquiv.finrank_eq ((Scheme.Hom.cohomologyFunctor f i).mapIso e).toLinearEquiv]

/-- The zero Picard class has curve degree zero. -/
theorem curveDegree_picard_zero {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hdim : topologicalKrullDim Y ≤ 1) :
    Scheme.Modules.curveDegreeOfInvertible f hdim
      (Scheme.PicardGroup.repr (0 : Y.PicardGroup)) = 0 := by
  let e : Scheme.PicardGroup.repr (0 : Y.PicardGroup) ≅
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
    Scheme.PicardGroup.reprZeroIso ≪≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit
        (J := Opens.grothendieckTopology Y.toTopCat) (𝒪 := Y.𝒪)).symm
  rw [curveDegreeOfInvertible_eq_of_iso f hdim e]
  simp [Scheme.Modules.curveDegreeOfInvertible, Scheme.Modules.curveDegree]

/-- Tensor product makes curve degree additive on Picard classes. -/
theorem curveDegree_picard_add {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hdim : topologicalKrullDim Y ≤ 1) (x y : Y.PicardGroup) :
    Scheme.Modules.curveDegreeOfInvertible f hdim (Scheme.PicardGroup.repr (x + y)) =
      Scheme.Modules.curveDegreeOfInvertible f hdim (Scheme.PicardGroup.repr x) +
        Scheme.Modules.curveDegreeOfInvertible f hdim (Scheme.PicardGroup.repr y) := by
  letI : Scheme.Modules.Invertible (Scheme.PicardGroup.repr x ⊗ Scheme.PicardGroup.repr y) :=
    MonoidalCategory.isInvertibleObject.tensor _ _
  rw [curveDegreeOfInvertible_eq_of_iso f hdim (Scheme.PicardGroup.reprAddIso x y)]
  letI := Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible
    (Scheme.PicardGroup.repr x)
  letI := Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible
    (Scheme.PicardGroup.repr y)
  simpa only [Scheme.Modules.curveDegreeOfInvertible, Nat.cast_one, _root_.one_mul,
    add_comm] using
    Scheme.Modules.curveDegree_tensor_eq_rank_mul_curveDegree_add_rank_mul_curveDegree
      f hdim (Scheme.PicardGroup.repr x) 1 (Scheme.PicardGroup.repr y) 1

/-- The additive subgroup of `k`-valued Picard classes carried by the degree-zero
subgroup scheme. -/
noncomputable def degreeZeroClasses
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] : AddSubgroup X.left.PicardGroup where
  carrier := degreeClasses X 0
  zero_mem' := curveDegree_picard_zero X.hom (topologicalKrullDim_eq_one X).le
  add_mem' := by
    intro x y hx hy
    change Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr (x + y)) = 0
    rw [curveDegree_picard_add]
    change Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr x) = 0 at hx
    change Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr y) = 0 at hy
    rw [hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr x) = 0 at hx
    change Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr (-x)) = 0
    have h := curveDegree_picard_add X.hom (topologicalKrullDim_eq_one X).le x (-x)
    rw [add_neg_cancel, curveDegree_picard_zero, hx, zero_add] at h
    exact h.symm

/-- The degree-zero Picard subgroup has exactly the degree-zero Picard classes as elements. -/
theorem mem_degreeZeroClasses
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] (x : X.left.PicardGroup) :
    x ∈ degreeZeroClasses X ↔ x ∈ degreeClasses X 0 := Iff.rfl

/-- The `k`-points of the degree-zero subgroup scheme are classified by degree-zero
invertible-module classes. -/
theorem degreeZeroClosedSubgroup_kPoints
    {k : Type u} [Field k] [IsSepClosed k] (X : SchemeOverField k) [Curve X]
    [Smooth X.hom] [Projective X.hom] :
    Function.Bijective
      (degreeClassToComponentPoint X 0 :
        degreeClasses X 0 →
          ((𝟙_ (SchemeOverField k)) ⟶ (degreeZeroClosedSubgroup X).left.X)) := by
  exact degreeClassToComponentPoint_bijective X 0

end AlgebraicGeometry.RelativePicard
