module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.InjectiveResolution.ExactMap

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {B : Type u'} [Category.{v'} B] [Abelian B]
variable (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (L.obj X))

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the target resolution extends across the mapped source augmentation. -/
private def zero : L.obj (I.cocomplex.X 0) ⟶ J.cocomplex.X 0 :=
  Injective.factorThru (J.ι.f 0) (L.map (I.ι.f 0))

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The extended augmentation annihilates the first target differential after restriction. -/
theorem zeroCondition :
    L.map (I.ι.f 0) ≫ (zero L I J ≫ J.cocomplex.d 0 1) = 0 := by
  rw [← Category.assoc, zero, Injective.comp_factorThru]
  exact J.ι_f_zero_comp_complex_d

set_option backward.privateInPublic true in
/-- Exactness extends the degree-zero comparison to degree one. -/
private def one : L.obj (I.cocomplex.X 1) ⟶ J.cocomplex.X 1 :=
  (I.exact₀.map L).descToInjective (zero L I J ≫ J.cocomplex.d 0 1)
    (zeroCondition L I J)

/-- Two consecutive commuting components annihilate the next target differential. -/
theorem stepCondition (degree : ℕ)
    (first : L.obj (I.cocomplex.X degree) ⟶ J.cocomplex.X degree)
    (second : L.obj (I.cocomplex.X (degree + 1)) ⟶ J.cocomplex.X (degree + 1))
    (comm : first ≫ J.cocomplex.d degree (degree + 1) =
      L.map (I.cocomplex.d degree (degree + 1)) ≫ second) :
    L.map (I.cocomplex.d degree (degree + 1)) ≫
      (second ≫ J.cocomplex.d (degree + 1) (degree + 2)) = 0 := by
  rw [← Category.assoc, ← comm, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

set_option backward.privateInPublic true in
/-- An exact additive image of a resolution admits a comparison to an injective resolution
of the image object, without requiring the image terms to be injective. -/
def map : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex :=
  CochainComplex.mkHom _ _ (zero L I J) (one L I J)
    ((I.exact₀.map L).comp_descToInjective
      (zero L I J ≫ J.cocomplex.d 0 1) (zeroCondition L I J)).symm
    (fun degree components =>
      ⟨(I.exact_succ degree |>.map L).descToInjective
          (components.2.1 ≫ J.cocomplex.d (degree + 1) (degree + 2))
          (stepCondition L I J degree components.1 components.2.1 components.2.2),
        ((I.exact_succ degree |>.map L).comp_descToInjective
          (components.2.1 ≫ J.cocomplex.d (degree + 1) (degree + 2))
          (stepCondition L I J degree components.1 components.2.1 components.2.2)).symm⟩)

/-- The comparison intertwines the mapped augmentation with the target augmentation. -/
theorem map_ι : L.map (I.ι.f 0) ≫ (map L I J).f 0 = J.ι.f 0 := by
  change L.map (I.ι.f 0) ≫ zero L I J = J.ι.f 0
  exact Injective.comp_factorThru _ _

set_option backward.isDefEq.respectTransparency false in
/-- A map out of the exact image resolution which vanishes on the augmentation
is null-homotopic. The image terms need not be injective. -/
theorem nullHomotopic_of_augmentation {Y : B} (J : InjectiveResolution Y)
    (f : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (comm : L.map (I.ι.f 0) ≫ f.f 0 = 0) : Nonempty (Homotopy f 0) := by
  let K := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let h₀ : K.X 1 ⟶ J.cocomplex.X 0 := (I.exact₀.map L).descToInjective (f.f 0) comm
  have h₀_comp : K.d 0 1 ≫ h₀ = f.f 0 :=
    (I.exact₀.map L).comp_descToInjective _ _
  have w₁ : K.d 0 1 ≫ (f.f 1 - h₀ ≫ J.cocomplex.d 0 1) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, h₀_comp,
      ← HomologicalComplex.Hom.comm, sub_self]
  let h₁ : K.X 2 ⟶ J.cocomplex.X 1 :=
    (I.exact_succ 0 |>.map L).descToInjective _ w₁
  have h₁_comp : K.d 1 2 ≫ h₁ = f.f 1 - h₀ ≫ J.cocomplex.d 0 1 :=
    (I.exact_succ 0 |>.map L).comp_descToInjective _ _
  refine ⟨Homotopy.mkCoinductive f h₀ h₀_comp.symm h₁ ?_ ?_⟩
  · rw [h₁_comp]
    abel
  · rintro n ⟨g, g', w⟩
    have vanishes : K.d (n + 1) (n + 2) ≫
        (f.f (n + 2) - g' ≫ J.cocomplex.d (n + 1) (n + 2)) = 0 := by
      rw [Preadditive.comp_sub, ← HomologicalComplex.Hom.comm, w,
        Preadditive.add_comp, Category.assoc, Category.assoc,
        HomologicalComplex.d_comp_d, comp_zero, zero_add, sub_self]
    refine ⟨(I.exact_succ (n + 1) |>.map L).descToInjective _ vanishes, ?_⟩
    have h_comp : K.d (n + 2) (n + 3) ≫
        (I.exact_succ (n + 1) |>.map L).descToInjective _ vanishes =
          f.f (n + 2) - g' ≫ J.cocomplex.d (n + 1) (n + 2) :=
      (I.exact_succ (n + 1) |>.map L).comp_descToInjective _ _
    rw [h_comp]
    abel

/-- The original same-object null-homotopy interface. -/
theorem nullHomotopic_of_ι
    (f : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (comm : L.map (I.ι.f 0) ≫ f.f 0 = 0) : Nonempty (Homotopy f 0) :=
  nullHomotopic_of_augmentation L I J f comm

set_option backward.isDefEq.respectTransparency false in
/-- Augmentation-compatible lifts of the same morphism are homotopic. Only the
source image needs to be exact; its terms need not be injective. -/
theorem homotopic_of_augmentation {Y : B} (J : InjectiveResolution Y)
    (a : L.obj X ⟶ Y)
    (f g : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hf : L.map (I.ι.f 0) ≫ f.f 0 = a ≫ J.ι.f 0)
    (hg : L.map (I.ι.f 0) ≫ g.f 0 = a ≫ J.ι.f 0) : Nonempty (Homotopy f g) := by
  obtain ⟨h⟩ := nullHomotopic_of_augmentation L I J (f - g) (by
    change L.map (I.ι.f 0) ≫ (f.f 0 - g.f 0) = 0
    rw [Preadditive.comp_sub, hf, hg, sub_self])
  exact ⟨Homotopy.equivSubZero.invFun h⟩

/-- Additive functors and homology cannot distinguish augmentation-compatible
lifts. This computes the actual induced morphisms, without assuming their equality. -/
theorem homologyMap_eq_of_augmentation {Y : B} (J : InjectiveResolution Y)
    (a : L.obj X ⟶ Y)
    (f g : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hf : L.map (I.ι.f 0) ≫ f.f 0 = a ≫ J.ι.f 0)
    (hg : L.map (I.ι.f 0) ≫ g.f 0 = a ≫ J.ι.f 0)
    {D : Type*} [Category* D] [Abelian D] (H : B ⥤ D) [H.Additive] (n : ℕ) :
    HomologicalComplex.homologyMap ((H.mapHomologicalComplex _).map f) n =
      HomologicalComplex.homologyMap ((H.mapHomologicalComplex _).map g) n := by
  obtain ⟨h⟩ := homotopic_of_augmentation L I J a f g hf hg
  exact (H.mapHomotopy h).homologyMap_eq n

set_option backward.isDefEq.respectTransparency false in
/-- Any two comparisons extending the target augmentation are homotopic, even
when the exact functor does not preserve injective objects. -/
theorem homotopic_of_ι
    (f g : (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hf : L.map (I.ι.f 0) ≫ f.f 0 = J.ι.f 0)
    (hg : L.map (I.ι.f 0) ≫ g.f 0 = J.ι.f 0) : Nonempty (Homotopy f g) := by
  obtain ⟨h⟩ := nullHomotopic_of_ι L I J (f - g) (by
    change L.map (I.ι.f 0) ≫ (f.f 0 - g.f 0) = 0
    rw [Preadditive.comp_sub, hf, hg, sub_self])
  exact ⟨Homotopy.equivSubZero.invFun h⟩

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual resolution comparison, up to homotopy. -/
theorem map_naturality {Y : A} (m : X ⟶ Y) (I' : InjectiveResolution Y)
    (J' : InjectiveResolution (L.obj Y)) :
    Nonempty (Homotopy
      ((L.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc m I' I) ≫ map L I' J')
      (map L I J ≫ InjectiveResolution.desc (L.map m) J' J)) := by
  apply homotopic_of_augmentation L I J' (L.map m)
  · change L.map (I.ι.f 0) ≫ (L.map ((InjectiveResolution.desc m I' I).f 0) ≫
      (map L I' J').f 0) = _
    rw [← Category.assoc, ← L.map_comp, InjectiveResolution.desc_commutes_zero,
      L.map_comp, Category.assoc, map_ι]
  · change L.map (I.ι.f 0) ≫ ((map L I J).f 0 ≫
      (InjectiveResolution.desc (L.map m) J' J).f 0) = _
    rw [← Category.assoc, map_ι, InjectiveResolution.desc_commutes_zero]

section Composition

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {D : Type*} [Category* D] [Abelian D]
variable (M : B ⥤ D) [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for a composite exact functor is homotopic to the composite
of the specified comparisons. No compatibility of chosen resolutions is assumed. -/
theorem map_comp (K : InjectiveResolution (M.obj (L.obj X))) :
    Nonempty (Homotopy (map (L ⋙ M) I K)
      ((M.mapHomologicalComplex (ComplexShape.up ℕ)).map (map L I J) ≫ map M J K)) := by
  apply homotopic_of_augmentation (L ⋙ M) I K (𝟙 _)
  · simpa using map_ι (L ⋙ M) I K
  · change M.map (L.map (I.ι.f 0)) ≫
      (M.map ((map L I J).f 0) ≫ (map M J K).f 0) = _
    rw [← Category.assoc, ← M.map_comp, map_ι, map_ι, Category.id_comp]

end Composition

set_option backward.isDefEq.respectTransparency false in
/-- Transport along a natural transformation of exact functors is compatible
with the specified comparisons up to homotopy. In particular this applies to
the hom and inv of a horizontal natural isomorphism. -/
theorem map_transport (L' : A ⥤ B) [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] (e : L ⟶ L')
    (J' : InjectiveResolution (L'.obj X)) :
    Nonempty (Homotopy
      ((NatTrans.mapHomologicalComplex e (ComplexShape.up ℕ)).app I.cocomplex ≫
        map L' I J')
      (map L I J ≫ InjectiveResolution.desc (e.app X) J' J)) := by
  apply homotopic_of_augmentation L I J' (e.app X)
  · change L.map (I.ι.f 0) ≫ (e.app (I.cocomplex.X 0) ≫ (map L' I J').f 0) = _
    rw [← Category.assoc, e.naturality, Category.assoc, map_ι]
    simp only [CochainComplex.single₀_obj_zero]
  · change L.map (I.ι.f 0) ≫ ((map L I J).f 0 ≫
      (InjectiveResolution.desc (e.app X) J' J).f 0) = _
    rw [← Category.assoc, map_ι, InjectiveResolution.desc_commutes_zero]

end CategoryTheory.InjectiveResolution.ExactMap
