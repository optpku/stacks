module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import Mathlib.Algebra.Category.ModuleCat.AB
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Transport
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.Linear.Ideal.Nilpotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness of homotopy limits

@stack 091W

Derived completeness is closed under sequential homotopy limits.  Nilpotent ideal actions and
power-torsion systems are exposed as separate, reusable specializations of that closure principle.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommSemiring A]
variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear A C]

/-- A sequential inverse system is power torsion with respect to `I` when `I` acts nilpotently on
every stage. -/
@[stacks 091W "power-torsion inverse system"]
def IsPowerTorsion (K : SequentialInverseSystem C) (I : Ideal A) : Prop :=
  ∀ n : ℕ, I.IsNilpotentOn (K.obj (Opposite.op n))

end CategoryTheory.SequentialInverseSystem

namespace Ideal.IsNilpotentOn

variable {A : Type u} [CommRing A]

/-- A nilpotent action of `I` on a derived `A`-module makes it derived complete with respect to
`I`. -/
@[stacks 091W "power-annihilated derived objects are derived complete"]
theorem isDerivedComplete {K : DerivedCategory (ModuleCat.{u, u} A)} {I : Ideal A}
    (hK : I.IsNilpotentOn K) :
    K.IsDerivedCompleteWithRespectTo I := sorry

end Ideal.IsNilpotentOn

namespace CategoryTheory.DerivedCategory

variable {A : Type u} [CommRing A]

/-- The elementwise power formula for a nilpotent ideal action implies derived completeness. -/
@[stacks 091W "power-annihilated derived objects are derived complete"]
theorem isDerivedComplete_of_pow_smul_id_eq_zero
    {K : DerivedCategory (ModuleCat.{u, u} A)} {I : Ideal A}
    (hpow : ∀ f ∈ I, ∃ e : ℕ, (f ^ e : A) • 𝟙 K = 0) :
    K.IsDerivedCompleteWithRespectTo I := sorry

end CategoryTheory.DerivedCategory

namespace CategoryTheory.HomotopyLimit

variable {A : Type u} [CommRing A]
variable {Ksys : SequentialInverseSystem (DerivedCategory (ModuleCat.{u, u} A))}
variable {K : DerivedCategory (ModuleCat.{u, u} A)} {I : Ideal A}

/-- A homotopy limit of derived-complete stages is derived complete with respect to the same
ideal. -/
@[stacks 091W "homotopy limits preserve derived completeness"]
theorem IsOf.isDerivedComplete (hK : IsOf Ksys K)
    (hstage : ∀ n : ℕ, (Ksys.obj (Opposite.op n)).IsDerivedCompleteWithRespectTo I) :
    K.IsDerivedCompleteWithRespectTo I := sorry

/-- A homotopy limit of a stagewise `I`-power-torsion tower is derived complete with respect to
`I`. -/
@[stacks 091W "derived completeness from stagewise power torsion"]
theorem IsOf.isDerivedComplete_of_powerTorsion (hK : IsOf Ksys K)
    (hpow : Ksys.IsPowerTorsion I) :
    K.IsDerivedCompleteWithRespectTo I := sorry

end CategoryTheory.HomotopyLimit


open CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.SequentialInverseSystem

namespace CategoryTheory.DerivedCategory.MilnorModel

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A : Type u} [CommRing A]


/-- Localize the specified complex tower stage by stage. -/
abbrev localizedSystem (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) : SequentialInverseSystem (DerivedCategory (ModuleCat.{u} A)) :=
  S ⋙ DerivedCategory.Q

/-- The canonical projection comparison on Hom groups. This is a specified morphism of
abelian groups, before any inverse or product universal lift is used. -/
def homComparison (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A)) :
    AddCommGrpCat.of (X ⟶ DerivedCategory.Q.obj (∏ᶜ S.family)) ⟶
      AddCommGrpCat.of (∀ n : ℕ, X ⟶ (localizedSystem S).obj (Opposite.op n)) :=
  AddCommGrpCat.ofHom
    { toFun := fun f n => f ≫ DerivedCategory.Q.map (Pi.π S.family n)
      map_zero' := by ext n; simp
      map_add' := by intro f g; ext n; simp [Preadditive.add_comp] }

/-- Exact module products make the specified Hom projection comparison invertible.
Only its unique inverse is used, rather than selecting an `IsLimit` from preservation. -/
theorem homComparison_isIso
    (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A)) : IsIso (homComparison S X) := sorry

/-- The unique inverse of the specified Hom-group comparison. -/
def homComparisonIso (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A)) :=
  @asIso _ _ _ _ (homComparison S X) (homComparison_isIso S X)

/-- The product lift is the unique inverse of the projection comparison applied to the cone. -/
def productLift (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A))
    (f : ∀ n : ℕ, X ⟶ (localizedSystem S).obj (Opposite.op n)) :
    X ⟶ DerivedCategory.Q.obj (∏ᶜ S.family) :=
  (homComparisonIso S X).inv f

@[reassoc (attr := simp)]
theorem productLift_π (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A))
    (f : ∀ n : ℕ, X ⟶ (localizedSystem S).obj (Opposite.op n)) (n : ℕ) :
    productLift S X f ≫ DerivedCategory.Q.map (Pi.π S.family n) = f n := by
  have h := ConcreteCategory.congr_hom (homComparisonIso S X).inv_hom_id f
  change homComparison S X (productLift S X f) = f at h
  exact congrFun h n

/-- Uniqueness of the explicitly constructed product lift. -/
theorem productLift_unique (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ))
    (X : DerivedCategory (ModuleCat.{u} A))
    (f : ∀ n : ℕ, X ⟶ (localizedSystem S).obj (Opposite.op n))
    (g : X ⟶ DerivedCategory.Q.obj (∏ᶜ S.family))
    (hg : ∀ n, g ≫ DerivedCategory.Q.map (Pi.π S.family n) = f n) :
    g = productLift S X f := by
  have h : homComparison S X g = f := funext hg
  have hi := ConcreteCategory.congr_hom (homComparisonIso S X).hom_inv_id g
  change productLift S X (homComparison S X g) = g at hi
  rw [h] at hi
  exact hi.symm

/-- The product cone has the displayed termwise product as its vertex. -/
def productFan (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    Fan (localizedSystem S).family :=
  Fan.mk (DerivedCategory.Q.obj (∏ᶜ S.family))
    (fun n => DerivedCategory.Q.map (Pi.π S.family n))

/-- The full product universal property, with its lift explicitly given above. -/
def productFanIsLimit (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    IsLimit (productFan S) where
  lift c := productLift S c.pt (fun n => c.π.app (Discrete.mk n))
  fac c j := productLift_π S c.pt _ j.as
  uniq c g hg := productLift_unique S c.pt _ g (fun n => hg (Discrete.mk n))

/-- The product witness retains the displayed cone and the explicit universal lift. -/
abbrev productWitness (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    HasProduct (localizedSystem S).family :=
  ⟨⟨⟨productFan S, productFanIsLimit S⟩⟩⟩

-- This witness is confined to the explicit model; it is not a global instance.
attribute [local instance] productWitness

/-- Both directions are determined by the displayed product cone and its universal lift. -/
def productIso (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    DerivedCategory.Q.obj (∏ᶜ S.family) ≅ ∏ᶜ (localizedSystem S).family :=
  (productFanIsLimit S).conePointUniqueUpToIso (limit.isLimit _)

/-- The product comparison is normalized at each stage. -/
@[reassoc (attr := simp)]
theorem productIso_hom_π (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) (n : ℕ) :
    (productIso S).hom ≫ Pi.π (localizedSystem S).family n =
      DerivedCategory.Q.map (Pi.π S.family n) :=
  (productFanIsLimit S).conePointUniqueUpToIso_hom_comp (limit.isLimit _) (Discrete.mk n)

/-- The product comparison intertwines the two specified Milnor differences. -/
theorem productIso_difference (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    DerivedCategory.Q.map S.milnorDifferenceMap ≫ (productIso S).hom =
      (productIso S).hom ≫ (localizedSystem S).milnorDifferenceMap := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, productIso_hom_π, ← Functor.map_comp,
    SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Functor.map_sub, Functor.map_comp, Category.assoc,
    SequentialInverseSystem.milnorDifferenceMap_comp_π, Preadditive.comp_sub,
    ← Category.assoc, productIso_hom_π, productIso_hom_π]
  rfl

/-- The localized cocone inclusion followed by the actual product comparison. -/
def inclusion (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    DerivedCategory.Q.obj (CochainComplex.mappingCocone S.milnorDifferenceMap) ⟶
      ∏ᶜ (localizedSystem S).family :=
  DerivedCategory.Q.map (CochainComplex.mappingCocone.fst S.milnorDifferenceMap) ≫
    (productIso S).hom

/-- The connecting map is the third map of the localized mapping-cocone triangle. -/
def connecting (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    ∏ᶜ (localizedSystem S).family ⟶
      (DerivedCategory.Q.obj (CochainComplex.mappingCocone S.milnorDifferenceMap))⟦(1 : ℤ)⟧ :=
  (productIso S).inv ≫
    (DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCocone.triangle S.milnorDifferenceMap)).mor₃

/-- Transporting the localized mapping-cocone triangle along the canonical product
comparison gives the Milnor triangle of the localized tower. -/
theorem distinguished (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    Triangle.mk (inclusion S) (localizedSystem S).milnorDifferenceMap
      (connecting S) ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) := by
  apply isomorphic_distinguished _
    (DerivedCategory.mappingCocone_triangle_distinguished S.milnorDifferenceMap)
  exact (Triangle.isoMk
    (DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCocone.triangle S.milnorDifferenceMap))
    (Triangle.mk (inclusion S) (localizedSystem S).milnorDifferenceMap (connecting S))
    (Iso.refl _) (productIso S) (productIso S)
    (by simp [inclusion]) (productIso_difference S) (by simp [connecting])).symm

/-- An actual Milnor presentation of the localized mapping cocone. -/
def derivedLimit (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) :
    IsDerivedLimit (localizedSystem S)
      (DerivedCategory.Q.obj (CochainComplex.mappingCocone S.milnorDifferenceMap)) where
  hasProduct := productWitness S
  milnor := { ι := inclusion S, δ := connecting S, mem_distTriang := distinguished S }

@[simp]
theorem derivedLimit_stageProjection (S : SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ)) (n : ℕ) :
    (derivedLimit S).stageProjection n =
      DerivedCategory.Q.map
        (CochainComplex.mappingCocone.fst S.milnorDifferenceMap ≫ Pi.π S.family n) := by
  change (DerivedCategory.Q.map _ ≫ (productIso S).hom) ≫ _ = _
  rw [Category.assoc, productIso_hom_π, ← Functor.map_comp]

end CategoryTheory.DerivedCategory.MilnorModel
