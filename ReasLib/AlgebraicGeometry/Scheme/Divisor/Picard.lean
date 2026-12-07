module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Picard group and the Weil divisor class group

For a locally Noetherian integral scheme, an invertible module determines a Weil divisor class.
This gives the comparison homomorphism from the Picard group to the Weil divisor class group. It is
injective on a normal scheme and is an isomorphism precisely in the locally factorial case.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

private theorem picard_stalkMap_naturality
    (X : Scheme.{u}) {L N : X.Modules} (f : L ⟶ N) (x : X)
    (m : (SheafOfModules.stalkFunctorOfCommRing X.toLocallyRingedSpace.𝒪 x).obj L) :
    X.toLocallyRingedSpace.meromorphicSectionStalkMap N x
        (((SheafOfModules.stalkFunctorOfCommRing X.toLocallyRingedSpace.𝒪 x).map f).hom m) =
      ((SheafOfModules.stalkFunctorOfCommRing
          X.toLocallyRingedSpace.meromorphicFunctionSheaf x).map
        (X.toLocallyRingedSpace.meromorphicSectionSheafFunctor.map f)).hom
          (X.toLocallyRingedSpace.meromorphicSectionStalkMap L x m) := by
  let Y := X.toLocallyRingedSpace
  let α := ringSheafMap.{u, u, u} Y.toMeromorphicFunctionSheafHom
  let R := restrictionAlong.{u, u, u, u} Y.toMeromorphicFunctionSheafHom
  let adj := SheafOfModules.ChangeOfRings.extendRestrictAdjunction.{u, u, u, u} α
  let c := SheafOfModules.ChangeOfRings.pullbackIso.{u, u, u, u} α
  let η := adj.unit ≫ Functor.whiskerRight c.inv R
  have h := congrArg
    (fun g ↦ (SheafOfModules.stalkFunctorOfCommRing Y.𝒪 x).map g)
    (η.naturality f)
  change (SheafOfModules.stalkFunctorOfCommRing Y.𝒪 x).map (f ≫ η.app N) =
    (SheafOfModules.stalkFunctorOfCommRing Y.𝒪 x).map
      (η.app L ≫ R.map (Y.meromorphicSectionSheafFunctor.map f)) at h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact congrArg (fun g ↦ g.hom m) h

variable (X : Scheme.{u})
variable [IsLocallyNoetherian X] [IsIntegral X]

/-- The canonical divisor class of an invertible module is invariant under module
isomorphism. -/
theorem invertibleModuleWeilDivisorClass_iso
    (L N : X.Modules) [Modules.Invertible L] [Modules.Invertible N]
    (e : L ≅ N) :
    invertibleModuleWeilDivisorClass X L = invertibleModuleWeilDivisorClass X N := by
  let F := X.toLocallyRingedSpace.meromorphicSectionSheafFunctor
  let E := F.mapIso e
  let s := Modules.Invertible.regularMeromorphicSection L
  have hs : s ≠ 0 := Modules.Invertible.regularMeromorphicSection_ne_zero L
  let t := SheafOfModules.sectionsMap E.hom s
  have hzero : SheafOfModules.sectionsMap E.inv 0 = 0 := by
    apply PresheafOfModules.sections_ext
    intro U
    exact (E.inv.val.app U).hom.map_zero
  have ht : t ≠ 0 := by
    intro ht
    apply hs
    have h := congrArg (SheafOfModules.sectionsMap E.inv) ht
    simpa only [t, ← SheafOfModules.sectionsMap_comp, E.hom_inv_id,
      SheafOfModules.sectionsMap_id, hzero] using h
  have hsreg := (AlgebraicGeometry.isRegularMeromorphicSection_iff_ne_zero L s).2 hs
  have htreg := (AlgebraicGeometry.isRegularMeromorphicSection_iff_ne_zero N t).2 ht
  have hdiv : nonzeroMeromorphicSectionWeilDivisor X L s hs =
      nonzeroMeromorphicSectionWeilDivisor X N t ht := by
    ext Z
    change regularMeromorphicSectionOrderAlongPrimeDivisor s hsreg Z =
      regularMeromorphicSectionOrderAlongPrimeDivisor t htreg Z
    obtain ⟨d⟩ := RegularMeromorphicSectionOrderPresentation.nonempty hsreg Z
    let g := (SheafOfModules.stalkFunctorOfCommRing
      X.toLocallyRingedSpace.𝒪 Z.genericPoint).mapIso e
    have hspan : Submodule.span (X.toLocallyRingedSpace.𝒪.presheaf.stalk Z.genericPoint)
        {g.hom.hom d.generator} = ⊤ := by
      have h := congrArg (Submodule.map g.hom.hom) d.generator_span
      simpa only [Submodule.map_span, Set.image_singleton, Submodule.map_top,
        LinearMap.range_eq_top.mpr (ConcreteCategory.bijective_of_isIso g.hom).2] using h
    have hgerm : SheafOfModules.sectionGermOfCommRing t Z.genericPoint =
        d.fractionRingEquiv (d.quotient : FractionRing Z.genericPointStalk) •
          X.toLocallyRingedSpace.meromorphicSectionStalkMap N Z.genericPoint
            (g.hom.hom d.generator) := by
      have h := SheafOfModules.stalkFunctorOfCommRing_map_germ E.hom ⊤
        Z.genericPoint (Set.mem_univ _) (s.1 (Opposite.op ⊤))
      change ((SheafOfModules.stalkFunctorOfCommRing
          X.toLocallyRingedSpace.meromorphicFunctionSheaf Z.genericPoint).map E.hom).hom
          (SheafOfModules.sectionGermOfCommRing s Z.genericPoint) =
        SheafOfModules.sectionGermOfCommRing t Z.genericPoint at h
      rw [← h, d.germ_eq, map_smul]
      congr 1
      exact (picard_stalkMap_naturality X e.hom Z.genericPoint d.generator).symm
    let d' : RegularMeromorphicSectionOrderPresentation N t htreg Z :=
      { fractionRingEquiv := d.fractionRingEquiv
        generator := g.hom.hom d.generator
        generator_span := hspan
        quotient := d.quotient
        germ_eq := hgerm }
    rw [regularMeromorphicSectionOrderAlongPrimeDivisor_eq_presentation d,
      regularMeromorphicSectionOrderAlongPrimeDivisor_eq_presentation d']
    rfl
  calc
    invertibleModuleWeilDivisorClass X L =
        nonzeroMeromorphicSectionWeilDivisorClass X L s hs :=
      invertibleModuleWeilDivisorClass_eq X L s hs
    _ = nonzeroMeromorphicSectionWeilDivisorClass X N t ht :=
      congrArg (weilDivisorClassGroupMk X) hdiv
    _ = invertibleModuleWeilDivisorClass X N :=
      (invertibleModuleWeilDivisorClass_eq X N t ht).symm

/-- The canonical comparison homomorphism from the Picard group to the Weil divisor class group. -/
@[stacks 0BE7]
noncomputable def picardToWeilDivisorClassGroup :
    X.PicardGroup →+ Cl(X) :=
  AddMonoidHom.mk'
    (fun x ↦ @invertibleModuleWeilDivisorClass X _ _
      (PicardGroup.repr x) (by
        apply (isInvertibleObject.iff_exists_tensorInverse (PicardGroup.repr x)).2
        refine ⟨PicardGroup.repr (-x), ?_, ?_⟩
        · exact ⟨(PicardGroup.reprAddIso x (-x)).symm ≪≫
            eqToIso (congrArg PicardGroup.repr (add_neg_cancel x)) ≪≫
            PicardGroup.reprZeroIso⟩
        · exact ⟨(PicardGroup.reprAddIso (-x) x).symm ≪≫
            eqToIso (congrArg PicardGroup.repr (neg_add_cancel x)) ≪≫
            PicardGroup.reprZeroIso⟩))
    (by
      intro x y
      exact (invertibleModuleWeilDivisorClass_iso X _ _
        (PicardGroup.reprAddIso x y)).trans
          (invertibleModuleWeilDivisorClass_tensor X _ _))

/-- The comparison map can be computed using any nonzero meromorphic section of the canonical
representative of a Picard class. -/
theorem picardToWeilDivisorClassGroup_repr
    (x : X.PicardGroup)
    (s : X.toLocallyRingedSpace.meromorphicSections (PicardGroup.repr x))
    (hs : s ≠ 0) :
    picardToWeilDivisorClassGroup X x =
      nonzeroMeromorphicSectionWeilDivisorClass X
        (PicardGroup.repr x) s hs := by
  change invertibleModuleWeilDivisorClass X (PicardGroup.repr x) = _
  exact invertibleModuleWeilDivisorClass_eq X (PicardGroup.repr x) s hs

/-- The comparison map can be computed using any nonzero meromorphic section of an explicit
invertible module. -/
theorem picardToWeilDivisorClassGroup_picardClass
    (ℒ : X.Modules) [Modules.Invertible ℒ]
    (s : X.toLocallyRingedSpace.meromorphicSections ℒ)
    (hs : s ≠ 0) :
    picardToWeilDivisorClassGroup X (Modules.picardClass ℒ) =
      nonzeroMeromorphicSectionWeilDivisorClass X ℒ s hs := by
  change invertibleModuleWeilDivisorClass X (PicardGroup.repr (Modules.picardClass ℒ)) = _
  exact (invertibleModuleWeilDivisorClass_iso X _ _
    (PicardGroup.reprPicardClassIso ℒ)).trans
      (invertibleModuleWeilDivisorClass_eq X ℒ s hs)

/-- On a normal scheme, the comparison map from the Picard group to the Weil divisor class group
is injective. -/
@[stacks 0BE8]
theorem injective_picardToWeilDivisorClassGroup (hX : X.isNormal) :
    Function.Injective (picardToWeilDivisorClassGroup X) := sorry

namespace PicardComparison

/-- Locally factorial schemes are normal and their Picard-to-class-group comparison is
surjective. -/
@[stacks 0BE9 "locally factorial implies normal and surjective"]
theorem normalAndSurjective
    (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    X.isNormal ∧ Function.Surjective (picardToWeilDivisorClassGroup X) := sorry

/-- A normal scheme with surjective Picard-to-class-group comparison is locally factorial. -/
@[stacks 0BE9 "normal and surjective implies locally factorial"]
theorem locallyFactorial
    (hNormal : X.isNormal)
    (hsurj : Function.Surjective (picardToWeilDivisorClassGroup X)) :
    ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := sorry

/-- On a locally factorial scheme, the Picard-to-class-group comparison is bijective. -/
@[stacks 0BE9 "comparison is an isomorphism"]
theorem bijective
    (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    Function.Bijective (picardToWeilDivisorClassGroup X) := by
  obtain ⟨hNormal, hsurj⟩ := normalAndSurjective X hUFD
  exact ⟨injective_picardToWeilDivisorClassGroup X hNormal, hsurj⟩

end PicardComparison

end AlgebraicGeometry.Scheme
