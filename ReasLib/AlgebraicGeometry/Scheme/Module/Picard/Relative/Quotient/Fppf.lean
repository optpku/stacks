module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Quotient
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Zariski
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree

/-!
# Quotient classes and fppf sheafification

Pullback from the test scheme is locally trivial, so quotienting by these
classes does not change fppf sheafification. No condition on `X → S` is needed.
The raw sheafification and representation remain owned by `Relative`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

set_option maxHeartbeats 800000 in
/-- An invertible class on a scheme is trivial on an open neighbourhood of every point. -/
theorem exists_open_picardPullback_eq_zero {Y : Scheme.{u}}
    (L : Y.PicardGroup) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ Scheme.Hom.picardPullback U.ι L = 0 := by
  let M := Scheme.PicardGroup.repr L
  letI : Scheme.Modules.IsFiniteLocallyFreeOfRank 1 M :=
    Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible M
  obtain ⟨U₀, hx, ⟨e⟩⟩ :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.exists_neighborhood
      (X := Y.toRingedSpace) 1 M x
  let U : Y.Opens := U₀
  refine ⟨U, hx, ?_⟩
  let e₁ : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U) :=
    e ≪≫ coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦
      SheafOfModules.unit (Y.ringCatSheaf.over U))
  let e₂ : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv U).symm.app M ≪≫
      (Scheme.Modules.overEquiv U).functor.mapIso e₁ ≪≫
      U.sheafOfModulesEquivOverUnit Y.ringCatSheaf
  apply MonoidalCategory.PicardGroup.eq_iff_repr_iso.mpr
  exact ⟨Scheme.Hom.picardPullbackReprIso U.ι L ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫ e₂ ≪≫
    SheafOfModules.RingedSite.unitIsoTensorUnit
      (𝒪 := U.toScheme.𝒪) ≪≫ Scheme.PicardGroup.reprZeroIso.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Local injectivity of the quotient projection: equality modulo a base line
bundle becomes equality on an fppf cover trivializing that base line bundle.
This is a local statement, not injectivity on each test scheme. -/
theorem toQuotientPresheaf_isLocallyInjective {S : Scheme.{u}} (X : Over S) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (toQuotientPresheaf X) := by
  constructor
  intro T x y hxy
  change (T.unop ⊗ X).left.PicardGroup at x y
  have hsub : x - y ∈ baseClasses X T := by
    change QuotientAddGroup.mk x = QuotientAddGroup.mk y at hxy
    exact (QuotientAddGroup.eq_iff_sub_mem).mp hxy
  obtain ⟨N, hN⟩ := hsub
  let I := {U : T.unop.left.Opens // Scheme.Hom.picardPullback U.ι N = 0}
  let Y : I → Over S := fun i => Over.mk (i.1.ι ≫ T.unop.hom)
  let f : ∀ i, Y i ⟶ T.unop := fun i => Over.homMk i.1.ι
  have hcover : Presieve.ofArrows (fun i => (Y i).left) (fun i => (f i).left) ∈
      Scheme.fppfPrecoverage T.unop.left := by
    apply Scheme.zariskiPrecoverage_le_fppfPrecoverage
    rw [Scheme.ofArrows_mem_zariskiPrecoverage_iff]
    constructor
    · intro i
      change IsOpenImmersion i.1.ι
      infer_instance
    · apply Set.eq_univ_iff_forall.mpr
      intro t
      obtain ⟨U, ht, hU⟩ := exists_open_picardPullback_eq_zero N t
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, ⟨⟨t, ht⟩, rfl⟩⟩
  have hgen : Sieve.generate (Presieve.ofArrows Y f) ∈
      Scheme.fppfTopology.over S T.unop := by
    change Sieve.ofArrows Y f ∈ Scheme.fppfTopology.over S T.unop
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact Precoverage.generate_mem_toGrothendieck hcover
  apply (Scheme.fppfTopology.over S).superset_covering (S :=
    Sieve.generate (Presieve.ofArrows Y f)) ?_ hgen
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  change Scheme.Hom.picardPullback ((f i ▷ X).left) x =
    Scheme.Hom.picardPullback ((f i ▷ X).left) y
  apply sub_eq_zero.mp
  rw [← map_sub, ← hN]
  exact (pullback_baseClass X (f i).op N).trans (by
    change Scheme.Hom.picardPullback (pullback.fst (Y i).hom X.hom)
      (Scheme.Hom.picardPullback i.1.ι N) = 0
    rw [i.2, map_zero])

/-- The quotient projection is even surjective before passing to a cover. -/
theorem toQuotientPresheaf_isLocallySurjective {S : Scheme.{u}} (X : Over S) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (toQuotientPresheaf X) :=
  Presheaf.isLocallySurjective_of_surjective _ _ (toQuotientPresheaf_surjective X)

/-- The same concrete double-plus construction applied to quotient classes. -/
def quotientFppfFunctor {S : Scheme.{u}} (X : Over S) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  (plusPlusSheaf _ _).obj (quotientPresheaf X ⋙ forget AddCommGrpCat)

/-- The canonical forward comparison, obtained by sheafifying the actual quotient map. -/
def quotientFppfComparison {S : Scheme.{u}} (X : Over S) :
    (Scheme.fppfTopology.over S).sheafify (presheaf X) ⟶
      (quotientFppfFunctor X).obj :=
  (Scheme.fppfTopology.over S).sheafifyMap (toQuotientPresheaf X)

/-- Local triviality makes the specified forward comparison invertible. -/
theorem quotientFppfComparison_isIso {S : Scheme.{u}} (X : Over S) :
    IsIso (quotientFppfComparison X) := by
  let J := Scheme.fppfTopology.over S
  letI := toQuotientPresheaf_isLocallyInjective X
  letI := toQuotientPresheaf_isLocallySurjective X
  have hw := J.W_of_isLocallyBijective (toQuotientPresheaf X)
  haveI := (J.W_iff_isIso_map_of_adjunction
    (plusPlusAdjunction J (Type (u + 1))) (toQuotientPresheaf X)).mp hw
  exact (sheafToPresheaf J (Type (u + 1))).map_isIso
    ((plusPlusSheaf J (Type (u + 1))).map (toQuotientPresheaf X))

/-- The inverse is the unique inverse of the canonical forward comparison.
Its geometric proof obligation is explicitly named above. -/
def quotientFppfComparisonIso {S : Scheme.{u}} (X : Over S) :
    (Scheme.fppfTopology.over S).sheafify (presheaf X) ≅
      (quotientFppfFunctor X).obj := by
  letI := quotientFppfComparison_isIso X
  exact asIso (quotientFppfComparison X)

/-- The forward comparison commutes with both sheafification units. -/
theorem toQuotientPresheaf_toSheafify {S : Scheme.{u}} (X : Over S) :
    toQuotientPresheaf X ≫
        (Scheme.fppfTopology.over S).toSheafify
          (quotientPresheaf X ⋙ forget AddCommGrpCat) =
      (Scheme.fppfTopology.over S).toSheafify (presheaf X) ≫
        (quotientFppfComparisonIso X).hom :=
  (Scheme.fppfTopology.over S).toSheafify_naturality (toQuotientPresheaf X)

/-- Quotient classes map naturally to the existing raw fppf sheafification. -/
def quotientToRawFppf {S : Scheme.{u}} (X : Over S) :
    quotientPresheaf X ⋙ forget AddCommGrpCat ⟶
      (Scheme.fppfTopology.over S).sheafify (presheaf X) :=
  (Scheme.fppfTopology.over S).toSheafify
    (quotientPresheaf X ⋙ forget AddCommGrpCat) ≫
      (quotientFppfComparisonIso X).inv

set_option backward.isDefEq.respectTransparency false in
/-- Factoring the raw unit through the quotient recovers the original unit. -/
theorem toQuotientPresheaf_quotientToRawFppf {S : Scheme.{u}} (X : Over S) :
    toQuotientPresheaf X ≫ quotientToRawFppf X =
      (Scheme.fppfTopology.over S).toSheafify (presheaf X) := by
  unfold quotientToRawFppf
  rw [← Category.assoc, toQuotientPresheaf_toSheafify, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.RelativePicard
