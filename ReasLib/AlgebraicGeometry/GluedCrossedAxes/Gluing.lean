module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.CoordinateRing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Gluing two affine crossed axes

Coordinate inversion identifies the punctured axes of two affine charts.
Their pushout is a separated scheme of finite type over the field, with two
distinct rational origins and a canonical structure morphism.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- The affine crossed axes `Spec (k[x, y] / (x * y))`. -/
def crossedAxes (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (CoordinateRing k))

/-- The overlap scheme `Spec(C)`. -/
def overlap (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (OverlapRing k))

/-- The open immersion `Spec(C) ⟶ Spec(A)` induced by `fromA`. -/
def mapA (k : Type u) [Field k] : overlap k ⟶ crossedAxes k :=
  Spec.map (CommRingCat.ofHom (fromA k).toRingHom)

/-- The open immersion `Spec(C) ⟶ Spec(B)` induced by `fromB`. -/
def mapB (k : Type u) [Field k] : overlap k ⟶ crossedAxes k :=
  Spec.map (CommRingCat.ofHom (fromB k).toRingHom)

set_option backward.isDefEq.respectTransparency false in
/-- `Spec.map fromA` is an open immersion, since it identifies `Spec(C)` with `D(x + y)`. -/
instance mapA_isOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (mapA k) := by
  letI : Algebra (CoordinateRing k) (OverlapRing k) := (fromA k).toRingHom.toAlgebra
  have h : (fromAAway k).comp
      (algebraMap (CoordinateRing k) (Localization.Away (coordX k + coordY k))) =
      (fromA k).toRingHom :=
    IsLocalization.Away.lift_comp (coordX k + coordY k) (fromA_map_add_isUnit k)
  let f : Localization.Away (coordX k + coordY k) →ₐ[CoordinateRing k] OverlapRing k :=
    { toRingHom := fromAAway k
      commutes' := fun r ↦ congrArg (fun g : CoordinateRing k →+* OverlapRing k ↦ g r) h }
  let e := AlgEquiv.ofBijective f (fromAAway_bijective k)
  letI : IsLocalization.Away (coordX k + coordY k) (OverlapRing k) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (coordX k + coordY k)) e
  exact IsOpenImmersion.of_isLocalization (coordX k + coordY k)

set_option backward.isDefEq.respectTransparency false in
/-- `Spec.map fromB` is an open immersion, since it identifies `Spec(C)` with `D(u + v)`. -/
instance mapB_isOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (mapB k) := by
  letI : Algebra (CoordinateRing k) (OverlapRing k) := (fromB k).toRingHom.toAlgebra
  have h : (fromBAway k).comp
      (algebraMap (CoordinateRing k) (Localization.Away (coordX k + coordY k))) =
      (fromB k).toRingHom :=
    IsLocalization.Away.lift_comp (coordX k + coordY k) (fromB_map_add_isUnit k)
  let f : Localization.Away (coordX k + coordY k) →ₐ[CoordinateRing k] OverlapRing k :=
    { toRingHom := fromBAway k
      commutes' := fun r ↦ congrArg (fun g : CoordinateRing k →+* OverlapRing k ↦ g r) h }
  let e := AlgEquiv.ofBijective f (fromBAway_bijective k)
  letI : IsLocalization.Away (coordX k + coordY k) (OverlapRing k) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (coordX k + coordY k)) e
  exact IsOpenImmersion.of_isLocalization (coordX k + coordY k)

/-- The glued scheme `X = Spec(A) ⨿_{Spec(C)} Spec(B)`. -/
def scheme (k : Type u) [Field k] : Scheme.{u} :=
  pushout (mapA k) (mapB k)

/-- The open immersion of the first affine chart `Spec(A) ⊂ X`. -/
def chartA (k : Type u) [Field k] : crossedAxes k ⟶ scheme k :=
  pushout.inl (mapA k) (mapB k)

/-- The open immersion of the second affine chart `Spec(B) ⊂ X`. -/
def chartB (k : Type u) [Field k] : crossedAxes k ⟶ scheme k :=
  pushout.inr (mapA k) (mapB k)

/-- The first chart inclusion is an open immersion. -/
instance chartA_isOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (chartA k) := by
  exact inferInstanceAs (IsOpenImmersion
    ((Scheme.IsLocallyDirected.openCover (span (mapA k) (mapB k))).f WalkingSpan.left))

/-- The second chart inclusion is an open immersion. -/
instance chartB_isOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (chartB k) := by
  exact inferInstanceAs (IsOpenImmersion
    ((Scheme.IsLocallyDirected.openCover (span (mapA k) (mapB k))).f WalkingSpan.right))

set_option backward.isDefEq.respectTransparency false in
/-- The two charts overlap exactly along the image of `Spec(C)`. -/
theorem overlap_isPullback (k : Type u) [Field k] :
    IsPullback (mapA k) (mapB k) (chartA k) (chartB k) := by
  apply IsOpenImmersion.isPullback (mapA k) (mapB k) (chartA k) (chartB k)
    pushout.condition.symm
  ext x
  change (∃ a, chartA k a = chartB k x) ↔ ∃ c, mapB k c = x
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨j, fa, fb, y, hay, hby⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (F := span (mapA k) (mapB k))).mp ha
    rcases j with _ | (_ | _)
    · cases fa
      cases fb
      exact ⟨y, hby⟩
    · cases fb
    · cases fa
  · rintro ⟨c, rfl⟩
    exact ⟨mapA k c, congrArg (fun f : overlap k ⟶ scheme k ↦ f c)
      pushout.condition⟩

/-- The structure morphism of one affine chart to `Spec k`. -/
def crossedAxesToBase (k : Type u) [Field k] :
    crossedAxes k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (CoordinateRing k)))

set_option backward.isDefEq.respectTransparency false in
/-- The two chart structure morphisms agree after restriction from `Spec(C)`. -/
private theorem toBase_compat (k : Type u) [Field k] :
    mapA k ≫ crossedAxesToBase k = mapB k ≫ crossedAxesToBase k := by
  unfold mapA mapB crossedAxesToBase overlap crossedAxes
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : k →+* OverlapRing k ↦ Spec.map (CommRingCat.ofHom f))
    ((fromA k).comp_algebraMap.trans (fromB k).comp_algebraMap.symm)

/-- The structure morphism `X ⟶ Spec k`. -/
@[no_expose]
def toBase (k : Type u) [Field k] : scheme k ⟶ Spec (.of k) :=
  pushout.desc (crossedAxesToBase k) (crossedAxesToBase k) (toBase_compat k)

/-- The first chart commutes with the structure morphisms to `Spec k`. -/
theorem chartA_comp_toBase (k : Type u) [Field k] :
    chartA k ≫ toBase k = crossedAxesToBase k := by
  exact pushout.inl_desc _ _ _

/-- The second chart commutes with the structure morphisms to `Spec k`. -/
theorem chartB_comp_toBase (k : Type u) [Field k] :
    chartB k ≫ toBase k = crossedAxesToBase k := by
  exact pushout.inr_desc _ _ _

/-- The `k`-rational origin of the affine crossed axes, as a morphism `Spec k ⟶ Spec(A)`. -/
def crossedAxesOriginSection (k : Type u) [Field k] :
    Spec (.of k) ⟶ crossedAxes k :=
  Spec.map (CommRingCat.ofHom (originEval k).toRingHom)

/-- The origin of the first chart, as a morphism `Spec k ⟶ X`. -/
def originASection (k : Type u) [Field k] : Spec (.of k) ⟶ scheme k :=
  crossedAxesOriginSection k ≫ chartA k

/-- The origin of the second chart, as a morphism `Spec k ⟶ X`. -/
def originBSection (k : Type u) [Field k] : Spec (.of k) ⟶ scheme k :=
  crossedAxesOriginSection k ≫ chartB k

/-- The `k`-rational origin of the first affine chart, viewed as a point of `X`. -/
def originA (k : Type u) [Field k] : scheme k :=
  (originASection k).base (IsLocalRing.closedPoint k)

/-- The `k`-rational origin of the second affine chart, viewed as a point of `X`. -/
def originB (k : Type u) [Field k] : scheme k :=
  (originBSection k).base (IsLocalRing.closedPoint k)

/-- The two chart origins are distinct points of `X`. -/
theorem originA_ne_originB (k : Type u) [Field k] :
    originA k ≠ originB k := by
  intro h
  let p : crossedAxes k := (crossedAxesOriginSection k) (IsLocalRing.closedPoint k)
  have hp : chartA k p = chartB k p := h
  obtain ⟨c, hc, _⟩ := Scheme.exists_preimage_of_isPullback (overlap_isPullback k) p p hp
  have hm : coordX k + coordY k ∈ p.asIdeal := by
    change originEval k (coordX k + coordY k) ∈ (IsLocalRing.closedPoint k).asIdeal
    simp only [map_add, originEval_coordX, originEval_coordY, add_zero]
    exact Ideal.zero_mem _
  rw [← hc] at hm
  exact Ideal.notMem_of_isUnit c.asIdeal (fromA_map_add_isUnit k) hm

/-- the glued scheme `X` is separated over `k`. -/
instance toBase_isSeparated (k : Type u) [Field k] :
    IsSeparated (toBase k) := sorry

/-- The glued scheme is a separated scheme. -/
instance scheme_isSeparated (k : Type u) [Field k] :
    (scheme k).IsSeparated := by
  constructor
  have h : IsSeparated (toBase k ≫ terminal.from (Spec (.of k))) := inferInstance
  simpa only [terminal.comp_from] using h

set_option backward.isDefEq.respectTransparency false in
/-- the glued scheme `X` is of finite type over `k`. -/
instance toBase_finiteType (k : Type u) [Field k] :
    Scheme.Hom.FiniteType (toBase k) := by
  let 𝒰 : (scheme k).OpenCover :=
    Scheme.IsLocallyDirected.openCover (span (mapA k) (mapB k))
  haveI : Finite WalkingPair := Finite.of_equiv Bool WalkingPair.equivBool.symm
  haveI : Finite 𝒰.I₀ := by
    change Finite (Option WalkingPair)
    infer_instance
  haveI : ∀ i, CompactSpace (𝒰.X i) := by
    intro i
    rcases i with _ | (_ | _)
    · change CompactSpace (Spec (.of (OverlapRing k)))
      infer_instance
    · change CompactSpace (Spec (.of (CoordinateRing k)))
      infer_instance
    · change CompactSpace (Spec (.of (CoordinateRing k)))
      infer_instance
  haveI : CompactSpace (scheme k) := 𝒰.compactSpace
  haveI : QuasiCompact (toBase k) :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  haveI hchart : LocallyOfFiniteType (crossedAxesToBase k) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (algebraMap k (CoordinateRing k)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  haveI : LocallyOfFiniteType (toBase k) := by
    apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰
    intro i
    rcases i with _ | (_ | _)
    · change LocallyOfFiniteType
        (colimit.ι (span (mapA k) (mapB k)) WalkingSpan.zero ≫
          colimit.desc _ (PushoutCocone.mk (crossedAxesToBase k)
            (crossedAxesToBase k) (toBase_compat k)))
      rw [colimit.ι_desc, PushoutCocone.mk_ι_app_zero]
      exact locallyOfFiniteType_comp _ _
    · change LocallyOfFiniteType (chartA k ≫ toBase k)
      rwa [chartA_comp_toBase]
    · change LocallyOfFiniteType (chartB k ≫ toBase k)
      rwa [chartB_comp_toBase]
  exact Scheme.Hom.instFiniteType _

end AlgebraicGeometry.GluedCrossedAxes
