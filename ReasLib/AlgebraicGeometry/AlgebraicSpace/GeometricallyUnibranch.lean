module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Neighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.AlgebraicClosure
public import ReasLib.RingTheory.LocalRing.Unibranch.StrictHenselization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import ReasLib.Topology.IrreducibleComponents.AtPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Branch
public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponents.AtPoint

/-!
# Geometric unibranchness of algebraic spaces

An algebraic space is geometrically unibranch at a point when every étale scheme chart
through that point is geometrically unibranch there. The global property is the pointwise
condition at every point of `|X|`. This is consistent with the corresponding notions for
schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space `X` is geometrically unibranch at a point `x` if
`U.left.isGeometricallyUnibranchAt u` for every étale morphism `a : ofOver U ⟶ X` from a
scheme over `S` with `Points.mapOfOver a u = x`. -/
@[mk_iff]
class GeometricallyUnibranchAt {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) : Prop where
  /-- Every étale scheme chart through `x` is geometrically unibranch at the selected point. -/
  of_etale {U : Over S} (a : ofOver U ⟶ X) (u : U.left) (ha : Etale a)
    (hx : Points.mapOfOver a u = x) : U.left.isGeometricallyUnibranchAt u

namespace GeometricallyUnibranchAt

/-- Geometric unibranchness at a point implies that every étale scheme chart through that
point is geometrically unibranch at the selected point. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    [GeometricallyUnibranchAt X x] {U : Over S} (a : ofOver U ⟶ X) (u : U.left)
    (ha : Etale a) (hx : Points.mapOfOver a u = x) :
    U.left.isGeometricallyUnibranchAt u :=
  GeometricallyUnibranchAt.of_etale a u ha hx

/-- The condition that every étale scheme chart through `x` is geometrically unibranch at
the selected point witnesses geometric unibranchness at `x`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : ∀ (U : Over S) (a : ofOver U ⟶ X) (u : U.left),
      Etale a → Points.mapOfOver a u = x → U.left.isGeometricallyUnibranchAt u) :
    GeometricallyUnibranchAt X x :=
  ⟨fun a u ha hx ↦ h _ a u ha hx⟩

/-- Geometric unibranchness is detected by the components through points of all étale
scheme charts. Étale neighbourhoods of a chart give further charts by composition. -/
theorem iff_uniqueComponent {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X} :
    GeometricallyUnibranchAt X x ↔
      ∀ (U : Over S) (a : ofOver U ⟶ X) (u : U.left),
        Etale a → Points.mapOfOver a u = x →
          ∃! Z, Z ∈ TopologicalSpace.irreducibleComponentsAt u := by
  constructor
  · intro h U a u ha hx
    let V : U.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 U.left) (by infer_instance)
    exact (Scheme.isGeometricallyUnibranchAt_iff_uniqueComponent_etale u).mp
      (h.of_etale a u ha hx) (Scheme.EtaleNeighborhood.of V u rfl)
  · intro h
    refine ⟨?_⟩
    intro U a u ha hx
    apply (Scheme.isGeometricallyUnibranchAt_iff_uniqueComponent_etale u).mpr
    intro V
    let g : Over.mk (V.toEtale.hom ≫ U.hom) ⟶ U := Over.homMk V.toEtale.hom rfl
    letI : AlgebraicGeometry.Etale g.left := V.toEtale.prop
    letI : Etale a := ha
    have hcomp : Etale (ofOverMap g ≫ a) := smallEtaleSite.etale_precomp g a
    have hpoint : Points.mapOfOver (ofOverMap g ≫ a) V.point = x := by
      change Points.map (ofOverMap g ≫ a) (ofOver.pointsEquiv _ V.point) = x
      rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
      change Points.map a (ofOver.pointsEquiv U (V.toEtale.hom V.point)) = x
      rw [V.map_point]
      exact hx
    exact h _ (ofOverMap g ≫ a) V.point hcomp hpoint

private theorem uniqueMinimalPrime_stalk_iff_uniqueComponent (U : Scheme.{u}) (u : U) :
    (∃! p : Ideal (U.presheaf.stalk u), p ∈ minimalPrimes (U.presheaf.stalk u)) ↔
      ∃! Z, Z ∈ TopologicalSpace.irreducibleComponentsAt u := by
  rw [← Set.encard_eq_one_iff_existsUnique_mem,
    U.encard_minimalPrimes_stalk_eq_irreducibleComponentsAt u,
    Set.encard_eq_one_iff_existsUnique_mem]

/-- Geometric unibranchness at `x` is equivalent to unique minimal primes of the local ring
of every étale scheme chart through `x`. -/
theorem iff_uniqueMinimalPrime {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X} :
    GeometricallyUnibranchAt X x ↔
      ∀ (U : Over S) (a : ofOver U ⟶ X) (u : U.left),
        Etale a → Points.mapOfOver a u = x →
          ∃! p : Ideal (U.left.presheaf.stalk u), p ∈ minimalPrimes (U.left.presheaf.stalk u) :=
  iff_uniqueComponent.trans (forall_congr' fun U ↦ forall_congr' fun _ ↦
    forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      (uniqueMinimalPrime_stalk_iff_uniqueComponent U.left u).symm)

/-- Geometric unibranchness at `x` is equivalent to unibranchness of every étale scheme
chart through `x` at the selected point. -/
theorem iff_isUnibranchAt {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X} :
    GeometricallyUnibranchAt X x ↔
      ∀ (U : Over S) (a : ofOver U ⟶ X) (u : U.left),
        Etale a → Points.mapOfOver a u = x → U.left.isUnibranchAt u :=
  by
    constructor
    · intro h U a u ha hx
      exact (h.of_etale a u ha hx).toIsUnibranch
    · intro h
      apply iff_uniqueMinimalPrime.mpr
      intro U a u ha hx
      let A := U.left.presheaf.stalk u
      letI : (nilradical A).IsPrime :=
        (Ideal.Quotient.isDomain_iff_prime _).mp (h U a u ha hx).toIsDomain
      have hprimes : minimalPrimes A = {nilradical A} := by
        calc
          minimalPrimes A = (nilradical A).minimalPrimes :=
            Ideal.radical_minimalPrimes.symm
          _ = {nilradical A} := Ideal.minimalPrimes_eq_subsingleton_self
      rw [hprimes]
      exact ⟨_, Set.mem_singleton _, fun _ hp ↦ Set.mem_singleton_iff.mp hp⟩

private theorem uniqueMinimalPrime_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) :
    (∃! p : Ideal A, p ∈ minimalPrimes A) ↔
      ∃! p : Ideal B, p ∈ minimalPrimes B := by
  apply e.symm.idealComapOrderIso.toEquiv.existsUnique_congr
  intro p
  change p ∈ minimalPrimes A ↔ p.comap e.symm ∈ minimalPrimes B
  have h : minimalPrimes B = Ideal.comap e.symm '' minimalPrimes A := by
    have h := Ideal.comap_minimalPrimes_eq_of_surjective
      (f := e.symm.toRingHom) e.symm.surjective (⊥ : Ideal A)
    rw [Ideal.comap_bot_of_injective e.symm.toRingHom e.symm.injective] at h
    exact h
  rw [h]
  exact (Ideal.comap_injective_of_surjective e.symm e.symm.surjective).mem_set_image.symm

private theorem iff_uniqueMinimalPrime_chart {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (a : ofOver U ⟶ X) (ha : AlgebraicSpace.Etale a)
    (p : AlgebraicSpace.GeometricPoint (ofOver U)) :
    U.left.isGeometricallyUnibranchAt p.toScheme.image ↔
      ∃! q : Ideal (AlgebraicSpace.etaleLocalRing X (p.map a)),
        q ∈ minimalPrimes (AlgebraicSpace.etaleLocalRing X (p.map a)) := by
  let N : GeometricPoint.SmallEtaleNeighborhood (p.map a) :=
    GeometricPoint.SmallEtaleNeighborhood.of (smallEtaleSite.mk a ha)
      (yonedaEquiv p.hom) (by
        change yoneda.map (yonedaEquiv p.hom) ≫ a = p.hom ≫ a
        congr 1
        apply yonedaEquiv.injective
        exact yonedaEquiv_yoneda_map (yonedaEquiv p.hom))
  letI : Algebra (U.left.presheaf.stalk p.toScheme.image)
      (Scheme.etaleLocalRing U.left p.toScheme) := Scheme.etaleLocalRing.algebra _ _
  have h := _root_.IsGeometricallyUnibranch.StrictHenselization.iff_uniqueMinimalPrime
    (A := U.left.presheaf.stalk p.toScheme.image)
    (Ash := Scheme.etaleLocalRing U.left p.toScheme)
  exact h.trans (uniqueMinimalPrime_iff_of_ringEquiv (etaleLocalRing_etaleNeighborhood N)).symm

/-- Geometric unibranchness at `x` is equivalent to unique minimal primes of the étale local
ring at every geometric point lying over `x`. -/
theorem iff_etaleLocalRing {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X} :
    GeometricallyUnibranchAt X x ↔
      ∀ xbar : GeometricPoint X, xbar.liesOver x →
        ∃! p : Ideal (etaleLocalRing.asCommRing X xbar),
          p ∈ minimalPrimes (etaleLocalRing.asCommRing X xbar) := by
  constructor
  · intro h xbar hx
    let U : Over S := SmallEtale.AtlasCharts.atlasOver X
    let a : ofOver U ⟶ X := (SmallEtale.AtlasCharts.atlasObject X).hom
    let p : AlgebraicSpace.GeometricPoint (ofOver U) :=
      { K := xbar.K
        field := xbar.field
        structureHom := xbar.structureHom
        hom := ofOverMap (GeometricPoint.atlasLiftHom xbar)
        isAlgClosed := xbar.isAlgClosed }
    have hp : p.map a = xbar := by
      have hf := GeometricPoint.atlasLiftHom_fac xbar
      change ofOverMap (GeometricPoint.atlasLiftHom xbar) ≫ a = xbar.hom at hf
      exact congrArg (fun f : ofOver (Over.mk xbar.structureHom) ⟶ X ↦
        ({ xbar with hom := f } : GeometricPoint X)) hf
    have hx' : Points.mapOfOver a p.toScheme.image = x := by
      change Points.map a (ofOver.pointsEquiv U p.toScheme.image) = x
      rw [GeometricPoint.toScheme_image, Equiv.apply_symm_apply]
      exact (GeometricPoint.map_image p a).symm.trans
        ((congrArg GeometricPoint.image hp).trans hx)
    have hh := (iff_uniqueMinimalPrime_chart a (SmallEtale.AtlasCharts.atlasObject X).prop p).mp
      (h.of_etale a p.toScheme.image (SmallEtale.AtlasCharts.atlasObject X).prop hx')
    exact (congrArg (fun q : GeometricPoint X ↦
      ∃! p : Ideal (etaleLocalRing X q), p ∈ minimalPrimes (etaleLocalRing X q)) hp).mp hh
  · intro h
    constructor
    intro U a u ha hx
    let p := geometricPointOver (ofOver.pointsEquiv U u)
    have hp : p.toScheme.image = u := by
      rw [GeometricPoint.toScheme_image, geometricPointOver_image, Equiv.symm_apply_apply]
    have hx' : (p.map a).liesOver x := by
      change (p.map a).image = x
      rw [GeometricPoint.map_image, geometricPointOver_image]
      exact hx
    have hh := (iff_uniqueMinimalPrime_chart a ha p).mpr (h (p.map a) hx')
    simpa only [hp] using hh

end GeometricallyUnibranchAt

/-- A scheme over `S`, viewed as an algebraic space, is geometrically unibranch at a point
whenever the corresponding scheme stalk is geometrically unibranch. -/
instance instGeometricallyUnibranchAt_ofOver {S : Scheme.{u}} {T : Over S} {t : T.left}
    [h : _root_.IsGeometricallyUnibranch (T.left.presheaf.stalk t)] :
    GeometricallyUnibranchAt (ofOver T) (ofOver.pointsEquiv T t) :=
  by
    constructor
    intro U a u ha hx
    obtain ⟨f, rfl⟩ := yoneda.map_surjective a
    have ht : f.left u = t := (ofOver.pointsEquiv T).injective
      ((ofOver.pointsEquiv_naturality f u).trans hx)
    apply (Scheme.isGeometricallyUnibranchAt_iff_uniqueComponent_etale u).mpr
    intro V
    let W : T.left.Etale :=
      MorphismProperty.Over.mk ⊤ (V.toEtale.hom ≫ f.left)
        (MorphismProperty.comp_mem (@AlgebraicGeometry.Etale) _ _
          V.toEtale.prop ((etale_ofOverMap_iff f).mp ha))
    have hw : W.hom V.point = t := by
      change f.left (V.toEtale.hom V.point) = t
      rw [V.map_point, ht]
    exact (Scheme.isGeometricallyUnibranchAt_iff_uniqueComponent_etale t).mp h
      (Scheme.EtaleNeighborhood.of W V.point hw)

/-- On a scheme over `S`, viewed as an algebraic space, geometric unibranchness at a point
is the usual geometric unibranchness of the scheme at that point. -/
theorem geometricallyUnibranchAt_ofOver_iff {S : Scheme.{u}} (T : Over S) (t : T.left) :
    GeometricallyUnibranchAt (ofOver T) (ofOver.pointsEquiv T t) ↔
      T.left.isGeometricallyUnibranchAt t :=
  by
    constructor
    · intro h
      exact h.of_etale (𝟙 (ofOver T)) t inferInstance
        (Points.map_id (ofOver.pointsEquiv T t))
    · intro h
      letI := h
      exact instGeometricallyUnibranchAt_ofOver

/-- An algebraic space is geometrically unibranch if it is geometrically unibranch at every
point of `|X|`. -/
@[mk_iff]
class IsGeometricallyUnibranch {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- Geometric unibranchness holds at every point of `|X|`. -/
  unibranchAt : ∀ x : Points X, GeometricallyUnibranchAt X x

namespace IsGeometricallyUnibranch

/-- A geometrically unibranch algebraic space is geometrically unibranch at every point. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} [IsGeometricallyUnibranch X] :
    ∀ x : Points X, GeometricallyUnibranchAt X x :=
  IsGeometricallyUnibranch.unibranchAt

/-- The condition that `X` is geometrically unibranch at every point witnesses that `X` is
geometrically unibranch. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S}
    (h : ∀ x : Points X, GeometricallyUnibranchAt X x) : IsGeometricallyUnibranch X :=
  ⟨h⟩

end IsGeometricallyUnibranch

/-- A geometrically unibranch algebraic space is geometrically unibranch at each of its
points. -/
instance instGeometricallyUnibranchAt {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsGeometricallyUnibranch X] (x : Points X) : GeometricallyUnibranchAt X x :=
  IsGeometricallyUnibranch.unibranchAt x

/-- A geometrically unibranch scheme over `S`, viewed as an algebraic space, is
geometrically unibranch. -/
instance instIsGeometricallyUnibranch_ofOver {S : Scheme.{u}} {T : Over S}
    [h : ∀ t : T.left, _root_.IsGeometricallyUnibranch (T.left.presheaf.stalk t)] :
    IsGeometricallyUnibranch (ofOver T) :=
  by
    constructor
    intro x
    obtain ⟨t, rfl⟩ := (ofOver.pointsEquiv T).surjective x
    exact instGeometricallyUnibranchAt_ofOver

/-- A scheme over `S`, viewed as an algebraic space, is geometrically unibranch if and only
if the underlying scheme is geometrically unibranch. -/
theorem isGeometricallyUnibranch_ofOver_iff {S : Scheme.{u}} (T : Over S) :
    IsGeometricallyUnibranch (ofOver T) ↔ T.left.isGeometricallyUnibranch :=
  by
    constructor
    · intro h t
      exact (geometricallyUnibranchAt_ofOver_iff T t).mp (h.unibranchAt _)
    · intro h
      letI : ∀ t : T.left, _root_.IsGeometricallyUnibranch (T.left.presheaf.stalk t) := h
      exact instIsGeometricallyUnibranch_ofOver

section

open TopologicalSpace EtaleNeighborhood

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

private theorem forall_etaleNeighborhood_iff {x : Points X}
    (P : (U : Over S) → U.left → Prop) :
    (∀ V : EtaleNeighborhood X x, P V.toOver V.point) ↔
      ∀ (U : Over S) (a : ofOver U ⟶ X) (u : U.left),
        Etale a → Points.mapOfOver a u = x → P U u := by
  constructor
  · intro h U a u ha hx
    exact h (EtaleNeighborhood.of (smallEtaleSite.mk a ha) u hx)
  · intro h V
    exact h V.toOver V.hom V.point V.toSite.prop V.2.2

/-- Let `S` be a scheme, let `X` be an algebraic space over `S`, and let
`x` be a point of `|X|`. The following are equivalent: for any étale neighbourhood
`U : EtaleNeighborhood X x` the stalk `(scheme U).presheaf.stalk (point U)` has a unique
minimal prime; for any such neighbourhood there is a unique irreducible component of
`scheme U` through `point U`; for any such neighbourhood `scheme U` is unibranch at
`point U`; for any such neighbourhood `scheme U` is geometrically unibranch at
`point U`; and `etaleLocalRing X xbar` has a unique minimal prime for any geometric
point `xbar` lying over `x`. -/
@[stacks 06DK]
theorem etaleLocalRing_uniqueMinimalPrime_tfae (x : Points X) :
    List.TFAE
      [ ∀ U : EtaleNeighborhood X x,
          ∃! p : Ideal ((scheme U).presheaf.stalk (point U)),
            p ∈ minimalPrimes ((scheme U).presheaf.stalk (point U))
      , ∀ U : EtaleNeighborhood X x,
          ∃! Z, Z ∈ irreducibleComponentsAt (point U)
      , ∀ U : EtaleNeighborhood X x,
          (scheme U).isUnibranchAt (point U)
      , ∀ U : EtaleNeighborhood X x,
          (scheme U).isGeometricallyUnibranchAt (point U)
      , ∀ xbar : GeometricPoint X, xbar.liesOver x →
          ∃! p : Ideal (etaleLocalRing X xbar),
            p ∈ minimalPrimes (etaleLocalRing X xbar) ] :=
  by
    have h₁ := (forall_etaleNeighborhood_iff (X := X) (x := x)
      (fun U u ↦ ∃! p : Ideal (U.left.presheaf.stalk u),
        p ∈ minimalPrimes (U.left.presheaf.stalk u))).trans
      GeometricallyUnibranchAt.iff_uniqueMinimalPrime.symm
    have h₂ := (forall_etaleNeighborhood_iff (X := X) (x := x)
      (fun _ u ↦ ∃! Z, Z ∈ irreducibleComponentsAt u)).trans
      GeometricallyUnibranchAt.iff_uniqueComponent.symm
    have h₃ := (forall_etaleNeighborhood_iff (X := X) (x := x)
      (fun U u ↦ U.left.isUnibranchAt u)).trans
      GeometricallyUnibranchAt.iff_isUnibranchAt.symm
    have h₄ : (∀ U : EtaleNeighborhood X x,
        (scheme U).isGeometricallyUnibranchAt (point U)) ↔
          GeometricallyUnibranchAt X x := by
      exact (forall_etaleNeighborhood_iff (X := X) (x := x)
        (fun U u ↦ U.left.isGeometricallyUnibranchAt u)).trans
        ⟨GeometricallyUnibranchAt.of, fun h U a u ha hx ↦ h.of_etale a u ha hx⟩
    have h₅ := (GeometricallyUnibranchAt.iff_etaleLocalRing (X := X) (x := x)).symm
    simp only [List.tfae_cons_cons, List.tfae_singleton, and_true]
    exact ⟨h₁.trans h₂.symm, h₂.trans h₃.symm, h₃.trans h₄.symm, h₄.trans h₅.symm⟩

/-- The étale-site stalk at every geometric point over `x` has a unique minimal prime if
and only if every étale neighbourhood of `x` has a unique minimal prime in its local ring
at the selected point. -/
theorem etaleLocalRing_uniqueMinimalPrime_iff_etaleStalk (x : Points X) :
    (∀ xbar : GeometricPoint X, xbar.liesOver x →
        ∃! p : Ideal (etaleLocalRing X xbar),
          p ∈ minimalPrimes (etaleLocalRing X xbar)) ↔
      ∀ U : EtaleNeighborhood X x,
        ∃! p : Ideal ((scheme U).presheaf.stalk (point U)),
          p ∈ minimalPrimes ((scheme U).presheaf.stalk (point U)) :=
  (etaleLocalRing_uniqueMinimalPrime_tfae x).out 4 0

/-- The étale-site stalk at every geometric point over `x` has a unique minimal prime if
and only if every étale neighbourhood of `x` has a unique irreducible component through
its selected point. -/
theorem etaleLocalRing_uniqueMinimalPrime_iff_uniqueComponent (x : Points X) :
    (∀ xbar : GeometricPoint X, xbar.liesOver x →
        ∃! p : Ideal (etaleLocalRing X xbar),
          p ∈ minimalPrimes (etaleLocalRing X xbar)) ↔
      ∀ U : EtaleNeighborhood X x,
        ∃! Z, Z ∈ irreducibleComponentsAt (point U) :=
  (etaleLocalRing_uniqueMinimalPrime_tfae x).out 4 1

/-- The étale-site stalk at every geometric point over `x` has a unique minimal prime if
and only if every étale neighbourhood of `x` is unibranch at its selected point. -/
theorem etaleLocalRing_uniqueMinimalPrime_iff_isUnibranchAt (x : Points X) :
    (∀ xbar : GeometricPoint X, xbar.liesOver x →
        ∃! p : Ideal (etaleLocalRing X xbar),
          p ∈ minimalPrimes (etaleLocalRing X xbar)) ↔
      ∀ U : EtaleNeighborhood X x,
        (scheme U).isUnibranchAt (point U) :=
  (etaleLocalRing_uniqueMinimalPrime_tfae x).out 4 2

/-- The étale-site stalk at every geometric point over `x` has a unique minimal prime if
and only if every étale neighbourhood of `x` is geometrically unibranch at its selected
point. -/
theorem etaleLocalRing_uniqueMinimalPrime_iff_isGeometricallyUnibranchAt (x : Points X) :
    (∀ xbar : GeometricPoint X, xbar.liesOver x →
        ∃! p : Ideal (etaleLocalRing X xbar),
          p ∈ minimalPrimes (etaleLocalRing X xbar)) ↔
      ∀ U : EtaleNeighborhood X x,
        (scheme U).isGeometricallyUnibranchAt (point U) :=
  (etaleLocalRing_uniqueMinimalPrime_tfae x).out 4 3


end

end AlgebraicGeometry.AlgebraicSpace
