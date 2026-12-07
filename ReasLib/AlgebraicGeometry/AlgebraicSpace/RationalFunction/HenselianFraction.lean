module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.ChartPullback
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.AffineFraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian.EtaleChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Decent
public import ReasLib.RingTheory.Localization.TotalQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Cofiltered
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Rational functions in henselian total quotient rings -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits Opposite
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Restriction from an affine elementary neighbourhood preserves nonzerodivisors.
The source need not be affine: regularity can be checked in its stalks, where the
map is a composite of a localization and a flat étale stalk map. -/
theorem henselianLocalRing.restriction_maps_nonZeroDivisors
    {X : AlgebraicSpace S} {x : Points X}
    {U V : EtaleNeighborhood.Elementary X x}
    [IsAffine V.obj.scheme] (f : U ⟶ V) :
    nonZeroDivisors Γ(V.obj.scheme, ⊤) ≤
      Submonoid.comap (EtaleNeighborhood.Elementary.Hom.schemeHom f).appTop.hom
        (nonZeroDivisors Γ(U.obj.scheme, ⊤)) := by
  have hrep (W : EtaleNeighborhood.Elementary X x) :
      (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf W.obj.hom := by
    have h : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
        (𝟙 (yoneda.obj W.obj.toOver) ≫ W.obj.hom) :=
      W.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale W.obj.toOver)
    rw [Category.id_comp] at h
    exact h
  letI : AlgebraicGeometry.Etale (EtaleNeighborhood.Elementary.Hom.schemeHom f) :=
    etale_of_comp U.obj.hom V.obj.hom (EtaleNeighborhood.Elementary.Hom.overHom f) (hrep U) (hrep V)
      (EtaleNeighborhood.Elementary.Hom.over_fac f).symm
  intro r hr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro s hs
  apply TopCat.Presheaf.section_ext U.obj.scheme.sheaf ⊤ s 0
  intro p hp
  let φ := EtaleNeighborhood.Elementary.Hom.schemeHom f
  letI : Algebra Γ(V.obj.scheme, ⊤) (V.obj.scheme.presheaf.stalk (φ p)) :=
    V.obj.scheme.presheaf.algebra_section_stalk (U := ⊤) ⟨φ p, trivial⟩
  letI := (isAffineOpen_top V.obj.scheme).isLocalization_stalk ⟨φ p, trivial⟩
  have hflat : (V.obj.scheme.presheaf.germ ⊤ (φ p) trivial).hom.Flat := by
    change (algebraMap Γ(V.obj.scheme, ⊤) (V.obj.scheme.presheaf.stalk (φ p))).Flat
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat
      (V.obj.scheme.presheaf.stalk (φ p))
      ((isAffineOpen_top V.obj.scheme).primeIdealOf ⟨φ p, trivial⟩).asIdeal.primeCompl)
  let g : Γ(V.obj.scheme, ⊤) →+* U.obj.scheme.presheaf.stalk p :=
    (φ.stalkMap p).hom.comp (V.obj.scheme.presheaf.germ ⊤ (φ p) trivial).hom
  letI : Algebra Γ(V.obj.scheme, ⊤) (U.obj.scheme.presheaf.stalk p) := g.toAlgebra
  haveI : Module.Flat Γ(V.obj.scheme, ⊤) (U.obj.scheme.presheaf.stalk p) :=
    hflat.comp (AlgebraicGeometry.Flat.stalkMap φ p)
  have hreg : g r ∈ nonZeroDivisors (U.obj.scheme.presheaf.stalk p) :=
    Localization.algebraMap_nonZeroDivisors_le_comap_of_flat
      (R := Γ(V.obj.scheme, ⊤)) (S := U.obj.scheme.presheaf.stalk p) hr
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_left.mp hreg)
  have hg : g r = U.obj.scheme.presheaf.germ ⊤ p hp
      (φ.appTop.hom r) := by
    simpa [g, Scheme.Hom.appTop] using φ.germ_stalkMap_apply ⊤ p trivial r
  let germ := (U.obj.scheme.presheaf.germ ⊤ p hp).hom
  change g r * germ s = 0
  exact (congrArg (fun a ↦ a * germ s) hg).trans
    ((map_mul germ _ _).symm.trans ((congrArg germ hs).trans (map_zero germ)))

set_option backward.isDefEq.respectTransparency false in
/-- The coprojection from an affine elementary étale neighbourhood to the henselian
local ring preserves nonzerodivisors. -/
theorem henselianLocalRing.ι_maps_nonZeroDivisors {X : AlgebraicSpace S} [IsDecent X]
    {x : Points X} (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme] :
    nonZeroDivisors Γ((EtaleNeighborhood.Elementary.toScheme X x).obj U, ⊤) ≤
      Submonoid.comap (henselianLocalRing.ι X x U)
        (nonZeroDivisors (henselianLocalRing X x)) := by
  classical
  let F := EtaleNeighborhood.Elementary.sections X x
  let j := ULiftHom.objUp (op U)
  have hc := isColimitOfPreserves (forget CommRingCat) (colimit.isColimit F)
  have hw {i k} (f : i ⟶ k) (a : F.obj i) :
      (colimit.ι F k).hom ((F.map f).hom a) = (colimit.ι F i).hom a :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (colimit.w F f)) a
  intro r hr
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit hc z
  let k := IsFiltered.max j i
  let a := IsFiltered.leftToMax j i
  let b := IsFiltered.rightToMax j i
  let r' : F.obj k := (F.map a).hom (ULift.up r)
  let s' : F.obj k := (F.map b).hom s
  have hr' : (colimit.ι F k).hom r' = henselianLocalRing.ι X x U r := hw a _
  have hs' : (colimit.ι F k).hom s' = z := (hw b s).trans hs
  have hzero : (colimit.ι F k).hom (r' * s') = (colimit.ι F k).hom 0 := by
    rw [map_mul, hr', hs', hz, map_zero]
  obtain ⟨l, d, hd⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc
    (r' * s') 0).mp hzero
  let W := (ULiftHom.objDown l).unop
  let f : W ⟶ U := (ULiftHom.down.map (a ≫ d)).unop
  have hreg := henselianLocalRing.restriction_maps_nonZeroDivisors f hr
  have hrW : ((F.map d).hom r').down =
      (EtaleNeighborhood.Elementary.Hom.schemeHom f).appTop.hom r := by
    change ((F.map d).hom ((F.map a).hom (ULift.up r))).down = _
    rw [← CommRingCat.comp_apply, ← F.map_comp]
    rfl
  have hsW : (F.map d).hom s' = 0 := by
    apply ULift.ext
    apply (mem_nonZeroDivisors_iff_left.mp hreg)
    have hmul : (F.map d).hom r' * (F.map d).hom s' = 0 := by
      have hd' : (F.map d).hom (r' * s') = (F.map d).hom 0 := hd
      exact (map_mul (F.map d).hom _ _).symm.trans
        (hd'.trans (map_zero (F.map d).hom))
    exact hrW ▸ congrArg ULift.down hmul
  calc
    z = (colimit.ι F k).hom s' := hs'.symm
    _ = (colimit.ι F l).hom ((F.map d).hom s') := (hw d s').symm
    _ = 0 := by rw [hsW, map_zero]

set_option backward.isDefEq.respectTransparency false in

/-- The actual localization maps from affine neighbourhoods commute with pointed
refinement, by the defining colimit relation on sections. -/
theorem henselianLocalRing.totalQuotientMap_naturality
    {X : AlgebraicSpace S} [IsDecent X] {x : Points X}
    {U V : EtaleNeighborhood.Elementary X x}
    [IsAffine U.obj.scheme] [IsAffine V.obj.scheme] (f : U ⟶ V) :
    (Localization.totalQuotientMap (henselianLocalRing.ι X x U)
        (henselianLocalRing.ι_maps_nonZeroDivisors U)).comp
        (Localization.totalQuotientMap (EtaleNeighborhood.Elementary.Hom.schemeHom f).appTop.hom
          (henselianLocalRing.restriction_maps_nonZeroDivisors f)) =
      Localization.totalQuotientMap (henselianLocalRing.ι X x V)
        (henselianLocalRing.ι_maps_nonZeroDivisors V) := by
  let g := (EtaleNeighborhood.Elementary.Hom.schemeHom f).appTop.hom
  let iU : Γ(U.obj.scheme, ⊤) →+* henselianLocalRing X x := henselianLocalRing.ι X x U
  let iV : Γ(V.obj.scheme, ⊤) →+* henselianLocalRing X x := henselianLocalRing.ι X x V
  let qU := Localization.totalQuotientMap iU (henselianLocalRing.ι_maps_nonZeroDivisors U)
  let qV := Localization.totalQuotientMap iV (henselianLocalRing.ι_maps_nonZeroDivisors V)
  let qf := Localization.totalQuotientMap g
    (henselianLocalRing.restriction_maps_nonZeroDivisors f)
  change qU.comp qf = qV
  apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(V.obj.scheme, ⊤))
  apply RingHom.ext
  intro r
  change qU (qf (algebraMap _ _ r)) = qV (algebraMap _ _ r)
  calc
    qU (qf (algebraMap _ _ r)) = qU (algebraMap _ _ (g r)) :=
      congrArg qU (Localization.totalQuotientMap_apply g _ r)
    _ = algebraMap _ _ (iU (g r)) := Localization.totalQuotientMap_apply iU _ (g r)
    _ = algebraMap _ _ (iV r) := congrArg
      (algebraMap (henselianLocalRing X x) (FractionRing (henselianLocalRing X x)))
      (RingHom.congr_fun (henselianLocalRing.ι_naturality X x f) r)
    _ = qV (algebraMap _ _ r) := (Localization.totalQuotientMap_apply iV _ r).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an elementary neighbourhood to an affine open containing its
selected point gives an affine elementary refinement. The residue-field map is
the actual isomorphism induced by that open immersion. -/
theorem henselianLocalRing.exists_affine_refinement
    {X : AlgebraicSpace S} {x : Points X} (W : EtaleNeighborhood.Elementary X x) :
    ∃ A : EtaleNeighborhood.Elementary X x, IsAffine A.obj.scheme ∧ Nonempty (A ⟶ W) := by
  obtain ⟨R, i, hi, v, hv⟩ := Scheme.exists_Spec_apply_eq W.obj.point
  letI : AlgebraicGeometry.IsOpenImmersion i := hi
  let V : Over S := Over.mk (i ≫ W.obj.toOver.hom)
  let b : V ⟶ W.obj.toOver := Over.homMk i rfl
  letI : AlgebraicGeometry.Etale b.left := inferInstanceAs (AlgebraicGeometry.Etale i)
  letI : Etale W.obj.hom := W.obj.toSite.prop
  let a : ofOver V ⟶ X := ofOverMap b ≫ W.obj.hom
  let B : smallEtaleSite X := smallEtaleSite.mk a (smallEtaleSite.etale_precomp b W.obj.hom)
  have hvX : Points.mapOfOver a v = x := by
    change Points.map (ofOverMap b ≫ W.obj.hom) (ofOver.pointsEquiv V v) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality b]
    exact (congrArg (fun y : W.obj.scheme ↦
      Points.map W.obj.hom (ofOver.pointsEquiv W.obj.toOver y)) hv).trans W.obj.2.2
  let N := EtaleNeighborhood.of B v hvX
  let p := (FieldValuedPoint.ofScheme (X := V)
    (Scheme.FieldValuedPoint.residuePoint v)).map a
  let r := (FieldValuedPoint.ofScheme (X := W.obj.toOver)
    (Scheme.FieldValuedPoint.residuePoint (i v))).map W.obj.hom
  have hr : Mono r.hom := by
    change Mono ((FieldValuedPoint.ofScheme
      (Scheme.FieldValuedPoint.residuePoint (i v))).map W.obj.hom).hom
    have h : Mono ((FieldValuedPoint.ofScheme
      (Scheme.FieldValuedPoint.residuePoint W.obj.point)).map W.obj.hom).hom := W.property
    exact hv.symm ▸ h
  let l : p.overObj ⟶ r.overObj := Over.homMk (Spec.map (i.residueFieldMap v)) (by
    change Spec.map (i.residueFieldMap v) ≫
      (W.obj.scheme.fromSpecResidueField (i v) ≫ W.obj.toOver.hom) =
        (Spec R).fromSpecResidueField v ≫ (i ≫ W.obj.toOver.hom)
    rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc])
  let j : p.overObj ⟶ V := Over.homMk ((Spec R).fromSpecResidueField v) rfl
  let k : r.overObj ⟶ W.obj.toOver :=
    Over.homMk (W.obj.scheme.fromSpecResidueField (i v)) rfl
  have hl : l ≫ k = j ≫ b := by
    apply Over.OverMorphism.ext
    exact i.SpecMap_residueFieldMap_fromSpecResidueField v
  letI : IsIso ((Over.forget S).map l) :=
    inferInstanceAs (IsIso (Spec.map (i.residueFieldMap v)))
  letI : IsIso l := isIso_of_reflects_iso l (Over.forget S)
  have hfac : p.hom = ofOverMap l ≫ r.hom := by
    change yoneda.map j ≫ (yoneda.map b ≫ W.obj.hom) =
      yoneda.map l ≫ (yoneda.map k ≫ W.obj.hom)
    rw [← Category.assoc, ← Functor.map_comp, ← hl, Functor.map_comp, Category.assoc]
  have hN : N.IsElementary := by
    change Mono p.hom
    rw [hfac]
    exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map l)) hr
  let A := EtaleNeighborhood.Elementary.of N hN
  exact ⟨A, inferInstanceAs (IsAffine (Spec R)),
    ⟨EtaleNeighborhood.Elementary.Hom.of (EtaleNeighborhood.Hom.of
      (MorphismProperty.CostructuredArrow.homMk b trivial rfl) hv)⟩⟩

variable {X : AlgebraicSpace S} [IsLocallyNoetherian X] [IsIntegral X]

/-- Evaluate rational functions in the henselian total quotient ring through a supplied
affine elementary étale neighbourhood, using its reduced Noetherian total quotient ring. -/
def rationalFunctionHenselianChartMap (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme] :
    RationalFunction X →+* FractionRing (henselianLocalRing X x) := by
  have hEtale : Etale U.obj.hom := (EtaleNeighborhood.spec U.obj).1
  have hNoetherian : AlgebraicGeometry.IsLocallyNoetherian U.obj.scheme :=
    @isLocallyNoetherian_left_of_etaleChart _ X inferInstance U.obj.toOver U.obj.hom hEtale
  have hReduced : AlgebraicGeometry.IsReduced U.obj.scheme :=
    (isReduced_iff_forallEtale X).mp inferInstance U.obj.toOver U.obj.hom
      (by
        have h : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
            (𝟙 (yoneda.obj U.obj.toOver) ≫ U.obj.hom) :=
          hEtale.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.toOver)
        rw [Category.id_comp] at h
        exact h)
  exact (Localization.totalQuotientMap (henselianLocalRing.ι X x U)
      (henselianLocalRing.ι_maps_nonZeroDivisors U)).comp
    ((@Scheme.RationalFunction.toTotalQuotient U.obj.scheme inferInstance
        hNoetherian hReduced).comp
      (@RationalFunctionChart.map _ X U.obj.toOver U.obj.hom hEtale))

set_option backward.isDefEq.respectTransparency false in
/-- The full rational-function comparison, including chart pullback and affine
total quotients, is unchanged by an affine pointed refinement. -/
theorem rationalFunctionHenselianChartMap_naturality {x : Points X}
    {U V : EtaleNeighborhood.Elementary X x}
    [IsAffine U.obj.scheme] [IsAffine V.obj.scheme] (f : U ⟶ V) :
    rationalFunctionHenselianChartMap x U = rationalFunctionHenselianChartMap x V := by
  have hrep (W : EtaleNeighborhood.Elementary X x) :
      (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf W.obj.hom := by
    have h : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
        (𝟙 (yoneda.obj W.obj.toOver) ≫ W.obj.hom) :=
      W.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale W.obj.toOver)
    rw [Category.id_comp] at h
    exact h
  letI : Etale U.obj.hom := U.obj.toSite.prop
  letI : Etale V.obj.hom := V.obj.toSite.prop
  letI : AlgebraicGeometry.IsLocallyNoetherian U.obj.scheme :=
    @isLocallyNoetherian_left_of_etaleChart _ X inferInstance
      U.obj.toOver U.obj.hom inferInstance
  letI : AlgebraicGeometry.IsLocallyNoetherian V.obj.scheme :=
    @isLocallyNoetherian_left_of_etaleChart _ X inferInstance
      V.obj.toOver V.obj.hom inferInstance
  letI : AlgebraicGeometry.IsReduced U.obj.scheme :=
    (isReduced_iff_forallEtale X).mp inferInstance U.obj.toOver U.obj.hom (hrep U)
  letI : AlgebraicGeometry.IsReduced V.obj.scheme :=
    (isReduced_iff_forallEtale X).mp inferInstance V.obj.toOver V.obj.hom (hrep V)
  let q := EtaleNeighborhood.Elementary.Hom.overHom f
  have hq : ofOverMap q ≫ V.obj.hom = U.obj.hom :=
    EtaleNeighborhood.Elementary.Hom.over_fac f
  letI : Etale (ofOverMap q ≫ V.obj.hom) := hq.symm ▸ (inferInstance : Etale U.obj.hom)
  letI : AlgebraicGeometry.Etale q.left :=
    etale_of_comp U.obj.hom V.obj.hom q (hrep U) (hrep V) hq.symm
  let tU := Localization.totalQuotientMap (henselianLocalRing.ι X x U)
    (henselianLocalRing.ι_maps_nonZeroDivisors U)
  let tV := Localization.totalQuotientMap (henselianLocalRing.ι X x V)
    (henselianLocalRing.ι_maps_nonZeroDivisors V)
  apply RingHom.ext
  intro a
  have hc : Scheme.RationalFunction.pullbackOfIsOpenMap q.left q.left.isOpenMap
      (RationalFunctionChart.map V.obj.toOver V.obj.hom a) =
        RationalFunctionChart.map U.obj.toOver U.obj.hom a := by
    simpa only [hq] using
      RationalFunctionChart.map_naturality V.obj.toOver V.obj.hom q q.left.isOpenMap a
  have ht := Scheme.RationalFunction.toTotalQuotient_pullbackOfIsOpenMap
    q.left q.left.isOpenMap (henselianLocalRing.restriction_maps_nonZeroDivisors f)
    (RationalFunctionChart.map V.obj.toOver V.obj.hom a)
  rw [hc] at ht
  change tU (Scheme.RationalFunction.toTotalQuotient U.obj.scheme
      (RationalFunctionChart.map U.obj.toOver U.obj.hom a)) =
    tV (Scheme.RationalFunction.toTotalQuotient V.obj.scheme
      (RationalFunctionChart.map V.obj.toOver V.obj.hom a))
  exact (congrArg tU ht).trans
    (RingHom.congr_fun (henselianLocalRing.totalQuotientMap_naturality f) _)

/-- Any two affine elementary charts give the same henselian total-quotient value. -/
theorem rationalFunctionHenselianChartMap_independent (x : Points X)
    (U V : EtaleNeighborhood.Elementary X x)
    [IsAffine U.obj.scheme] [IsAffine V.obj.scheme] :
    rationalFunctionHenselianChartMap x U = rationalFunctionHenselianChartMap x V := by
  obtain ⟨W, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs U V
  obtain ⟨A, hA, ⟨i⟩⟩ := henselianLocalRing.exists_affine_refinement W
  letI : IsAffine A.obj.scheme := hA
  exact (rationalFunctionHenselianChartMap_naturality (i ≫ f)).symm.trans
    (rationalFunctionHenselianChartMap_naturality (i ≫ g))

/-- A henselian fraction is the value of a rational function if it agrees with the
explicit comparison on every affine elementary étale neighbourhood. -/
def IsHenselianFractionValue (x : Points X) (f : RationalFunction X)
    (a : FractionRing (henselianLocalRing X x)) : Prop :=
  ∀ (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme],
    a = rationalFunctionHenselianChartMap x U f

/-- Every rational function has a unique value agreeing with all affine elementary
étale neighbourhood comparisons in the henselian total quotient ring. -/
theorem existsUnique_henselianFractionValue (x : Points X) (f : RationalFunction X) :
    ∃! a : FractionRing (henselianLocalRing X x), IsHenselianFractionValue x f a := by
  obtain ⟨U, hAffine, _, hElementary⟩ := EtaleNeighborhood.exists_affine_elementary X x
  let E := EtaleNeighborhood.Elementary.of U hElementary
  letI : IsAffine E.obj.scheme := hAffine
  refine ⟨rationalFunctionHenselianChartMap x E f, ?_, ?_⟩
  · intro V hV
    exact RingHom.congr_fun (rationalFunctionHenselianChartMap_independent x E V) f
  · intro a ha
    exact ha E

/-- The canonical comparison from rational functions to the total quotient ring of the
henselian local ring, characterized by its values on affine elementary étale charts. -/
def rationalFunctionToHenselianFraction (x : Points X) :
    RationalFunction X →+* FractionRing (henselianLocalRing X x) := by
  let value : RationalFunction X → FractionRing (henselianLocalRing X x) :=
    fun f ↦ @Classical.epsilon (FractionRing (henselianLocalRing X x)) ⟨0⟩
      (IsHenselianFractionValue x f)
  have laws : value 1 = 1 ∧ (∀ a b, value (a * b) = value a * value b) ∧
      value 0 = 0 ∧ (∀ a b, value (a + b) = value a + value b) := by
    have hvalue (f : RationalFunction X) : IsHenselianFractionValue x f (value f) :=
      Classical.epsilon_spec (existsUnique_henselianFractionValue x f).exists
    obtain ⟨U, hAffine, _, hElementary⟩ := EtaleNeighborhood.exists_affine_elementary X x
    let E := EtaleNeighborhood.Elementary.of U hElementary
    letI : IsAffine E.obj.scheme := hAffine
    have heval (f : RationalFunction X) :
        value f = rationalFunctionHenselianChartMap x E f := hvalue f E
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [heval, map_one]
    · intro a b
      rw [heval, heval, heval, map_mul]
    · rw [heval, map_zero]
    · intro a b
      rw [heval, heval, heval, map_add]
  exact
    { toFun := value
      map_one' := laws.1
      map_mul' := laws.2.1
      map_zero' := laws.2.2.1
      map_add' := laws.2.2.2 }

/-- The canonical henselian comparison agrees with the explicit composite through every
affine elementary étale neighbourhood. -/
theorem rationalFunctionToHenselianFraction_spec (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme]
    (f : RationalFunction X) :
    rationalFunctionToHenselianFraction x f = rationalFunctionHenselianChartMap x U f :=
  (Classical.epsilon_spec (existsUnique_henselianFractionValue x f).exists) U

/-- The canonical comparison embeds the function field into the henselian total quotient
ring at every point of a locally Noetherian integral algebraic space. -/
theorem rationalFunctionToHenselianFraction_injective (x : Points X) :
    Function.Injective (rationalFunctionToHenselianFraction x) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
