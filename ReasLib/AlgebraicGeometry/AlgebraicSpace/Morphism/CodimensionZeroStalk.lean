module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.SpecStalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.RelationFiniteFibre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Scheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.EtaleImage

/-! # Pointed open scheme charts and their stalk spectra -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A pointed scheme over the base with an open immersion into an algebraic space. -/
structure OpenImmersionChart {S : Scheme.{u}} (X : AlgebraicSpace S) where
  /-- The source scheme over the base. -/
  U : Over S
  /-- The chart morphism. -/
  ι : ofOver U ⟶ X
  /-- The marked point of the chart. -/
  u : U.left
  /-- The chart morphism is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι

namespace OpenImmersionChart

/-- The spectrum of the local ring at the marked point, viewed over the base scheme. -/
def stalkOver {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) : Over S :=
  specStalkOver c.U c.u

/-- The stalk spectrum of a pointed chart is the spectrum of its marked scheme stalk. -/
theorem stalkOver_eq {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    c.stalkOver = specStalkOver c.U c.u :=
  rfl

/-- The canonical map from the spectrum of the marked local ring into the algebraic space. -/
def stalkMap {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    ofOver c.stalkOver ⟶ X :=
  fromSpecStalk c.ι c.u

/-- The canonical stalk map is the scheme stalk map followed by the chart morphism. -/
theorem stalkMap_eq {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    c.stalkMap = fromSpecStalk c.ι c.u :=
  rfl

end OpenImmersionChart

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary local ring in an étale chart over a codimension-zero point has
Krull dimension zero. The marked-point equation is an explicit hypothesis. -/
theorem etaleChart_stalk_ringKrullDim_eq_zero {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : Over S} (f : ofOver T ⟶ X) [Etale f] (η : codimZeroPoints X)
    (t : T.left) (ht : Points.mapOfOver f t = η) :
    ringKrullDim (T.left.presheaf.stalk t) = 0 := by
  rw [← localRingDimAt_ofOver T t,
    Etale.localRingDimAt_eq f (ofOver.pointsEquiv T t)]
  change localRingDimAt (Points.mapOfOver f t) = 0
  rw [ht]
  exact η.property

/-- The spectrum of the ordinary local ring above a codimension-zero point has
one underlying point. This does not assert that it is an open subspace of a fibre. -/
theorem etaleChart_specStalk_subsingleton {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : Over S} (f : ofOver T ⟶ X) [Etale f] (η : codimZeroPoints X)
    (t : T.left) (ht : Points.mapOfOver f t = η) :
    Subsingleton (specStalkOver T t).left := by
  letI : Ring.KrullDimLE 0 (T.left.presheaf.stalk t) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr
      (etaleChart_stalk_ringKrullDim_eq_zero f η t ht)
  exact Ring.KrullDimLE.subsingleton_primeSpectrum (T.left.presheaf.stalk t)

namespace OpenImmersionChart

set_option backward.isDefEq.respectTransparency false in
/-- At a marked codimension-zero point the entire stalk spectrum maps to the marked point.
No weak-association, quasi-coherence or local-finiteness assumption is needed. -/
theorem stalkMap_apply_of_codimZero {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (x : c.stalkOver.left) :
    Points.mapOfOver c.stalkMap x = η := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  letI : Subsingleton c.stalkOver.left :=
    etaleChart_specStalk_subsingleton c.ι η c.u hc
  have hx : x = IsLocalRing.closedPoint (c.U.left.presheaf.stalk c.u) :=
    Subsingleton.elim _ _
  change Points.map (ofOverMap (specStalkOverHom c.U c.u) ≫ c.ι)
    (ofOver.pointsEquiv (specStalkOver c.U c.u) x) = (η : Points X)
  rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
  change Points.mapOfOver c.ι (c.U.left.fromSpecStalk c.u x) = η
  rw [hx, Scheme.fromSpecStalk_closedPoint]
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- Any scheme chart over the stalk spectrum is empty if it also maps to an étale chart
whose image avoids the marked codimension-zero point. -/
theorem isEmpty_of_stalkMap_square_of_not_mem_range
    {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = η)
    (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom))
    (B : smallEtaleSite (ofOver c.stalkOver)) (g : B.left ⟶ A.left)
    (hw : B.hom ≫ c.stalkMap = ofOverMap g ≫ A.hom) : IsEmpty B.left.left := by
  refine ⟨fun b ↦ hη ?_⟩
  refine ⟨g.left b, ?_⟩
  change Points.map A.hom (ofOver.pointsEquiv A.left (g.left b)) = (η : Points X)
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp, ← hw, Points.map_comp]
  let z := Points.map B.hom (ofOver.pointsEquiv B.left b)
  have hz := c.stalkMap_apply_of_codimZero η hc ((ofOver.pointsEquiv c.stalkOver).symm z)
  simpa only [Points.mapOfOver, Equiv.apply_symm_apply] using hz

end OpenImmersionChart

/-- If weakly associated points have codimension zero, irreducible components are finite on
compact étale opens, and codimension-zero points have monomorphic field representatives,
then every codimension-zero point lies on a pointed open scheme chart. -/
theorem exists_isOpenImmersion_chart_of_mem_codimZero {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (η : codimZeroPoints X) :
    ∃ c : OpenImmersionChart X, Points.mapOfOver c.ι c.u = η :=
  sorry


/-! ## Actual branches over a specified pointed open chart

The index is the set of points of the given étale chart mapping to `η`.
The branch source is its ordinary stalk spectrum. The lift to the marked
stalk is induced by the open-chart factorization and the local-ring map;
the map into the fibre is then a pullback lift. No meromorphic module or
choice of a decomposition is involved. The geometric cover does not need
weak-association or finiteness hypotheses once the pointed open chart is given.
-/

namespace CodimZeroStalkFiber

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false

/-- Chart points mapping to the specified codimension-zero point. -/
def chartPoints (η : codimZeroPoints X) (A : smallEtaleSite X) :=
  {a : A.left.left // Points.mapOfOver A.hom a = (η : Points X)}

/-- The ordinary local-ring spectrum at a chart point over `η`, with its base map. -/
def branchOver (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) : Over S :=
  specStalkOver A.left p.val

/-- The canonical localization map to the original chart. -/
def branchChartMap (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) : branchOver η A p ⟶ A.left :=
  specStalkOverHom A.left p.val

/-- The branch's original morphism to the algebraic space. -/
def branchMap (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) : ofOver (branchOver η A p) ⟶ X :=
  fromSpecStalk A.hom p.val

@[simp]
theorem branchMap_eq (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    branchMap η A p = ofOverMap (branchChartMap η A p) ≫ A.hom := rfl

/-- The actual base change of the chart along the specified stalk morphism. -/
abbrev fiber (c : OpenImmersionChart X) (A : smallEtaleSite X) : AlgebraicSpace S :=
  etaleBaseChangeSpace c.stalkMap A

/-- The existing representing scheme of the same actual fibre product. -/
abbrev fiberScheme (c : OpenImmersionChart X) (A : smallEtaleSite X) : Over S :=
  AlgebraicSpace.schemePullback c.stalkMap A.hom

private theorem presheaf_ofOverMap (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {A V : Over S} (f : A ⟶ V) (hf : P f.left) :
    (MorphismProperty.over P).presheaf (ofOverMap f) := by
  letI : (MorphismProperty.over P (X := S)).IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ MorphismProperty.of_isPullback (P := P)
      (sq.map (Over.forget S)) hg⟩
  exact MorphismProperty.relative_map hf

/-- The proved square of the existing representing pullback. -/
theorem represented_isPullback {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) :
    CategoryTheory.IsPullback (yoneda.map (AlgebraicSpace.schemePullback.fst f g))
      (yoneda.map (AlgebraicSpace.schemePullback.snd f g)) f g := by
  unfold AlgebraicSpace.schemePullback.fst AlgebraicSpace.schemePullback.snd AlgebraicSpace.schemePullback
  rw [Functor.map_preimage]
  convert (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj A ⟶ X.functorOfPoints)).isPullback
      (g : yoneda.obj V ⟶ X.functorOfPoints) using 1 <;> rfl

/-- The explicit representing-square lift of two specified scheme morphisms. -/
def representedLift {A V T : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ A) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    ofOver T ⟶ ofOver (AlgebraicSpace.schemePullback f g) := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj A ⟶ X.functorOfPoints)
  change ofOver T ⟶ ofOver (hr.pullback (g : yoneda.obj V ⟶ X.functorOfPoints))
  exact ofOverMap (hr.lift' a b h)

theorem representedLift_fst {A V T : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ A) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    representedLift f g a b h ≫ ofOverMap (AlgebraicSpace.schemePullback.fst f g) =
      ofOverMap a := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj A ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (AlgebraicSpace.schemePullback.fst f g) = ofOverMap a
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp,
    AlgebraicSpace.schemePullback.fst, Yoneda.fullyFaithful.map_preimage]
  exact congrArg yoneda.map (hr.lift'_fst a b h)

theorem representedLift_snd {A V T : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ A) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    representedLift f g a b h ≫ ofOverMap (AlgebraicSpace.schemePullback.snd f g) =
      ofOverMap b := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj A ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (AlgebraicSpace.schemePullback.snd f g) = ofOverMap b
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp, AlgebraicSpace.schemePullback.snd]
  exact congrArg yoneda.map (hr.lift'_snd a b h)

/-- The canonical comparison of the proved representing square with the presheaf pullback. -/
def representedPresheafIso {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) :
    yoneda.obj (AlgebraicSpace.schemePullback f g) ≅ CategoryTheory.Limits.pullback
      (f : yoneda.obj A ⟶ X.functorOfPoints) (g : yoneda.obj V ⟶ X.functorOfPoints) :=
  (represented_isPullback f g).isoPullback

theorem representedPresheafIso_hom_fst {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) :
    (representedPresheafIso f g).hom ≫ CategoryTheory.Limits.pullback.fst _ _ =
      yoneda.map (AlgebraicSpace.schemePullback.fst f g) :=
  (represented_isPullback f g).isoPullback_hom_fst

theorem representedPresheafIso_hom_snd {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) :
    (representedPresheafIso f g).hom ≫ CategoryTheory.Limits.pullback.snd _ _ =
      yoneda.map (AlgebraicSpace.schemePullback.snd f g) :=
  (represented_isPullback f g).isoPullback_hom_snd

private theorem represented_snd_property {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hf : (MorphismProperty.over P).presheaf f) :
    P (AlgebraicSpace.schemePullback.snd f g).left :=
  hf.property g (yoneda.map (AlgebraicSpace.schemePullback.fst f g))
    (AlgebraicSpace.schemePullback.snd f g) (represented_isPullback f g)

private theorem represented_fst_property {A V : Over S}
    (f : ofOver A ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hg : (MorphismProperty.over P).presheaf g) :
    P (AlgebraicSpace.schemePullback.fst f g).left :=
  hg.property f (yoneda.map (AlgebraicSpace.schemePullback.snd f g))
    (AlgebraicSpace.schemePullback.fst f g) (represented_isPullback f g).flip

private theorem fromSpecStalk_flat {Y : Scheme.{u}} (x : Y) :
    AlgebraicGeometry.Flat (Y.fromSpecStalk x) := by
  obtain ⟨A, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : Y.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : A)
  letI := hU.isLocalization_stalk ⟨x, hxU⟩
  haveI : AlgebraicGeometry.Flat (Spec.map (Y.presheaf.germ A x hxU)) := by
    apply AlgebraicGeometry.Flat.SpecMap_iff.mpr
    change (algebraMap Γ(Y, A) (Y.presheaf.stalk x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  infer_instance

private theorem stalkMap_isIso_of_flat_preimmersion {Z W : Scheme.{u}}
    (q : Z ⟶ W) [AlgebraicGeometry.Flat q] [AlgebraicGeometry.IsPreimmersion q] (z : Z) :
    IsIso (q.stalkMap z) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, q.stalkMap_surjective z⟩
  algebraize [(q.stalkMap z).hom]
  have : Module.FaithfullyFlat (W.presheaf.stalk (q z)) (Z.presheaf.stalk z) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (AlgebraicGeometry.Flat.stalkMap q z) (q.toLRSHom.prop z)
  exact ‹RingHom.FaithfullyFlat _›.injective



theorem branchMap_apply (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) (z : (branchOver η A p).left) :
    Points.mapOfOver (branchMap η A p) z = (η : Points X) := by
  let x := p.val
  have hdim : ringKrullDim (A.left.left.presheaf.stalk x) = 0 := by
    rw [← localRingDimAt_ofOver A.left x,
      Etale.localRingDimAt_eq A.hom (ofOver.pointsEquiv A.left x)]
    change localRingDimAt (Points.mapOfOver A.hom x) = 0
    rw [p.property]
    exact η.property
  letI : Ring.KrullDimLE 0 (A.left.left.presheaf.stalk x) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have hz : z = IsLocalRing.closedPoint (A.left.left.presheaf.stalk x) :=
    (Ring.KrullDimLE.subsingleton_primeSpectrum _).elim _ _
  change Points.map (ofOverMap (specStalkOverHom A.left x) ≫ A.hom)
    (ofOver.pointsEquiv (specStalkOver A.left x) z) = (η : Points X)
  rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
  change Points.mapOfOver A.hom (A.left.left.fromSpecStalk x z) = (η : Points X)
  rw [hz, Scheme.fromSpecStalk_closedPoint]
  exact p.property

/-- The entire ordinary branch lands in the marked open chart. -/
theorem branchMap_range (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    Set.range (Points.map (branchMap η A p)) ⊆ Set.range (Points.map c.ι) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨ofOver.pointsEquiv c.U c.u, ?_⟩
  exact hc.trans (by
    simpa only [Points.mapOfOver, Equiv.apply_symm_apply] using
      (branchMap_apply η A p
        ((ofOver.pointsEquiv (branchOver η A p)).symm z)).symm)

/-- Canonical scheme morphism from an ordinary branch into the marked open chart.
It uses the existing open-immersion lift, followed by the fully faithful Yoneda inverse. -/
def branchToOpenChart (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : branchOver η A p ⟶ c.U := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  exact Yoneda.fullyFaithful.preimage
    (IsOpenImmersion.liftOfOver c.ι (branchMap η A p)
      (branchMap_range c η hc A p))

/-- The open-chart lift is a factorization of the original branch map. -/
@[reassoc] theorem branchToOpenChart_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    ofOverMap (branchToOpenChart c η hc A p) ≫ c.ι =
      branchMap η A p := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  unfold branchToOpenChart
  rw [show ofOverMap (Yoneda.fullyFaithful.preimage
      (IsOpenImmersion.liftOfOver c.ι (branchMap η A p)
        (branchMap_range c η hc A p))) =
      IsOpenImmersion.liftOfOver c.ι (branchMap η A p)
        (branchMap_range c η hc A p) from Yoneda.fullyFaithful.map_preimage _]
  exact IsOpenImmersion.liftOfOver_fac _ _ _

/-- The open-chart factorization sends the branch closed point to the marked point. -/
theorem branchToOpenChart_closedPoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    (branchToOpenChart c η hc A p).left
        (IsLocalRing.closedPoint (A.left.left.presheaf.stalk
          p.val)) = c.u := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  apply (ofOver.pointsEquiv c.U).injective
  apply Points.map_injective_of_mono c.ι
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp,
    branchToOpenChart_fac]
  exact (branchMap_apply η A p _).trans hc.symm

/-- The induced local-ring homomorphism, transported along the proved marked-point equation. -/
def branchStalkHom (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    c.U.left.presheaf.stalk c.u ⟶ A.left.left.presheaf.stalk
      p.val :=
  branchToOpenChart_closedPoint c η hc A p ▸
    Scheme.stalkClosedPointTo (branchToOpenChart c η hc A p).left

/-- The local-spectrum lift retains the scheme map to the marked chart. -/
theorem branchStalkHom_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    Spec.map (branchStalkHom c η hc A p) ≫ c.U.left.fromSpecStalk c.u =
      (branchToOpenChart c η hc A p).left := by
  let g := (branchToOpenChart c η hc A p).left
  have aux : ∀ (v : c.U.left) (h : g (IsLocalRing.closedPoint
      (A.left.left.presheaf.stalk p.val)) = v),
      Spec.map (h ▸ Scheme.stalkClosedPointTo g) ≫ c.U.left.fromSpecStalk v = g := by
    intro v h
    subst v
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  exact aux c.u (branchToOpenChart_closedPoint c η hc A p)

/-- Canonical morphism from the ordinary branch to the actual marked stalk spectrum. -/
def branchToStalk (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : branchOver η A p ⟶ c.stalkOver :=
  Over.homMk (Spec.map (branchStalkHom c η hc A p)) (by
    change Spec.map (branchStalkHom c η hc A p) ≫
      (c.U.left.fromSpecStalk c.u ≫ c.U.hom) = _
    rw [← Category.assoc, branchStalkHom_fac]
    exact (branchToOpenChart c η hc A p).w)

/-- The branch map to the marked stalk spectrum lies over its original map to `X`. -/
theorem branchToStalk_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    ofOverMap (branchToStalk c η hc A p) ≫ c.stalkMap =
      branchMap η A p := by
  change ofOverMap (branchToStalk c η hc A p) ≫
    (ofOverMap (specStalkOverHom c.U c.u) ≫ c.ι) = _
  rw [← Category.assoc]
  change (yoneda.map (branchToStalk c η hc A p) ≫
    yoneda.map (specStalkOverHom c.U c.u)) ≫ c.ι = _
  rw [← yoneda.map_comp]
  have h : branchToStalk c η hc A p ≫ specStalkOverHom c.U c.u =
      branchToOpenChart c η hc A p := by
    apply Over.OverMorphism.ext
    exact branchStalkHom_fac c η hc A p
  rw [h]
  exact branchToOpenChart_fac c η hc A p

/-- The ordinary local branch maps to the actual functor-of-points fibre product.
Both components are the specified scheme maps; the pullback universal property supplies
the morphism, rather than a choice of a representative of the fibre. -/
def branchFiberMap (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    ofOver (branchOver η A p) ⟶ etaleBaseChangeSpace c.stalkMap A :=
  CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap)
    (g := homFunctor A.hom) (ofOverMap (branchToStalk c η hc A p))
    (ofOverMap (branchChartMap η A p))
    ((branchToStalk_fac c η hc A p).trans (branchMap_eq η A p))

/-- The same branch is explicitly mapped to the representing scheme pullback
before transport to the chosen algebraic-space pullback. -/
noncomputable def branchSchemePullbackMap (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    ofOver (branchOver η A p) ⟶
      ofOver (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap A.hom) :=
  representedLift
    c.stalkMap A.hom (branchToStalk c η hc A p)
    (branchChartMap η A p)
    ((branchToStalk_fac c η hc A p).trans
      (branchMap_eq η A p))

@[reassoc]
theorem branchSchemePullbackMap_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchSchemePullbackMap c η hc A p ≫
        ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst
          c.stalkMap A.hom) =
      ofOverMap (branchToStalk c η hc A p) :=
  representedLift_fst
    c.stalkMap A.hom (branchToStalk c η hc A p)
    (branchChartMap η A p)
    ((branchToStalk_fac c η hc A p).trans
      (branchMap_eq η A p))

@[reassoc]
theorem branchSchemePullbackMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchSchemePullbackMap c η hc A p ≫
        ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd
          c.stalkMap A.hom) =
      ofOverMap (branchChartMap η A p) :=
  representedLift_snd
    c.stalkMap A.hom (branchToStalk c η hc A p)
    (branchChartMap η A p)
    ((branchToStalk_fac c η hc A p).trans
      (branchMap_eq η A p))

/-- Compatibility of the actual branch with the marked local spectrum projection. -/
@[reassoc] theorem branchFiberMap_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchFiberMap c η hc A p ≫ etaleBaseChangeHom c.stalkMap A =
      ofOverMap (branchToStalk c η hc A p) :=
  CategoryTheory.Limits.pullback.lift_fst (f := homFunctor c.stalkMap)
    (g := homFunctor A.hom) _ _ _

/-- Compatibility of the actual branch with the original chart projection. -/
@[reassoc] theorem branchFiberMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchFiberMap c η hc A p ≫ etaleBaseChangeSnd c.stalkMap A =
      ofOverMap (branchChartMap η A p) :=
  CategoryTheory.Limits.pullback.lift_snd (f := homFunctor c.stalkMap)
    (g := homFunctor A.hom) _ _ _

/-- The image of the specified ordinary branch in the actual fibre. -/
def branchImage (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : Set (Points (fiber c A)) :=
  Set.range (Points.map (branchFiberMap c η hc A p))

/-- The marked stalk map is flat and a preimmersion, independently of its dimension. -/
theorem markedStalk_flat_preimmersion (c : OpenImmersionChart X) :
    (MorphismProperty.over
      ((@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) ⊓
        @AlgebraicGeometry.IsPreimmersion)).presheaf c.stalkMap := by
  let P : MorphismProperty Scheme.{u} :=
    (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) ⊓
      @AlgebraicGeometry.IsPreimmersion
  letI : P.IsStableUnderBaseChange := by dsimp only [P]; infer_instance
  letI : (MorphismProperty.over P (X := S)).IsStableUnderComposition :=
    ⟨fun a b ha hb ↦ MorphismProperty.comp_mem P a.left b.left ha hb⟩
  have hs : (MorphismProperty.over P).presheaf
      (ofOverMap (specStalkOverHom c.U c.u)) := by
    apply presheaf_ofOverMap
    refine ⟨fromSpecStalk_flat c.u, ?_⟩
    change AlgebraicGeometry.IsPreimmersion (c.U.left.fromSpecStalk c.u)
    infer_instance
  have hi : (MorphismProperty.over P).presheaf c.ι := by
    apply MorphismProperty.relative_monotone (P := MorphismProperty.over
      (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u}))
      (P' := MorphismProperty.over P) ?_ _ c.isOpenImmersion.presheaf
    intro A B t ht
    letI : AlgebraicGeometry.IsOpenImmersion t.left := ht
    exact ⟨inferInstance, inferInstance⟩
  exact MorphismProperty.comp_mem (MorphismProperty.over P).presheaf _ _ hs hi

/-- The scheme representing the marked fibre has discrete underlying space. -/
theorem fiberScheme_discrete (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) :
    DiscreteTopology (AlgebraicGeometry.AlgebraicSpace.schemePullback
      c.stalkMap A.hom).left := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  letI : Subsingleton c.stalkOver.left :=
    etaleChart_specStalk_subsingleton c.ι η c.u hc
  have he : (MorphismProperty.over
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u})).presheaf A.hom := by
    simpa only [Category.id_comp] using A.prop.of_etale (𝟙 _)
      (ofOver_id_presheaf_etale A.left)
  letI : AlgebraicGeometry.Etale
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst c.stalkMap A.hom).left :=
    represented_fst_property
      c.stalkMap A.hom _ he
  let q := (AlgebraicSpace.schemePullback.fst c.stalkMap A.hom).left
  let w := IsLocalRing.closedPoint (c.U.left.presheaf.stalk c.u)
  have heq : q ⁻¹' ({w} : Set c.stalkOver.left) = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  exact ((q.fiberHomeo w).trans
    ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ _))).discreteTopology

/-- The canonical scheme morphism representing an ordinary branch in the fibre. -/
def branchSchemeMap (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : branchOver η A p ⟶
      AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap A.hom :=
  Yoneda.fullyFaithful.preimage (branchSchemePullbackMap c η hc A p)

@[reassoc]
theorem branchSchemeMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchSchemeMap c η hc A p ≫
        AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap A.hom =
      branchChartMap η A p := by
  apply yoneda.map_injective
  rw [yoneda.map_comp]
  change yoneda.map (Yoneda.fullyFaithful.preimage _) ≫ _ = _
  rw [Yoneda.fullyFaithful.map_preimage]
  exact branchSchemePullbackMap_snd c η hc A p

/-- Each ordinary branch spectrum has one point. -/
theorem branchOver_subsingleton (η : codimZeroPoints X) (A : smallEtaleSite X)
    (p : chartPoints η A) : Subsingleton (branchOver η A p).left :=
  etaleChart_specStalk_subsingleton A.hom η p.val p.property

/-- The specified branch is an open immersion into the representing scheme.
Its local-ring comparison uses the flat preimmersion to the original chart. -/
theorem branchSchemeMap_isOpenImmersion (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    AlgebraicGeometry.IsOpenImmersion (branchSchemeMap c η hc A p).left := by
  letI : DiscreteTopology (AlgebraicGeometry.AlgebraicSpace.schemePullback
      c.stalkMap A.hom).left := fiberScheme_discrete c η hc A
  have hq := represented_snd_property
    c.stalkMap A.hom _ (markedStalk_flat_preimmersion c)
  letI : AlgebraicGeometry.Flat
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap A.hom).left := hq.1
  letI : AlgebraicGeometry.IsPreimmersion
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap A.hom).left := hq.2
  letI : Subsingleton (branchOver η A p).left :=
    branchOver_subsingleton η A p
  let j := (branchSchemeMap c η hc A p).left
  let q := (AlgebraicSpace.schemePullback.snd c.stalkMap A.hom).left
  apply AlgebraicGeometry.IsOpenImmersion.iff_isIso_stalkMap.mpr
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    j.continuous (fun a b _ ↦ Subsingleton.elim a b)
    (fun _ _ ↦ isOpen_discrete _), ?_⟩
  intro z
  letI := stalkMap_isIso_of_flat_preimmersion q (j z)
  haveI : IsIso ((j ≫ q).stalkMap z) := by
    change IsIso (((branchSchemeMap c η hc A p) ≫
      AlgebraicSpace.schemePullback.snd c.stalkMap A.hom).left.stalkMap z)
    rw [branchSchemeMap_snd]
    change IsIso ((A.left.left.fromSpecStalk
      p.val).stalkMap z)
    letI := fromSpecStalk_flat p.val
    exact stalkMap_isIso_of_flat_preimmersion _ z
  rw [Scheme.Hom.stalkMap_comp] at this
  exact (isIso_comp_left_iff (q.stalkMap (j z)) (j.stalkMap z)).mp this

/-- The ordinary local-ring map of the specified branch is invertible. -/
theorem branchSchemeMap_stalkMap_isIso (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A)
    (z : (branchOver η A p).left) :
    IsIso ((branchSchemeMap c η hc A p).left.stalkMap z) := by
  letI := branchSchemeMap_isOpenImmersion c η hc A p
  infer_instance

/-- The specified branch identifies its ordinary local spectrum with its
open image in the representing fibre scheme. The equation fixes the comparison
to the original branch morphism. This existence statement is not a data owner. -/
theorem branchSchemeMap_identifies_openBranch (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    ∃ (V : (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap A.hom).left.Opens)
      (e : (branchOver η A p).left ≅ V),
      e.hom ≫ V.ι = (branchSchemeMap c η hc A p).left := by
  let j := (branchSchemeMap c η hc A p).left
  letI : AlgebraicGeometry.IsOpenImmersion j := branchSchemeMap_isOpenImmersion c η hc A p
  exact ⟨j.opensRange, j.isoOpensRange, j.isoOpensRange_hom_ι⟩

/-- The proved representing square identifies its scheme with the actual
functor-of-points fibre. Both directions are the canonical pullback lifts. -/
def fiberSchemeIso (c : OpenImmersionChart X) (A : smallEtaleSite X) :
    ofOver (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap A.hom) ≅
      fiber c A where
  hom := (representedPresheafIso
    c.stalkMap A.hom).hom
  inv := (representedPresheafIso
    c.stalkMap A.hom).inv
  hom_inv_id := (representedPresheafIso
    c.stalkMap A.hom).hom_inv_id
  inv_hom_id := (representedPresheafIso
    c.stalkMap A.hom).inv_hom_id

/-- The comparison carries the scheme branch to the originally specified
branch map, with its two original projections. -/
theorem branchFiberMap_eq_schemeMap (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchFiberMap c η hc A p =
      ofOverMap (branchSchemeMap c η hc A p) ≫
        (fiberSchemeIso c A).hom := by
  apply CategoryTheory.Limits.pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · change branchFiberMap c η hc A p ≫ etaleBaseChangeHom _ _ = _
    rw [branchFiberMap_fst]
    change _ = NatTrans.vcomp (NatTrans.vcomp
      (yoneda.map (Yoneda.fullyFaithful.preimage
        (branchSchemePullbackMap c η hc A p)))
      (representedPresheafIso
        c.stalkMap A.hom).hom) _
    rw [Yoneda.fullyFaithful.map_preimage]
    exact (branchSchemePullbackMap_fst c η hc A p).symm.trans
      (congrArg (fun k : yoneda.obj (AlgebraicGeometry.AlgebraicSpace.schemePullback
          c.stalkMap A.hom) ⟶ yoneda.obj c.stalkOver ↦
        NatTrans.vcomp (branchSchemePullbackMap c η hc A p) k)
          (representedPresheafIso_hom_fst
            c.stalkMap A.hom)).symm
  · change branchFiberMap c η hc A p ≫ etaleBaseChangeSnd _ _ = _
    rw [branchFiberMap_snd]
    change _ = NatTrans.vcomp (NatTrans.vcomp
      (yoneda.map (Yoneda.fullyFaithful.preimage
        (branchSchemePullbackMap c η hc A p)))
      (representedPresheafIso
        c.stalkMap A.hom).hom) _
    rw [Yoneda.fullyFaithful.map_preimage]
    exact (branchSchemePullbackMap_snd c η hc A p).symm.trans
      (congrArg (fun k : yoneda.obj (AlgebraicGeometry.AlgebraicSpace.schemePullback
          c.stalkMap A.hom) ⟶ yoneda.obj A.left ↦
        NatTrans.vcomp (branchSchemePullbackMap c η hc A p) k)
          (representedPresheafIso_hom_snd
            c.stalkMap A.hom)).symm

/-- The original, specified morphism into the actual fibre is an open immersion. -/
theorem branchFiberMap_isOpenImmersion (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    IsOpenImmersion (branchFiberMap c η hc A p) := by
  constructor
  rw [branchFiberMap_eq_schemeMap]
  letI := branchSchemeMap_isOpenImmersion c η hc A p
  have hj : (MorphismProperty.over
      (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf
        (ofOverMap (branchSchemeMap c η hc A p)) :=
    presheaf_ofOverMap _ _ inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion :
      MorphismProperty Scheme.{u})).presheaf
    (ofOverMap (branchSchemeMap c η hc A p))
    (representedPresheafIso
      c.stalkMap A.hom).hom).mpr hj

/-- The underlying branch image is the indicated singleton in the actual fibre. -/
theorem branchImage_eq_singleton (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    branchImage c η hc A p =
      {Points.mapOfOver (branchFiberMap c η hc A p)
        (IsLocalRing.closedPoint (A.left.left.presheaf.stalk
          p.val))} := by
  letI := branchOver_subsingleton η A p
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    apply congrArg (Points.map (branchFiberMap c η hc A p))
    apply (ofOver.pointsEquiv (branchOver η A p)).symm.injective
    exact Subsingleton.elim _ _
  · rintro rfl
    exact ⟨ofOver.pointsEquiv (branchOver η A p)
      (IsLocalRing.closedPoint (A.left.left.presheaf.stalk
        p.val)), rfl⟩

/-- Each actual singleton branch image is open. -/
theorem branchImage_isOpen (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) (p : chartPoints η A) :
    IsOpen (branchImage c η hc A p) := by
  letI := branchFiberMap_isOpenImmersion c η hc A p
  apply Points.isOpen_range_map_of_etale
  simpa only [Category.id_comp] using
    Etale.of_etale (f := branchFiberMap c η hc A p) (𝟙 _)
      (ofOver_id_presheaf_etale (branchOver η A p))

/-- The second projection of a branch has exactly its ordinary chart point. -/
theorem branchChartMap_apply (η : codimZeroPoints X)
    (A : smallEtaleSite X) (p : chartPoints η A)
    (y : (branchOver η A p).left) :
    (branchChartMap η A p).left y = p.val := by
  letI : Subsingleton (branchOver η A p).left :=
    etaleChart_specStalk_subsingleton A.hom η
    p.val p.property
  have hy : y = IsLocalRing.closedPoint (A.left.left.presheaf.stalk
      p.val) := Subsingleton.elim _ _
  rw [hy]
  exact Scheme.fromSpecStalk_closedPoint

/-- Distinct ordinary branches have disjoint images of their specified maps. -/
theorem branchImage_disjoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) {p q : chartPoints η A} (hpq : p ≠ q) :
    Disjoint (branchImage c η hc A p)
      (branchImage c η hc A q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ha⟩ ⟨b, hb⟩
  apply hpq
  apply Subtype.ext
  have h := congrArg (Points.map (etaleBaseChangeSnd c.stalkMap A))
    (ha.trans hb.symm)
  rw [← Points.map_comp, ← Points.map_comp,
    branchFiberMap_snd, branchFiberMap_snd] at h
  obtain ⟨a, rfl⟩ := (ofOver.pointsEquiv (branchOver η A p)).surjective a
  obtain ⟨b, rfl⟩ := (ofOver.pointsEquiv (branchOver η A q)).surjective b
  rw [← ofOver.pointsEquiv_naturality, ← ofOver.pointsEquiv_naturality,
    branchChartMap_apply, branchChartMap_apply] at h
  exact (ofOver.pointsEquiv A.left).injective h

/-- Every point of the actual fibre lies in one of the specified ordinary
branch images. Injectivity is supplied by the flat preimmersion to the chart. -/
theorem branchImage_cover (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) :
    (⋃ p : chartPoints η A, branchImage c η hc A p) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  let W := AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap A.hom
  let q := AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap A.hom
  let e := fiberSchemeIso c A
  let w : W.left := (ofOver.pointsEquiv W).symm (Points.map e.inv z)
  have hz : Points.map e.hom (ofOver.pointsEquiv W w) = z := by
    dsimp only [w]
    rw [Equiv.apply_symm_apply, ← Points.map_comp, e.inv_hom_id, Points.map_id]
  have hx : Points.mapOfOver A.hom (q.left w) = (η : Points X) := by
    have hw : ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst
        c.stalkMap A.hom) ≫ c.stalkMap = ofOverMap q ≫ A.hom :=
      (represented_isPullback
        c.stalkMap A.hom).w
    have h := congrArg (fun t : ofOver W ⟶ X ↦ Points.map t
      (ofOver.pointsEquiv W w)) hw
    rw [Points.map_comp, Points.map_comp, ← ofOver.pointsEquiv_naturality,
      ← ofOver.pointsEquiv_naturality] at h
    exact h.symm.trans (c.stalkMap_apply_of_codimZero η hc _)
  let p := (⟨q.left w, hx⟩ : chartPoints η A)
  let v := IsLocalRing.closedPoint (A.left.left.presheaf.stalk
    p.val)
  have hv : (branchSchemeMap c η hc A p).left v = w := by
    have hq := represented_snd_property
      c.stalkMap A.hom _ (markedStalk_flat_preimmersion c)
    letI : AlgebraicGeometry.IsPreimmersion q.left := hq.2
    apply q.left.isEmbedding.injective
    change ((branchSchemeMap c η hc A p) ≫ q).left v = _
    rw [branchSchemeMap_snd, branchChartMap_apply]
  apply Set.mem_iUnion.mpr
  refine ⟨p, ofOver.pointsEquiv (branchOver η A p) v, ?_⟩
  rw [branchFiberMap_eq_schemeMap, Points.map_comp,
    ← ofOver.pointsEquiv_naturality, hv]
  exact hz

/-- The specified ordinary local spectra cover the representing fibre scheme. -/
theorem branchSchemeMap_cover (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X)
    (w : (AlgebraicSpace.schemePullback c.stalkMap A.hom).left) :
    ∃ p : chartPoints η A,
      w ∈ Set.range (branchSchemeMap c η hc A p).left := by
  let W := AlgebraicSpace.schemePullback c.stalkMap A.hom
  let e := fiberSchemeIso c A
  have hz : Points.map e.hom (ofOver.pointsEquiv W w) ∈
      ⋃ p : chartPoints η A, branchImage c η hc A p := by
    rw [branchImage_cover c η hc A]
    trivial
  obtain ⟨p, a, ha⟩ := Set.mem_iUnion.mp hz
  obtain ⟨a, rfl⟩ := (ofOver.pointsEquiv (branchOver η A p)).surjective a
  refine ⟨p, a, ?_⟩
  rw [branchFiberMap_eq_schemeMap, Points.map_comp,
    ← ofOver.pointsEquiv_naturality] at ha
  have hi : Function.Injective (Points.map e.hom) := by
    intro x y h
    have hh := congrArg (Points.map e.inv) h
    simpa only [← Points.map_comp, e.hom_inv_id, Points.map_id] using hh
  exact (ofOver.pointsEquiv W).injective (hi ha)

/-- Different branch schemes have disjoint ranges in the representing scheme. -/
theorem branchSchemeMap_disjoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) {p q : chartPoints η A} (hpq : p ≠ q) :
    Disjoint (Set.range (branchSchemeMap c η hc A p).left)
      (Set.range (branchSchemeMap c η hc A q).left) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a, ha⟩ ⟨b, hb⟩
  have hp : Points.map (branchFiberMap c η hc A p)
      (ofOver.pointsEquiv (branchOver η A p) a) ∈
        branchImage c η hc A p := ⟨_, rfl⟩
  have hq : Points.map (branchFiberMap c η hc A p)
      (ofOver.pointsEquiv (branchOver η A p) a) ∈
        branchImage c η hc A q := by
    refine ⟨ofOver.pointsEquiv (branchOver η A q) b, ?_⟩
    rw [branchFiberMap_eq_schemeMap, branchFiberMap_eq_schemeMap,
      Points.map_comp, Points.map_comp, ← ofOver.pointsEquiv_naturality,
      ← ofOver.pointsEquiv_naturality, ha, hb]
  exact (Set.disjoint_left.mp (branchImage_disjoint c η hc A hpq)) hp hq

/-- The actual branch arrows generate a covering sieve on the representing scheme over `S`. -/
theorem branchSchemeMap_covering (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (A : smallEtaleSite X) :
    Sieve.ofArrows (branchOver η A) (branchSchemeMap c η hc A) ∈
      Scheme.fppfTopology.over S (AlgebraicSpace.schemePullback c.stalkMap A.hom) := by
  rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  apply Scheme.zariskiPrecoverage_le_fppfPrecoverage
  apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
  exact ⟨branchSchemeMap_cover c η hc A,
    branchSchemeMap_isOpenImmersion c η hc A⟩


/-- The specified open branch in the representing fibre. -/
def branchOpen (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : (fiberScheme c A).left.Opens := by
  letI := branchSchemeMap_isOpenImmersion c η hc A p
  exact (branchSchemeMap c η hc A p).left.opensRange

/-- The specified comparison identifies a branch with the ordinary local-ring spectrum.
Its forward map is the original localization/pullback lift followed by restriction to its image. -/
def branchOpenIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : (branchOver η A p).left ≅ branchOpen c η hc A p := by
  letI := branchSchemeMap_isOpenImmersion c η hc A p
  exact (branchSchemeMap c η hc A p).left.isoOpensRange

/-- The comparison is fixed by the actual branch map, not an arbitrary isomorphism. -/
theorem branchOpenIso_hom_ι (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    (branchOpenIso c η hc A p).hom ≫ (branchOpen c η hc A p).ι =
      (branchSchemeMap c η hc A p).left := by
  letI := branchSchemeMap_isOpenImmersion c η hc A p
  exact (branchSchemeMap c η hc A p).left.isoOpensRange_hom_ι

/-- The actual ordinary local spectra form an open cover of the representing fibre. -/
def openCover (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X) :
    (fiberScheme c A).left.OpenCover where
  I₀ := chartPoints η A
  X p := (branchOver η A p).left
  f p := (branchSchemeMap c η hc A p).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨branchSchemeMap_cover c η hc A, branchSchemeMap_isOpenImmersion c η hc A⟩

/-- The same open cover is finite precisely under the displayed finite-branch input. -/
theorem openCover_finite (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    [Finite (chartPoints η A)] : Finite (openCover c η hc A).I₀ := by
  change Finite (chartPoints η A)
  infer_instance

/-- Compact étale charts have finitely many marked branches under finite components
on compact opens. This does not require weak-association or field-representative assumptions. -/
theorem chartPoints_finite [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (η : codimZeroPoints X) (A : smallEtaleSite X) [CompactSpace A.left.left] :
    Finite (chartPoints η A) := by
  have hfin : finiteCodimZeroOnEtaleCompact X :=
    (HasFiniteIrreducibleComponentsOnCompactOpens.iff_finiteCodimZeroOnEtaleCompact X).mp
    inferInstance
  letI : Finite (codimZeroPoints (ofOver A.left)) := hfin.apply A.hom
  let f : chartPoints η A → codimZeroPoints (ofOver A.left) := fun p ↦
    ⟨ofOver.pointsEquiv A.left p.val, by
      change localRingDimAt (ofOver.pointsEquiv A.left p.val) = 0
      rw [Etale.localRingDimAt_eq A.hom (ofOver.pointsEquiv A.left p.val)]
      change localRingDimAt (Points.mapOfOver A.hom p.val) = 0
      rw [p.property]
      exact η.property⟩
  apply Finite.of_injective f
  intro p q h
  apply Subtype.ext
  exact (ofOver.pointsEquiv A.left).injective (congrArg Subtype.val h)


/-- An ordinary branch is an actual étale scheme chart over the marked stalk. -/
theorem branchToStalk_etale (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : Etale (ofOverMap (branchToStalk c η hc A p)) := by
  letI := branchFiberMap_isOpenImmersion c η hc A p
  have h : Etale (branchFiberMap c η hc A p ≫ etaleBaseChangeHom c.stalkMap A) :=
    inferInstance
  rwa [branchFiberMap_fst] at h

/-- The ordinary branch, as an object of the actual source small étale site. -/
def branchSite (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) : smallEtaleSite (ofOver c.stalkOver) :=
  smallEtaleSite.mk (ofOverMap (branchToStalk c η hc A p))
    (branchToStalk_etale c η hc A p)

/-- The branch is a chart of this very base-change object. -/
def branchArrow (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (A : smallEtaleSite X)
    (p : chartPoints η A) :
    (smallEtaleToSpaces (ofOver c.stalkOver)).obj (branchSite c η hc A p) ⟶
      (etaleBaseChange c.stalkMap).obj A :=
  MorphismProperty.Over.homMk (branchFiberMap c η hc A p)
    (branchFiberMap_fst c η hc A p)

/-- A chart restriction sends the branch index to its actual image point. -/
def chartPointMap (η : codimZeroPoints X) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') : chartPoints η A :=
  ⟨g.left.left p.val, by
    change Points.map A.hom (ofOver.pointsEquiv A.left (g.left.left p.val)) = (η : Points X)
    rw [ofOver.pointsEquiv_naturality, ← Points.map_comp]
    exact (congrArg (fun f ↦ Points.map f (ofOver.pointsEquiv A'.left p.val))
      (smallEtaleSite.w g)).trans p.property⟩

/-- The actual restriction of branch spectra is the spectrum of the ordinary stalk map. -/
def branchRestriction (η : codimZeroPoints X) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    branchOver η A' p ⟶ branchOver η A (chartPointMap η g p) :=
  Over.homMk (Spec.map (g.left.left.stalkMap p.val)) (by
    change Spec.map (g.left.left.stalkMap p.val) ≫
      (A.left.left.fromSpecStalk (g.left.left p.val) ≫ A.left.hom) =
      A'.left.left.fromSpecStalk p.val ≫ A'.left.hom
    rw [← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, g.left.w])

/-- Branch restriction retains the original map to the chart. -/
theorem branchRestriction_chartMap (η : codimZeroPoints X) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    branchRestriction η g p ≫ branchChartMap η A (chartPointMap η g p) =
      branchChartMap η A' p ≫ g.left := by
  apply Over.OverMorphism.ext
  exact Scheme.SpecMap_stalkMap_fromSpecStalk g.left.left

private theorem stalkMap_mono (c : OpenImmersionChart X) :
    Mono (C := (Over S)ᵒᵖ ⥤ Type u) c.stalkMap := by
  apply MorphismProperty.presheaf_monomorphisms_le_monomorphisms c.stalkMap
  apply MorphismProperty.relative_monotone _ _ (markedStalk_flat_preimmersion c)
  intro U V j hj
  letI : AlgebraicGeometry.IsPreimmersion j.left := hj.2
  exact Over.mono_of_mono_left j

/-- The ordinary stalk restriction is over the specified marked stalk spectrum. -/
theorem branchRestriction_toStalk (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    branchRestriction η g p ≫ branchToStalk c η hc A (chartPointMap η g p) =
      branchToStalk c η hc A' p := by
  let f : yoneda.obj c.stalkOver ⟶ X.functorOfPoints := c.stalkMap
  letI : Mono f := stalkMap_mono c
  have hA : yoneda.map (branchToStalk c η hc A (chartPointMap η g p)) ≫ f =
      yoneda.map (branchChartMap η A (chartPointMap η g p)) ≫
        (A.hom : yoneda.obj A.left ⟶ X.functorOfPoints) :=
    (branchToStalk_fac c η hc A (chartPointMap η g p)).trans
      (branchMap_eq η A (chartPointMap η g p))
  have hA' : yoneda.map (branchToStalk c η hc A' p) ≫ f =
      yoneda.map (branchChartMap η A' p) ≫
        (A'.hom : yoneda.obj A'.left ⟶ X.functorOfPoints) :=
    (branchToStalk_fac c η hc A' p).trans (branchMap_eq η A' p)
  have hg : yoneda.map g.left ≫ (A.hom : yoneda.obj A.left ⟶ X.functorOfPoints) =
      (A'.hom : yoneda.obj A'.left ⟶ X.functorOfPoints) := smallEtaleSite.w g
  apply yoneda.map_injective
  apply (cancel_mono f).mp
  rw [yoneda.map_comp, Category.assoc, hA, hA', ← Category.assoc,
    ← yoneda.map_comp, branchRestriction_chartMap, yoneda.map_comp, Category.assoc, hg]

/-- The canonical ordinary stalk restriction is a morphism of actual source-site charts. -/
def branchSiteRestriction (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    branchSite c η hc A' p ⟶ branchSite c η hc A (chartPointMap η g p) :=
  MorphismProperty.CostructuredArrow.homMk (branchRestriction η g p) trivial (by
    change yoneda.map (branchRestriction η g p) ≫
      yoneda.map (branchToStalk c η hc A (chartPointMap η g p)) =
        yoneda.map (branchToStalk c η hc A' p)
    rw [← yoneda.map_comp, branchRestriction_toStalk])

private theorem branchArrow_restrict_fst
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    NatTrans.vcomp
      ((smallEtaleToSpaces (ofOver c.stalkOver)).map (branchSiteRestriction c η hc g p) ≫
        branchArrow c η hc A (chartPointMap η g p)).left
      (CategoryTheory.Limits.pullback.fst (homFunctor c.stalkMap) (homFunctor A.hom)) =
    NatTrans.vcomp
      (branchArrow c η hc A' p ≫ (etaleBaseChange c.stalkMap).map g).left
      (CategoryTheory.Limits.pullback.fst (homFunctor c.stalkMap) (homFunctor A.hom)) := by
  change (yoneda.map (branchRestriction η g p) ≫
      CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap) (g := homFunctor A.hom)
        (ofOverMap (branchToStalk c η hc A (chartPointMap η g p)))
        (ofOverMap (branchChartMap η A (chartPointMap η g p)))
        ((branchToStalk_fac c η hc A _).trans (branchMap_eq η A _))) ≫
          CategoryTheory.Limits.pullback.fst _ _ =
    (CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap) (g := homFunctor A'.hom)
      (ofOverMap (branchToStalk c η hc A' p)) (ofOverMap (branchChartMap η A' p))
      ((branchToStalk_fac c η hc A' p).trans (branchMap_eq η A' p)) ≫
        etaleBaseChangeMapNat c.stalkMap g) ≫ CategoryTheory.Limits.pullback.fst _ _
  rw [Category.assoc, CategoryTheory.Limits.pullback.lift_fst]
  rw [Category.assoc, show etaleBaseChangeMapNat c.stalkMap g ≫
    CategoryTheory.Limits.pullback.fst (homFunctor c.stalkMap) (homFunctor A.hom) =
      CategoryTheory.Limits.pullback.fst (homFunctor c.stalkMap) (homFunctor A'.hom) from
        (CategoryTheory.Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)]
  rw [CategoryTheory.Limits.pullback.lift_fst]
  change yoneda.map (branchRestriction η g p) ≫
    yoneda.map (branchToStalk c η hc A (chartPointMap η g p)) =
      yoneda.map (branchToStalk c η hc A' p)
  rw [← yoneda.map_comp, branchRestriction_toStalk]

private theorem branchArrow_restrict_snd
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    NatTrans.vcomp
      ((smallEtaleToSpaces (ofOver c.stalkOver)).map (branchSiteRestriction c η hc g p) ≫
        branchArrow c η hc A (chartPointMap η g p)).left
      (CategoryTheory.Limits.pullback.snd (homFunctor c.stalkMap) (homFunctor A.hom)) =
    NatTrans.vcomp
      (branchArrow c η hc A' p ≫ (etaleBaseChange c.stalkMap).map g).left
      (CategoryTheory.Limits.pullback.snd (homFunctor c.stalkMap) (homFunctor A.hom)) := by
  change (yoneda.map (branchRestriction η g p) ≫
      CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap) (g := homFunctor A.hom)
        (ofOverMap (branchToStalk c η hc A (chartPointMap η g p)))
        (ofOverMap (branchChartMap η A (chartPointMap η g p)))
        ((branchToStalk_fac c η hc A _).trans (branchMap_eq η A _))) ≫
          CategoryTheory.Limits.pullback.snd _ _ =
    (CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap) (g := homFunctor A'.hom)
      (ofOverMap (branchToStalk c η hc A' p)) (ofOverMap (branchChartMap η A' p))
      ((branchToStalk_fac c η hc A' p).trans (branchMap_eq η A' p)) ≫
        etaleBaseChangeMapNat c.stalkMap g) ≫ CategoryTheory.Limits.pullback.snd _ _
  rw [Category.assoc, CategoryTheory.Limits.pullback.lift_snd]
  rw [Category.assoc, show etaleBaseChangeMapNat c.stalkMap g ≫
    CategoryTheory.Limits.pullback.snd (homFunctor c.stalkMap) (homFunctor A.hom) =
      CategoryTheory.Limits.pullback.snd (homFunctor c.stalkMap) (homFunctor A'.hom) ≫
        ofOverMap g.left from CategoryTheory.Limits.pullback.lift_snd _ _ _]
  rw [← Category.assoc, CategoryTheory.Limits.pullback.lift_snd]
  change yoneda.map (branchRestriction η g p) ≫
    yoneda.map (branchChartMap η A (chartPointMap η g p)) =
      yoneda.map (branchChartMap η A' p) ≫ yoneda.map g.left
  rw [← yoneda.map_comp, branchRestriction_chartMap, yoneda.map_comp]

/-- Branch arrows commute with chart restriction in the actual fibre products. -/
theorem branchArrow_restrict (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) {A A' : smallEtaleSite X}
    (g : A' ⟶ A) (p : chartPoints η A') :
    (smallEtaleToSpaces (ofOver c.stalkOver)).map (branchSiteRestriction c η hc g p) ≫
        branchArrow c η hc A (chartPointMap η g p) =
      branchArrow c η hc A' p ≫ (etaleBaseChange c.stalkMap).map g := by
  apply MorphismProperty.Over.Hom.ext
  apply CategoryTheory.Limits.pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · exact branchArrow_restrict_fst c η hc g p
  · exact branchArrow_restrict_snd c η hc g p

end CodimZeroStalkFiber

end AlgebraicGeometry.AlgebraicSpace
