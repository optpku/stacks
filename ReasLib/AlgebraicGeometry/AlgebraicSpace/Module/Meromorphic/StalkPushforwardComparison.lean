module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.CodimensionZeroStalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.EtaleImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Marked stalk direct images: finite branch decomposition and one-point comparisons

The support lemmas concern the actual `pushforward (stalkMap) (pullback (stalkMap) F)` and
apply to arbitrary module sheaves and arbitrary small étale charts. On an affine étale chart
with one underlying point, an explicit stalk-colimit map recovers the unique global section
of a germ. This gives a comparison from the ordinary chart stalk to the value of the actual
lifted direct image, with scalar, germ, restriction and fraction formulas. The additional
`Subsingleton` hypothesis on this comparison is essential. The ordinary generic stalks
lying over the marked point form a disjoint open cover of the actual fibre. Below their
fixed coproduct comparison is proved invertible, with an explicit finite-branch hypothesis
supplied by finite components on compact opens. The general sections comparison is separate. On an avoided chart the empty branch product is canonically
identified with the actual direct-image value. The support proof uses the public module
right-Kan projections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.StalkPushforwardComparison

open Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false

private theorem ordinaryStalkSpec_subsingleton {T : Over S} (f : ofOver T ⟶ X)
    [Etale f] (η : codimZeroPoints X) (t : T.left)
    (ht : Points.mapOfOver f t = (η : Points X)) :
    Subsingleton (specStalkOver T t).left := by
  have hd : ringKrullDim (T.left.presheaf.stalk t) = 0 := by
    rw [← localRingDimAt_ofOver T t,
      Etale.localRingDimAt_eq f (ofOver.pointsEquiv T t)]
    change localRingDimAt (Points.mapOfOver f t) = 0
    rw [ht]
    exact η.property
  letI : Ring.KrullDimLE 0 (T.left.presheaf.stalk t) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  exact Ring.KrullDimLE.subsingleton_primeSpectrum (T.left.presheaf.stalk t)


/- The check host's baseline pullback modules predate the corresponding public helper API.
These expansions use the same representing square and its universal property;
they keep the branch interfaces usable with that baseline without adding another owner. -/
private theorem branch_presheaf_ofOverMap (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {U V : Over S} (f : U ⟶ V) (hf : P f.left) :
    (MorphismProperty.over P).presheaf (ofOverMap f) := by
  letI : (MorphismProperty.over P (X := S)).IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ MorphismProperty.of_isPullback (P := P)
      (sq.map (Over.forget S)) hg⟩
  exact MorphismProperty.relative_map hf

/-- The proved square of the existing representing pullback. -/
theorem branchRepresented_isPullback {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    CategoryTheory.IsPullback (yoneda.map (AlgebraicSpace.schemePullback.fst f g))
      (yoneda.map (AlgebraicSpace.schemePullback.snd f g)) f g := by
  unfold AlgebraicSpace.schemePullback.fst AlgebraicSpace.schemePullback.snd AlgebraicSpace.schemePullback
  rw [Functor.map_preimage]
  convert (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)).isPullback
      (g : yoneda.obj V ⟶ X.functorOfPoints) using 1 <;> rfl

/-- The explicit representing-square lift of two specified scheme morphisms. -/
def branchRepresentedLift {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    ofOver T ⟶ ofOver (AlgebraicSpace.schemePullback f g) := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOver T ⟶ ofOver (hr.pullback (g : yoneda.obj V ⟶ X.functorOfPoints))
  exact ofOverMap (hr.lift' a b h)

theorem branchRepresentedLift_fst {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    branchRepresentedLift f g a b h ≫ ofOverMap (AlgebraicSpace.schemePullback.fst f g) =
      ofOverMap a := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (AlgebraicSpace.schemePullback.fst f g) = ofOverMap a
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp,
    AlgebraicSpace.schemePullback.fst, Yoneda.fullyFaithful.map_preimage]
  exact congrArg yoneda.map (hr.lift'_fst a b h)

theorem branchRepresentedLift_snd {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    branchRepresentedLift f g a b h ≫ ofOverMap (AlgebraicSpace.schemePullback.snd f g) =
      ofOverMap b := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (AlgebraicSpace.schemePullback.snd f g) = ofOverMap b
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp, AlgebraicSpace.schemePullback.snd]
  exact congrArg yoneda.map (hr.lift'_snd a b h)

/-- The canonical comparison of the proved representing square with the presheaf pullback. -/
def branchPullbackPresheafIso {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    yoneda.obj (AlgebraicSpace.schemePullback f g) ≅ CategoryTheory.Limits.pullback
      (f : yoneda.obj U ⟶ X.functorOfPoints) (g : yoneda.obj V ⟶ X.functorOfPoints) :=
  (branchRepresented_isPullback f g).isoPullback

theorem branchPullbackPresheafIso_hom_fst {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    (branchPullbackPresheafIso f g).hom ≫ CategoryTheory.Limits.pullback.fst _ _ =
      yoneda.map (AlgebraicSpace.schemePullback.fst f g) :=
  (branchRepresented_isPullback f g).isoPullback_hom_fst

theorem branchPullbackPresheafIso_hom_snd {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    (branchPullbackPresheafIso f g).hom ≫ CategoryTheory.Limits.pullback.snd _ _ =
      yoneda.map (AlgebraicSpace.schemePullback.snd f g) :=
  (branchRepresented_isPullback f g).isoPullback_hom_snd

private theorem branchRepresented_snd_property {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hf : (MorphismProperty.over P).presheaf f) :
    P (AlgebraicSpace.schemePullback.snd f g).left :=
  hf.property g (yoneda.map (AlgebraicSpace.schemePullback.fst f g))
    (AlgebraicSpace.schemePullback.snd f g) (branchRepresented_isPullback f g)

private theorem branchRepresented_fst_property {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hg : (MorphismProperty.over P).presheaf g) :
    P (AlgebraicSpace.schemePullback.fst f g).left :=
  hg.property f (yoneda.map (AlgebraicSpace.schemePullback.snd f g))
    (AlgebraicSpace.schemePullback.fst f g) (branchRepresented_isPullback f g).flip

private theorem branch_fromSpecStalk_flat {Y : Scheme.{u}} (x : Y) :
    AlgebraicGeometry.Flat (Y.fromSpecStalk x) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : Y.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : U)
  letI := hU.isLocalization_stalk ⟨x, hxU⟩
  haveI : AlgebraicGeometry.Flat (Spec.map (Y.presheaf.germ U x hxU)) := by
    apply AlgebraicGeometry.Flat.SpecMap_iff.mpr
    change (algebraMap Γ(Y, U) (Y.presheaf.stalk x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  infer_instance

private theorem branch_stalkMap_isIso_of_flat_preimmersion {Z W : Scheme.{u}}
    (q : Z ⟶ W) [AlgebraicGeometry.Flat q] [AlgebraicGeometry.IsPreimmersion q] (z : Z) :
    IsIso (q.stalkMap z) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, q.stalkMap_surjective z⟩
  algebraize [(q.stalkMap z).hom]
  have : Module.FaithfullyFlat (W.presheaf.stalk (q z)) (Z.presheaf.stalk z) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (AlgebraicGeometry.Flat.stalkMap q z) (q.toLRSHom.prop z)
  exact ‹RingHom.FaithfullyFlat _›.injective


/-- Ordinary generic branches of an affine chart above a specified codimension-zero point.
The point condition is on the actual chart map to the algebraic space. -/
def affineChartBranches (η : codimZeroPoints X) (U : affineEtaleSite X) :=
  {p : minimalPrimes Γ(U.obj.left.left, ⊤) //
    Points.mapOfOver U.obj.hom (affineMeromorphicChartPoint X U p) = (η : Points X)}

/-- Every point of an étale chart over a codimension-zero point is an ordinary generic point.
No weak-assassin or finite-component assumption is involved. -/
theorem affineChartPoint_isGeneric_of_map_eq (η : codimZeroPoints X)
    (U : affineEtaleSite X) (x : U.obj.left.left)
    (hx : Points.mapOfOver U.obj.hom x = (η : Points X)) :
    x ∈ _root_.genericPoints U.obj.left.left :=
  (localRingDimAt_eq_zero_iff_forallEtaleAt_mem_genericPoints (η : Points X)).mp
    η.property U.obj.left U.obj.hom x
      (U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left)) hx

/-- Recover a marked ordinary branch from a chart point using its actual affine prime ideal.
The inverse affine generic-point correspondence has an explicit `primeIdealOf` formula. -/
def affineChartBranchOfPoint (η : codimZeroPoints X) (U : affineEtaleSite X)
    (x : U.obj.left.left) (hx : Points.mapOfOver U.obj.hom x = (η : Points X)) :
    affineChartBranches η U := by
  let g : {y : _root_.genericPoints U.obj.left.left //
      y.val ∈ (⊤ : U.obj.left.left.Opens)} :=
    ⟨⟨x, affineChartPoint_isGeneric_of_map_eq η U x hx⟩, trivial⟩
  let p := (GenericPointCoproduct.Affine.affineMinimalPrimesEquivGenericPoints
    U.obj.left.left ⟨⊤, isAffineOpen_top U.obj.left.left⟩).symm g
  refine ⟨p, ?_⟩
  change Points.mapOfOver U.obj.hom
    ((isAffineOpen_top U.obj.left.left).fromSpec
      ((isAffineOpen_top U.obj.left.left).primeIdealOf ⟨x, trivial⟩)) = (η : Points X)
  rw [IsAffineOpen.fromSpec_primeIdealOf]
  exact hx

/-- The branch recovered from a chart point has exactly that underlying point. -/
@[simp]
theorem affineChartBranchOfPoint_point (η : codimZeroPoints X) (U : affineEtaleSite X)
    (x : U.obj.left.left) (hx : Points.mapOfOver U.obj.hom x = (η : Points X)) :
    affineMeromorphicChartPoint X U (affineChartBranchOfPoint η U x hx).val = x := by
  exact (isAffineOpen_top U.obj.left.left).fromSpec_primeIdealOf ⟨x, trivial⟩

/-- The marked ordinary branches are precisely the actual chart points over the marked point.
Both directions use the explicit affine generic-point correspondence. -/
def affineChartBranchesEquivFiber (η : codimZeroPoints X) (U : affineEtaleSite X) :
    affineChartBranches η U ≃
      {x : U.obj.left.left // Points.mapOfOver U.obj.hom x = (η : Points X)} where
  toFun p := ⟨affineMeromorphicChartPoint X U p.val, p.property⟩
  invFun x := affineChartBranchOfPoint η U x.val x.property
  left_inv p := by
    apply Subtype.ext
    apply (GenericPointCoproduct.Affine.affineMinimalPrimesEquivGenericPoints
      U.obj.left.left ⟨⊤, isAffineOpen_top U.obj.left.left⟩).injective
    apply Subtype.ext
    apply Subtype.ext
    exact affineChartBranchOfPoint_point η U _ p.property
  right_inv x := by
    apply Subtype.ext
    exact affineChartBranchOfPoint_point η U x.val x.property

/-- The ordinary local spectrum of a marked branch, with its original base morphism. -/
def affineChartBranchOver (η : codimZeroPoints X) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : Over S :=
  specStalkOver U.obj.left (affineMeromorphicChartPoint X U p.val)

/-- The canonical branch morphism to the chart. -/
def affineChartBranchChartMap (η : codimZeroPoints X) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : affineChartBranchOver η U p ⟶ U.obj.left :=
  specStalkOverHom U.obj.left (affineMeromorphicChartPoint X U p.val)

/-- The ordinary branch morphism to `X`. This does not yet lift the branch to the
fibre of a specified marked stalk map. -/
def affineChartBranchMap (η : codimZeroPoints X) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : ofOver (affineChartBranchOver η U p) ⟶ X :=
  fromSpecStalk U.obj.hom (affineMeromorphicChartPoint X U p.val)

/-- The branch morphism retains its canonical factorization through the chart. -/
@[simp] theorem affineChartBranchMap_eq (η : codimZeroPoints X) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    affineChartBranchMap η U p =
      ofOverMap (affineChartBranchChartMap η U p) ≫ U.obj.hom := rfl

/-- Every point of the ordinary local spectrum lies over the marked point. -/
theorem affineChartBranchMap_apply (η : codimZeroPoints X) (U : affineEtaleSite X)
    (p : affineChartBranches η U) (z : (affineChartBranchOver η U p).left) :
    Points.mapOfOver (affineChartBranchMap η U p) z = (η : Points X) := by
  let x := affineMeromorphicChartPoint X U p.val
  have hdim : ringKrullDim (U.obj.left.left.presheaf.stalk x) = 0 := by
    rw [← localRingDimAt_ofOver U.obj.left x,
      Etale.localRingDimAt_eq U.obj.hom (ofOver.pointsEquiv U.obj.left x)]
    change localRingDimAt (Points.mapOfOver U.obj.hom x) = 0
    rw [p.property]
    exact η.property
  letI : Ring.KrullDimLE 0 (U.obj.left.left.presheaf.stalk x) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have hz : z = IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk x) :=
    (Ring.KrullDimLE.subsingleton_primeSpectrum _).elim _ _
  change Points.map (ofOverMap (specStalkOverHom U.obj.left x) ≫ U.obj.hom)
    (ofOver.pointsEquiv (specStalkOver U.obj.left x) z) = (η : Points X)
  rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
  change Points.mapOfOver U.obj.hom (U.obj.left.left.fromSpecStalk x z) = (η : Points X)
  rw [hz, Scheme.fromSpecStalk_closedPoint]
  exact p.property

/-- The entire ordinary branch lands in the marked open chart. -/
theorem affineChartBranchMap_range (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    Set.range (Points.map (affineChartBranchMap η U p)) ⊆ Set.range (Points.map c.ι) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨ofOver.pointsEquiv c.U c.u, ?_⟩
  exact hc.trans (by
    simpa only [Points.mapOfOver, Equiv.apply_symm_apply] using
      (affineChartBranchMap_apply η U p
        ((ofOver.pointsEquiv (affineChartBranchOver η U p)).symm z)).symm)

/-- Canonical scheme morphism from an ordinary branch into the marked open chart.
It uses the existing open-immersion lift, followed by the fully faithful Yoneda inverse. -/
def affineChartBranchToOpenChart (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : affineChartBranchOver η U p ⟶ c.U := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  exact Yoneda.fullyFaithful.preimage
    (IsOpenImmersion.liftOfOver c.ι (affineChartBranchMap η U p)
      (affineChartBranchMap_range c η hc U p))

/-- The open-chart lift is a factorization of the original branch map. -/
@[reassoc] theorem affineChartBranchToOpenChart_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    ofOverMap (affineChartBranchToOpenChart c η hc U p) ≫ c.ι =
      affineChartBranchMap η U p := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  unfold affineChartBranchToOpenChart
  rw [show ofOverMap (Yoneda.fullyFaithful.preimage
      (IsOpenImmersion.liftOfOver c.ι (affineChartBranchMap η U p)
        (affineChartBranchMap_range c η hc U p))) =
      IsOpenImmersion.liftOfOver c.ι (affineChartBranchMap η U p)
        (affineChartBranchMap_range c η hc U p) from Yoneda.fullyFaithful.map_preimage _]
  exact IsOpenImmersion.liftOfOver_fac _ _ _

/-- The open-chart factorization sends the branch closed point to the marked point. -/
theorem affineChartBranchToOpenChart_closedPoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    (affineChartBranchToOpenChart c η hc U p).left
        (IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk
          (affineMeromorphicChartPoint X U p.val))) = c.u := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  apply (ofOver.pointsEquiv c.U).injective
  apply Points.map_injective_of_mono c.ι
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp,
    affineChartBranchToOpenChart_fac]
  exact (affineChartBranchMap_apply η U p _).trans hc.symm

/-- The induced local-ring homomorphism, transported along the proved marked-point equation. -/
def affineChartBranchStalkHom (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    c.U.left.presheaf.stalk c.u ⟶ U.obj.left.left.presheaf.stalk
      (affineMeromorphicChartPoint X U p.val) :=
  affineChartBranchToOpenChart_closedPoint c η hc U p ▸
    Scheme.stalkClosedPointTo (affineChartBranchToOpenChart c η hc U p).left

/-- The local-spectrum lift retains the scheme map to the marked chart. -/
theorem affineChartBranchStalkHom_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    Spec.map (affineChartBranchStalkHom c η hc U p) ≫ c.U.left.fromSpecStalk c.u =
      (affineChartBranchToOpenChart c η hc U p).left := by
  let g := (affineChartBranchToOpenChart c η hc U p).left
  have aux : ∀ (v : c.U.left) (h : g (IsLocalRing.closedPoint
      (U.obj.left.left.presheaf.stalk (affineMeromorphicChartPoint X U p.val))) = v),
      Spec.map (h ▸ Scheme.stalkClosedPointTo g) ≫ c.U.left.fromSpecStalk v = g := by
    intro v h
    subst v
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  exact aux c.u (affineChartBranchToOpenChart_closedPoint c η hc U p)

/-- Canonical morphism from the ordinary branch to the actual marked stalk spectrum. -/
def affineChartBranchToStalk (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : affineChartBranchOver η U p ⟶ c.stalkOver :=
  Over.homMk (Spec.map (affineChartBranchStalkHom c η hc U p)) (by
    change Spec.map (affineChartBranchStalkHom c η hc U p) ≫
      (c.U.left.fromSpecStalk c.u ≫ c.U.hom) = _
    rw [← Category.assoc, affineChartBranchStalkHom_fac]
    exact (affineChartBranchToOpenChart c η hc U p).w)

/-- The branch map to the marked stalk spectrum lies over its original map to `X`. -/
theorem affineChartBranchToStalk_fac (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    ofOverMap (affineChartBranchToStalk c η hc U p) ≫ c.stalkMap =
      affineChartBranchMap η U p := by
  change ofOverMap (affineChartBranchToStalk c η hc U p) ≫
    (ofOverMap (specStalkOverHom c.U c.u) ≫ c.ι) = _
  rw [← Category.assoc]
  change (yoneda.map (affineChartBranchToStalk c η hc U p) ≫
    yoneda.map (specStalkOverHom c.U c.u)) ≫ c.ι = _
  rw [← yoneda.map_comp]
  have h : affineChartBranchToStalk c η hc U p ≫ specStalkOverHom c.U c.u =
      affineChartBranchToOpenChart c η hc U p := by
    apply Over.OverMorphism.ext
    exact affineChartBranchStalkHom_fac c η hc U p
  rw [h]
  exact affineChartBranchToOpenChart_fac c η hc U p

/-- The ordinary local branch maps to the actual functor-of-points fibre product.
Both components are the specified scheme maps; the pullback universal property supplies
the morphism, rather than a choice of a representative of the fibre. -/
def affineChartBranchFiberMap (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    ofOver (affineChartBranchOver η U p) ⟶ etaleBaseChangeSpace c.stalkMap U.obj :=
  CategoryTheory.Limits.pullback.lift (f := homFunctor c.stalkMap)
    (g := homFunctor U.obj.hom) (ofOverMap (affineChartBranchToStalk c η hc U p))
    (ofOverMap (affineChartBranchChartMap η U p))
    ((affineChartBranchToStalk_fac c η hc U p).trans (affineChartBranchMap_eq η U p))

/-- The same branch is explicitly mapped to the representing scheme pullback
before transport to the chosen algebraic-space pullback. -/
noncomputable def affineChartBranchSchemePullbackMap (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    ofOver (affineChartBranchOver η U p) ⟶
      ofOver (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap U.obj.hom) :=
  branchRepresentedLift
    c.stalkMap U.obj.hom (affineChartBranchToStalk c η hc U p)
    (affineChartBranchChartMap η U p)
    ((affineChartBranchToStalk_fac c η hc U p).trans
      (affineChartBranchMap_eq η U p))

@[reassoc]
theorem affineChartBranchSchemePullbackMap_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchSchemePullbackMap c η hc U p ≫
        ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst
          c.stalkMap U.obj.hom) =
      ofOverMap (affineChartBranchToStalk c η hc U p) :=
  branchRepresentedLift_fst
    c.stalkMap U.obj.hom (affineChartBranchToStalk c η hc U p)
    (affineChartBranchChartMap η U p)
    ((affineChartBranchToStalk_fac c η hc U p).trans
      (affineChartBranchMap_eq η U p))

@[reassoc]
theorem affineChartBranchSchemePullbackMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchSchemePullbackMap c η hc U p ≫
        ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd
          c.stalkMap U.obj.hom) =
      ofOverMap (affineChartBranchChartMap η U p) :=
  branchRepresentedLift_snd
    c.stalkMap U.obj.hom (affineChartBranchToStalk c η hc U p)
    (affineChartBranchChartMap η U p)
    ((affineChartBranchToStalk_fac c η hc U p).trans
      (affineChartBranchMap_eq η U p))

/-- Compatibility of the actual branch with the marked local spectrum projection. -/
@[reassoc] theorem affineChartBranchFiberMap_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchFiberMap c η hc U p ≫ etaleBaseChangeHom c.stalkMap U.obj =
      ofOverMap (affineChartBranchToStalk c η hc U p) :=
  CategoryTheory.Limits.pullback.lift_fst (f := homFunctor c.stalkMap)
    (g := homFunctor U.obj.hom) _ _ _

/-- Compatibility of the actual branch with the original affine chart projection. -/
@[reassoc] theorem affineChartBranchFiberMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchFiberMap c η hc U p ≫ etaleBaseChangeSnd c.stalkMap U.obj =
      ofOverMap (affineChartBranchChartMap η U p) :=
  CategoryTheory.Limits.pullback.lift_snd (f := homFunctor c.stalkMap)
    (g := homFunctor U.obj.hom) _ _ _

/-- Scheme pullback to the ordinary branch equals restriction of the algebraic-space
pullback along its specified map to `X`. The only inverse used in the scheme comparison
is the inherited unique inverse of `SchemeRestriction.pullbackComparison` (D1); no
isomorphism of endpoints or representative is supplied as additional data. This comparison
alone does not assert a decomposition of the marked fibre. -/
def affineChartBranchPullbackIso (η : codimZeroPoints X) (F : X.Modules)
    (hF : F.IsQuasicoherent) (U : affineEtaleSite X) (p : affineChartBranches η U) :
    (Scheme.Modules.pullback (affineChartBranchChartMap η U p).left).obj
        (affineMeromorphicChartModule X F U) ≅
      (Modules.restrictToScheme (affineChartBranchOver η U p)).obj
        ((Modules.pullback (affineChartBranchMap η U p)).obj F) :=
  (Modules.SchemeRestriction.pullbackComparisonIso (affineChartBranchChartMap η U p)
      ((Modules.pullback U.obj.hom).obj F)
      (Modules.pullback_quasiCoherentModuleProperty U.obj.hom hF)) ≪≫
    (Modules.restrictToScheme (affineChartBranchOver η U p)).mapIso
      ((Modules.pullbackCompIso (ofOverMap (affineChartBranchChartMap η U p))
        U.obj.hom).app F)

/-- The ordinary stalk-spectrum pullback is restriction of the marked-stalk module on
the actual fibre to the constructed branch. Both projection equations are used through
pullback composition. The inverse of the scheme comparison has precisely the inherited D1
debt disclosed in `affineChartBranchPullbackIso`; no decomposition is assumed. -/
def affineChartBranchFiberPullbackIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (F : X.Modules)
    (hF : F.IsQuasicoherent) (U : affineEtaleSite X) (p : affineChartBranches η U) :
    (Scheme.Modules.pullback (affineChartBranchChartMap η U p).left).obj
        (affineMeromorphicChartModule X F U) ≅
      (Modules.restrictToScheme (affineChartBranchOver η U p)).obj
        ((Modules.pullback (affineChartBranchFiberMap c η hc U p)).obj
          ((Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
            ((Modules.pullback c.stalkMap).obj F))) :=
  affineChartBranchPullbackIso η F hF U p ≪≫
    (Modules.restrictToScheme (affineChartBranchOver η U p)).mapIso
      (((Modules.pullbackCompIso (affineChartBranchFiberMap c η hc U p)
          (etaleBaseChangeHom c.stalkMap U.obj)).app ((Modules.pullback c.stalkMap).obj F) ≪≫
        eqToIso (congrArg (fun f ↦ (Modules.pullback f).obj ((Modules.pullback c.stalkMap).obj F))
          (affineChartBranchFiberMap_fst c η hc U p)) ≪≫
        (Modules.pullbackCompIso (ofOverMap (affineChartBranchToStalk c η hc U p))
          c.stalkMap).app F ≪≫
        eqToIso (congrArg (fun f ↦ (Modules.pullback f).obj F)
          (affineChartBranchToStalk_fac c η hc U p))).symm)


/-- The actual marked fibre over the affine étale chart. This is the existing
`etaleBaseChangeSpace` owner; the abbreviation prevents a parallel pullback
object from being introduced for branch arguments. -/
abbrev affineChartStalkFiber (c : OpenImmersionChart X) (U : affineEtaleSite X) :
    AlgebraicSpace S :=
  etaleBaseChangeSpace c.stalkMap U.obj

/-- The marked-stalk module on the actual fibre, using its first projection. -/
abbrev affineChartStalkFiberModule (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) : (affineChartStalkFiber c U).Modules :=
  (Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
    ((Modules.pullback c.stalkMap).obj F)

/-- Both projection descriptions of the module on the actual fibre agree by its
specified pullback square. The comparison uses only pullback composition. -/
def affineChartStalkFiberModuleIso (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) :
    affineChartStalkFiberModule c F U ≅
      (Modules.pullback (etaleBaseChangeSnd c.stalkMap U.obj)).obj
        ((Modules.pullback U.obj.hom).obj F) :=
  (Modules.pullbackCompIso (etaleBaseChangeHom c.stalkMap U.obj) c.stalkMap).app F ≪≫
    eqToIso (congrArg (fun f ↦ (Modules.pullback f).obj F)
      (etaleBaseChange_isPullback c.stalkMap U.obj).w) ≪≫
    ((Modules.pullbackCompIso (etaleBaseChangeSnd c.stalkMap U.obj) U.obj.hom).app F).symm

/-- Public source-facing name for the canonical open-chart lift. -/
def affineChartBranchOpenLift (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : affineChartBranchOver η U p ⟶ c.U :=
  affineChartBranchToOpenChart c η hc U p

/-- Public source-facing name for the canonical morphism into the actual fibre. -/
def affineChartBranchToFiber (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    ofOver (affineChartBranchOver η U p) ⟶ affineChartStalkFiber c U :=
  affineChartBranchFiberMap c η hc U p

@[reassoc]
theorem affineChartBranchToFiber_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchToFiber c η hc U p ≫ etaleBaseChangeHom c.stalkMap U.obj =
      ofOverMap (affineChartBranchToStalk c η hc U p) :=
  affineChartBranchFiberMap_fst c η hc U p

@[reassoc]
theorem affineChartBranchToFiber_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchToFiber c η hc U p ≫ etaleBaseChangeSnd c.stalkMap U.obj =
      ofOverMap (affineChartBranchChartMap η U p) :=
  affineChartBranchFiberMap_snd c η hc U p

/-- The image of one canonical branch in the actual fibre. -/
def affineChartBranchToFiberImage (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : Set (Points (affineChartStalkFiber c U)) :=
  Set.range (Points.map (affineChartBranchToFiber c η hc U p))

/-- The branch source is a one-point scheme: this is the local-ring
zero-dimensionality input used by the geometric branch comparison. -/
theorem affineChartBranchOver_subsingleton (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    Subsingleton (affineChartBranchOver η U p).left := by
  exact ordinaryStalkSpec_subsingleton U.obj.hom η
    (affineMeromorphicChartPoint X U p.val) p.property

/-- The marked stalk map is relatively flat and a preimmersion. These are
properties of the canonical stalk map, independently of its dimension. -/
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
    apply branch_presheaf_ofOverMap
    refine ⟨branch_fromSpecStalk_flat c.u, ?_⟩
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
theorem affineChartStalkFiberScheme_discrete (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    DiscreteTopology (AlgebraicGeometry.AlgebraicSpace.schemePullback
      c.stalkMap U.obj.hom).left := by
  letI : IsOpenImmersion c.ι := c.isOpenImmersion
  letI : Subsingleton c.stalkOver.left :=
    ordinaryStalkSpec_subsingleton c.ι η c.u hc
  have he : (MorphismProperty.over
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u})).presheaf U.obj.hom := by
    simpa only [Category.id_comp] using U.obj.prop.of_etale (𝟙 _)
      (ofOver_id_presheaf_etale U.obj.left)
  letI : AlgebraicGeometry.Etale
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst c.stalkMap U.obj.hom).left :=
    branchRepresented_fst_property
      c.stalkMap U.obj.hom _ he
  let q := (AlgebraicSpace.schemePullback.fst c.stalkMap U.obj.hom).left
  let w := IsLocalRing.closedPoint (c.U.left.presheaf.stalk c.u)
  have heq : q ⁻¹' ({w} : Set c.stalkOver.left) = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  exact ((q.fiberHomeo w).trans
    ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ _))).discreteTopology

/-- The canonical scheme morphism representing an ordinary branch in the fibre. -/
def affineChartBranchSchemeMap (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : affineChartBranchOver η U p ⟶
      AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap U.obj.hom :=
  Yoneda.fullyFaithful.preimage (affineChartBranchSchemePullbackMap c η hc U p)

@[reassoc]
theorem affineChartBranchSchemeMap_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchSchemeMap c η hc U p ≫
        AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom =
      affineChartBranchChartMap η U p := by
  apply yoneda.map_injective
  rw [yoneda.map_comp]
  change yoneda.map (Yoneda.fullyFaithful.preimage _) ≫ _ = _
  rw [Yoneda.fullyFaithful.map_preimage]
  exact affineChartBranchSchemePullbackMap_snd c η hc U p

/-- The specified branch is an open immersion into the representing scheme.
Its local-ring comparison uses the flat preimmersion to the original chart. -/
theorem affineChartBranchSchemeMap_isOpenImmersion (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    AlgebraicGeometry.IsOpenImmersion (affineChartBranchSchemeMap c η hc U p).left := by
  letI : DiscreteTopology (AlgebraicGeometry.AlgebraicSpace.schemePullback
      c.stalkMap U.obj.hom).left := affineChartStalkFiberScheme_discrete c η hc U
  have hq := branchRepresented_snd_property
    c.stalkMap U.obj.hom _ (markedStalk_flat_preimmersion c)
  letI : AlgebraicGeometry.Flat
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom).left := hq.1
  letI : AlgebraicGeometry.IsPreimmersion
      (AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom).left := hq.2
  letI : Subsingleton (affineChartBranchOver η U p).left :=
    affineChartBranchOver_subsingleton c η hc U p
  let j := (affineChartBranchSchemeMap c η hc U p).left
  let q := (AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom).left
  apply AlgebraicGeometry.IsOpenImmersion.iff_isIso_stalkMap.mpr
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    j.continuous (fun a b _ ↦ Subsingleton.elim a b)
    (fun _ _ ↦ isOpen_discrete _), ?_⟩
  intro z
  letI := branch_stalkMap_isIso_of_flat_preimmersion q (j z)
  haveI : IsIso ((j ≫ q).stalkMap z) := by
    change IsIso (((affineChartBranchSchemeMap c η hc U p) ≫
      AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom).left.stalkMap z)
    rw [affineChartBranchSchemeMap_snd]
    change IsIso ((U.obj.left.left.fromSpecStalk
      (affineMeromorphicChartPoint X U p.val)).stalkMap z)
    letI := branch_fromSpecStalk_flat (affineMeromorphicChartPoint X U p.val)
    exact branch_stalkMap_isIso_of_flat_preimmersion _ z
  rw [Scheme.Hom.stalkMap_comp] at this
  exact (isIso_comp_left_iff (q.stalkMap (j z)) (j.stalkMap z)).mp this

/-- The ordinary local-ring map of the specified branch is invertible. -/
theorem affineChartBranchSchemeMap_stalkMap_isIso (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U)
    (z : (affineChartBranchOver η U p).left) :
    IsIso ((affineChartBranchSchemeMap c η hc U p).left.stalkMap z) := by
  letI := affineChartBranchSchemeMap_isOpenImmersion c η hc U p
  infer_instance

/-- The specified branch identifies its ordinary local spectrum with its
open image in the representing fibre scheme. The equation fixes the comparison
to the original branch morphism. This existence statement is not a data owner. -/
theorem affineChartBranchSchemeMap_identifies_openBranch (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    ∃ (V : (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap U.obj.hom).left.Opens)
      (e : (affineChartBranchOver η U p).left ≅ V),
      e.hom ≫ V.ι = (affineChartBranchSchemeMap c η hc U p).left := by
  let j := (affineChartBranchSchemeMap c η hc U p).left
  letI : AlgebraicGeometry.IsOpenImmersion j := affineChartBranchSchemeMap_isOpenImmersion c η hc U p
  exact ⟨j.opensRange, j.isoOpensRange, j.isoOpensRange_hom_ι⟩

/-- The proved representing square identifies its scheme with the actual
functor-of-points fibre. Both directions are the canonical pullback lifts. -/
def affineChartStalkFiberSchemeIso (c : OpenImmersionChart X) (U : affineEtaleSite X) :
    ofOver (AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap U.obj.hom) ≅
      affineChartStalkFiber c U where
  hom := (branchPullbackPresheafIso
    c.stalkMap U.obj.hom).hom
  inv := (branchPullbackPresheafIso
    c.stalkMap U.obj.hom).inv
  hom_inv_id := (branchPullbackPresheafIso
    c.stalkMap U.obj.hom).hom_inv_id
  inv_hom_id := (branchPullbackPresheafIso
    c.stalkMap U.obj.hom).inv_hom_id

/-- The comparison carries the scheme branch to the originally specified
branch map, with its two original projections. -/
theorem affineChartBranchToFiber_eq_schemeMap (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchToFiber c η hc U p =
      ofOverMap (affineChartBranchSchemeMap c η hc U p) ≫
        (affineChartStalkFiberSchemeIso c U).hom := by
  apply CategoryTheory.Limits.pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · change affineChartBranchToFiber c η hc U p ≫ etaleBaseChangeHom _ _ = _
    rw [affineChartBranchToFiber_fst]
    change _ = NatTrans.vcomp (NatTrans.vcomp
      (yoneda.map (Yoneda.fullyFaithful.preimage
        (affineChartBranchSchemePullbackMap c η hc U p)))
      (branchPullbackPresheafIso
        c.stalkMap U.obj.hom).hom) _
    rw [Yoneda.fullyFaithful.map_preimage]
    exact (affineChartBranchSchemePullbackMap_fst c η hc U p).symm.trans
      (congrArg (fun k : yoneda.obj (AlgebraicGeometry.AlgebraicSpace.schemePullback
          c.stalkMap U.obj.hom) ⟶ yoneda.obj c.stalkOver ↦
        NatTrans.vcomp (affineChartBranchSchemePullbackMap c η hc U p) k)
          (branchPullbackPresheafIso_hom_fst
            c.stalkMap U.obj.hom)).symm
  · change affineChartBranchToFiber c η hc U p ≫ etaleBaseChangeSnd _ _ = _
    rw [affineChartBranchToFiber_snd]
    change _ = NatTrans.vcomp (NatTrans.vcomp
      (yoneda.map (Yoneda.fullyFaithful.preimage
        (affineChartBranchSchemePullbackMap c η hc U p)))
      (branchPullbackPresheafIso
        c.stalkMap U.obj.hom).hom) _
    rw [Yoneda.fullyFaithful.map_preimage]
    exact (affineChartBranchSchemePullbackMap_snd c η hc U p).symm.trans
      (congrArg (fun k : yoneda.obj (AlgebraicGeometry.AlgebraicSpace.schemePullback
          c.stalkMap U.obj.hom) ⟶ yoneda.obj U.obj.left ↦
        NatTrans.vcomp (affineChartBranchSchemePullbackMap c η hc U p) k)
          (branchPullbackPresheafIso_hom_snd
            c.stalkMap U.obj.hom)).symm

/-- The original, specified morphism into the actual fibre is an open immersion. -/
theorem affineChartBranchToFiber_isOpenImmersion (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    IsOpenImmersion (affineChartBranchToFiber c η hc U p) := by
  constructor
  rw [affineChartBranchToFiber_eq_schemeMap]
  letI := affineChartBranchSchemeMap_isOpenImmersion c η hc U p
  have hj : (MorphismProperty.over
      (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf
        (ofOverMap (affineChartBranchSchemeMap c η hc U p)) :=
    branch_presheaf_ofOverMap _ _ inferInstance
  exact (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion :
      MorphismProperty Scheme.{u})).presheaf
    (ofOverMap (affineChartBranchSchemeMap c η hc U p))
    (branchPullbackPresheafIso
      c.stalkMap U.obj.hom).hom).mpr hj

/-- The underlying branch image is the indicated singleton in the actual fibre. -/
theorem affineChartBranchToFiberImage_eq_singleton (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    affineChartBranchToFiberImage c η hc U p =
      {Points.mapOfOver (affineChartBranchToFiber c η hc U p)
        (IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk
          (affineMeromorphicChartPoint X U p.val)))} := by
  letI := affineChartBranchOver_subsingleton c η hc U p
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    apply congrArg (Points.map (affineChartBranchToFiber c η hc U p))
    apply (ofOver.pointsEquiv (affineChartBranchOver η U p)).symm.injective
    exact Subsingleton.elim _ _
  · rintro rfl
    exact ⟨ofOver.pointsEquiv (affineChartBranchOver η U p)
      (IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk
        (affineMeromorphicChartPoint X U p.val))), rfl⟩

/-- Each actual singleton branch image is open. -/
theorem affineChartBranchToFiberImage_isOpen (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    IsOpen (affineChartBranchToFiberImage c η hc U p) := by
  letI := affineChartBranchToFiber_isOpenImmersion c η hc U p
  apply Points.isOpen_range_map_of_etale
  simpa only [Category.id_comp] using
    Etale.of_etale (f := affineChartBranchToFiber c η hc U p) (𝟙 _)
      (ofOver_id_presheaf_etale (affineChartBranchOver η U p))

/-- The second projection of a branch has exactly its ordinary chart point. -/
theorem affineChartBranchChartMap_apply (η : codimZeroPoints X)
    (U : affineEtaleSite X) (p : affineChartBranches η U)
    (y : (affineChartBranchOver η U p).left) :
    (affineChartBranchChartMap η U p).left y = affineMeromorphicChartPoint X U p.val := by
  letI : Subsingleton (affineChartBranchOver η U p).left :=
    ordinaryStalkSpec_subsingleton U.obj.hom η
    (affineMeromorphicChartPoint X U p.val) p.property
  have hy : y = IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk
      (affineMeromorphicChartPoint X U p.val)) := Subsingleton.elim _ _
  rw [hy]
  exact Scheme.fromSpecStalk_closedPoint

/-- Distinct ordinary branches have disjoint images of their specified maps. -/
theorem affineChartBranchToFiberImage_disjoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) {p q : affineChartBranches η U} (hpq : p ≠ q) :
    Disjoint (affineChartBranchToFiberImage c η hc U p)
      (affineChartBranchToFiberImage c η hc U q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ha⟩ ⟨b, hb⟩
  apply hpq
  apply (affineChartBranchesEquivFiber η U).injective
  apply Subtype.ext
  have h := congrArg (Points.map (etaleBaseChangeSnd c.stalkMap U.obj))
    (ha.trans hb.symm)
  rw [← Points.map_comp, ← Points.map_comp,
    affineChartBranchToFiber_snd, affineChartBranchToFiber_snd] at h
  obtain ⟨a, rfl⟩ := (ofOver.pointsEquiv (affineChartBranchOver η U p)).surjective a
  obtain ⟨b, rfl⟩ := (ofOver.pointsEquiv (affineChartBranchOver η U q)).surjective b
  rw [← ofOver.pointsEquiv_naturality, ← ofOver.pointsEquiv_naturality,
    affineChartBranchChartMap_apply, affineChartBranchChartMap_apply] at h
  exact (ofOver.pointsEquiv U.obj.left).injective h

/-- Every point of the actual fibre lies in one of the specified ordinary
branch images. Injectivity is supplied by the flat preimmersion to the chart. -/
theorem affineChartBranchToFiberImage_cover (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    (⋃ p : affineChartBranches η U, affineChartBranchToFiberImage c η hc U p) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  let W := AlgebraicGeometry.AlgebraicSpace.schemePullback c.stalkMap U.obj.hom
  let q := AlgebraicGeometry.AlgebraicSpace.schemePullback.snd c.stalkMap U.obj.hom
  let e := affineChartStalkFiberSchemeIso c U
  let w : W.left := (ofOver.pointsEquiv W).symm (Points.map e.inv z)
  have hz : Points.map e.hom (ofOver.pointsEquiv W w) = z := by
    dsimp only [w]
    rw [Equiv.apply_symm_apply, ← Points.map_comp, e.inv_hom_id, Points.map_id]
  have hx : Points.mapOfOver U.obj.hom (q.left w) = (η : Points X) := by
    have hw : ofOverMap (AlgebraicGeometry.AlgebraicSpace.schemePullback.fst
        c.stalkMap U.obj.hom) ≫ c.stalkMap = ofOverMap q ≫ U.obj.hom :=
      (branchRepresented_isPullback
        c.stalkMap U.obj.hom).w
    have h := congrArg (fun t : ofOver W ⟶ X ↦ Points.map t
      (ofOver.pointsEquiv W w)) hw
    rw [Points.map_comp, Points.map_comp, ← ofOver.pointsEquiv_naturality,
      ← ofOver.pointsEquiv_naturality] at h
    exact h.symm.trans (c.stalkMap_apply_of_codimZero η hc _)
  let p := affineChartBranchOfPoint η U (q.left w) hx
  let v := IsLocalRing.closedPoint (U.obj.left.left.presheaf.stalk
    (affineMeromorphicChartPoint X U p.val))
  have hv : (affineChartBranchSchemeMap c η hc U p).left v = w := by
    have hq := branchRepresented_snd_property
      c.stalkMap U.obj.hom _ (markedStalk_flat_preimmersion c)
    letI : AlgebraicGeometry.IsPreimmersion q.left := hq.2
    apply q.left.isEmbedding.injective
    change ((affineChartBranchSchemeMap c η hc U p) ≫ q).left v = _
    rw [affineChartBranchSchemeMap_snd, affineChartBranchChartMap_apply]
    exact affineChartBranchOfPoint_point η U (q.left w) hx
  apply Set.mem_iUnion.mpr
  refine ⟨p, ofOver.pointsEquiv (affineChartBranchOver η U p) v, ?_⟩
  rw [affineChartBranchToFiber_eq_schemeMap, Points.map_comp,
    ← ofOver.pointsEquiv_naturality, hv]
  exact hz

/-- The specified ordinary local spectra are disjoint open branches covering
the actual fibre. Their open-immersion proofs include the ordinary stalk
comparison through the flat preimmersion to the original chart. -/
theorem affineChartBranchToFiber_geometric_properties
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X) :
    (∀ p : affineChartBranches η U,
      IsOpenImmersion (affineChartBranchToFiber c η hc U p) ∧
        IsOpen (affineChartBranchToFiberImage c η hc U p)) ∧
      (∀ {p q : affineChartBranches η U}, p ≠ q →
        Disjoint (affineChartBranchToFiberImage c η hc U p)
          (affineChartBranchToFiberImage c η hc U q)) ∧
      (⋃ p : affineChartBranches η U, affineChartBranchToFiberImage c η hc U p) =
        Set.univ := by
  exact ⟨fun p ↦ ⟨affineChartBranchToFiber_isOpenImmersion c η hc U p,
    affineChartBranchToFiberImage_isOpen c η hc U p⟩,
    fun hpq ↦ affineChartBranchToFiberImage_disjoint c η hc U hpq,
    affineChartBranchToFiberImage_cover c η hc U⟩

/-- Every point of the actual marked fibre is isolated. -/
theorem affineChartStalkFiber_isOpen_singleton (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (z : Points (affineChartStalkFiber c U)) :
    IsOpen ({z} : Set (Points (affineChartStalkFiber c U))) := by
  have hz : z ∈ ⋃ p : affineChartBranches η U,
      affineChartBranchToFiberImage c η hc U p := by
    rw [affineChartBranchToFiberImage_cover c η hc U]
    trivial
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
  have ho := affineChartBranchToFiberImage_isOpen c η hc U p
  rw [affineChartBranchToFiberImage_eq_singleton c η hc U p] at hp ho
  rw [Set.mem_singleton_iff.mp hp]
  exact ho

/-- The open-immersion component of the geometric comparison is the
étale-local-ring comparison for the specified branch. -/
theorem affineChartBranchToFiber_etaleLocalRingComparison
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    IsOpenImmersion (affineChartBranchToFiber c η hc U p) :=
  (affineChartBranchToFiber_geometric_properties c η hc U).1 p |>.1

/-- The marked pullback comparison under the source-facing name used by the
original branch specification. It is the explicit module comparison already
constructed from the chart pullback and both projection formulas. -/
def affineChartBranchMarkedPullbackIso (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (F : X.Modules) (hF : F.IsQuasicoherent) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    (Scheme.Modules.pullback (affineChartBranchChartMap η U p).left).obj
        (affineMeromorphicChartModule X F U) ≅
      (Modules.restrictToScheme (affineChartBranchOver η U p)).obj
        ((Modules.pullback (affineChartBranchToFiber c η hc U p)).obj
          ((Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
            ((Modules.pullback c.stalkMap).obj F))) :=
  affineChartBranchFiberPullbackIso c η hc F hF U p

/-- Points of every scheme chart in the actual stalk-pushforward Kan diagram land over η. -/
theorem chartArrow_point_over (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : smallEtaleSite X)
    (a : StructuredArrow (op ((etaleBaseChange c.stalkMap).obj U))
      (smallEtaleToSpaces (ofOver c.stalkOver)).op) (x : a.right.unop.left.left) :
    Points.mapOfOver U.hom ((etaleSquareOfArrow c.stalkMap U a).map.left x) = (η : Points X) := by
  let sq := etaleSquareOfArrow c.stalkMap U a
  let z₀ := ofOver.pointsEquiv sq.left.left x
  let z := Points.map sq.left.hom z₀
  have hw := congrArg (fun k : ofOver sq.left.left ⟶ X ↦ Points.map k z₀) sq.w
  have hz : Points.map c.stalkMap z = (η : Points X) := by
    simpa only [Points.mapOfOver, Equiv.apply_symm_apply] using
      c.stalkMap_apply_of_codimZero η hc ((ofOver.pointsEquiv c.stalkOver).symm z)
  exact (congrArg (Points.map U.hom) (ofOver.pointsEquiv_naturality sq.map x)).trans
    ((Points.map_comp (ofOverMap sq.map) U.hom z₀).symm.trans
      (hw.symm.trans ((Points.map_comp sq.left.hom c.stalkMap z₀).trans hz)))

/-- Identify the ordinary generic branch of a point in an actual inverse-image scheme chart. -/
def affineChartBranchOfArrow (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (a : StructuredArrow (op ((etaleBaseChange c.stalkMap).obj U.obj))
      (smallEtaleToSpaces (ofOver c.stalkOver)).op) (x : a.right.unop.left.left) :
    affineChartBranches η U :=
  affineChartBranchOfPoint η U ((etaleSquareOfArrow c.stalkMap U.obj a).map.left x)
    (chartArrow_point_over c η hc U.obj a x)

/-- The branch read from an actual inverse-image chart retains its actual projection to U. -/
@[simp]
theorem affineChartBranchOfArrow_point (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (a : StructuredArrow (op ((etaleBaseChange c.stalkMap).obj U.obj))
      (smallEtaleToSpaces (ofOver c.stalkOver)).op) (x : a.right.unop.left.left) :
    affineMeromorphicChartPoint X U (affineChartBranchOfArrow c η hc U a x).val =
      (etaleSquareOfArrow c.stalkMap U.obj a).map.left x :=
  affineChartBranchOfPoint_point η U _ _

/-- Finite components on compact opens imply that each marked branch product is finite. -/
instance affineChartBranches_finite [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (η : codimZeroPoints X) (U : affineEtaleSite X) : Finite (affineChartBranches η U) := by
  letI := (affineDescent_chart_finite_minimalPrimes U).fintype
  exact Finite.of_injective (fun p : affineChartBranches η U ↦ p.val) Subtype.val_injective

/-- The specified ordinary branch, viewed as an open subspace of the actual fibre.
The source and inclusion are the original branch data, without choosing a representative. -/
def affineChartBranchOpenSubspace (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) : OpenSubspace (affineChartStalkFiber c U) where
  X := ofOver (affineChartBranchOver η U p)
  ι := affineChartBranchFiberMap c η hc U p
  isOpenImmersion := affineChartBranchToFiber_isOpenImmersion c η hc U p

/-- The actual fibre is discrete, as a consequence of the proved open branch cover. -/
theorem affineChartStalkFiber_discrete (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X) :
    DiscreteTopology (Points (affineChartStalkFiber c U)) :=
  discreteTopology_iff_isOpen_singleton.mpr (affineChartStalkFiber_isOpen_singleton c η hc U)

/-- Each specified open branch is also closed; no finiteness is needed for this fact. -/
theorem affineChartBranchToFiberImage_isClopen (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    IsClopen (affineChartBranchToFiberImage c η hc U p) := by
  letI := affineChartStalkFiber_discrete c η hc U
  exact ⟨isClosed_discrete _, isOpen_discrete _⟩

/-- The fixed coproduct comparison: its components are exactly the original
`affineChartBranchFiberMap`s, including when the branch index is empty. -/
def affineChartBranchesToFiber (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X) :
    AlgebraicSpace.coproduct (fun p : affineChartBranches η U ↦
      ofOver (affineChartBranchOver η U p)) ⟶ affineChartStalkFiber c U :=
  AlgebraicSpace.coproductDesc (affineChartBranchFiberMap c η hc U)

/-- The fixed comparison restricts to the originally specified branch map. -/
@[reassoc]
theorem affineChartBranchesToFiber_ι (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    (p : affineChartBranches η U) :
    AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
        ofOver (affineChartBranchOver η U q)) p ≫ affineChartBranchesToFiber c η hc U =
      affineChartBranchFiberMap c η hc U p :=
  AlgebraicSpace.coproductι_desc (affineChartBranchFiberMap c η hc U) p

/-- The open branches cover the representing scheme as schemes, not only after
forgetting to points of the algebraic space. -/
theorem affineChartBranchSchemeMap_cover (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X)
    (w : (AlgebraicSpace.schemePullback c.stalkMap U.obj.hom).left) :
    ∃ p : affineChartBranches η U,
      w ∈ Set.range (affineChartBranchSchemeMap c η hc U p).left := by
  let W := AlgebraicSpace.schemePullback c.stalkMap U.obj.hom
  let e := affineChartStalkFiberSchemeIso c U
  have hz : Points.map e.hom (ofOver.pointsEquiv W w) ∈
      ⋃ p : affineChartBranches η U, affineChartBranchToFiberImage c η hc U p := by
    rw [affineChartBranchToFiberImage_cover c η hc U]
    trivial
  obtain ⟨p, a, ha⟩ := Set.mem_iUnion.mp hz
  obtain ⟨a, rfl⟩ := (ofOver.pointsEquiv (affineChartBranchOver η U p)).surjective a
  refine ⟨p, a, ?_⟩
  rw [affineChartBranchToFiber_eq_schemeMap, Points.map_comp,
    ← ofOver.pointsEquiv_naturality] at ha
  have hi : Function.Injective (Points.map e.hom) := by
    intro x y h
    have hh := congrArg (Points.map e.inv) h
    simpa only [← Points.map_comp, e.hom_inv_id, Points.map_id] using hh
  exact (ofOver.pointsEquiv W).injective (hi ha)

/-- Different branch schemes have disjoint ranges in the representing scheme. -/
theorem affineChartBranchSchemeMap_disjoint (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) {p q : affineChartBranches η U} (hpq : p ≠ q) :
    Disjoint (Set.range (affineChartBranchSchemeMap c η hc U p).left)
      (Set.range (affineChartBranchSchemeMap c η hc U q).left) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a, ha⟩ ⟨b, hb⟩
  have hp : Points.map (affineChartBranchToFiber c η hc U p)
      (ofOver.pointsEquiv (affineChartBranchOver η U p) a) ∈
        affineChartBranchToFiberImage c η hc U p := ⟨_, rfl⟩
  have hq : Points.map (affineChartBranchToFiber c η hc U p)
      (ofOver.pointsEquiv (affineChartBranchOver η U p) a) ∈
        affineChartBranchToFiberImage c η hc U q := by
    refine ⟨ofOver.pointsEquiv (affineChartBranchOver η U q) b, ?_⟩
    rw [affineChartBranchToFiber_eq_schemeMap, affineChartBranchToFiber_eq_schemeMap,
      Points.map_comp, Points.map_comp, ← ofOver.pointsEquiv_naturality,
      ← ofOver.pointsEquiv_naturality, ha, hb]
  exact (Set.disjoint_left.mp (affineChartBranchToFiberImage_disjoint c η hc U hpq)) hp hq

/-- The actual branch arrows generate a covering sieve on the representing scheme over `S`. -/
theorem affineChartBranchSchemeMap_covering (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    Sieve.ofArrows (affineChartBranchOver η U) (affineChartBranchSchemeMap c η hc U) ∈
      Scheme.fppfTopology.over S (AlgebraicSpace.schemePullback c.stalkMap U.obj.hom) := by
  rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  apply Scheme.zariskiPrecoverage_le_fppfPrecoverage
  apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
  exact ⟨affineChartBranchSchemeMap_cover c η hc U,
    affineChartBranchSchemeMap_isOpenImmersion c η hc U⟩

/-- A constructed colimit certificate for the branch cover in small-valued fppf sheaves.
The descent map is mathlib's sheaf extension on the actual open covering sieve.
Disjointness makes all off-diagonal overlaps empty. No colimit data is assumed. -/
def affineChartBranchSchemeSheafIsColimit (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk
      ((Scheme.fppfTopology.over S).yoneda.obj (AlgebraicSpace.schemePullback
        c.stalkMap U.obj.hom))
      (fun p : affineChartBranches η U ↦
        (Scheme.fppfTopology.over S).yoneda.map (affineChartBranchSchemeMap c η hc U p))) := by
  letI (p : affineChartBranches η U) :
      AlgebraicGeometry.IsOpenImmersion (affineChartBranchSchemeMap c η hc U p).left :=
    affineChartBranchSchemeMap_isOpenImmersion c η hc U p
  letI (p : affineChartBranches η U) : Mono (affineChartBranchSchemeMap c η hc U p) :=
    Over.mono_of_mono_left _
  letI : ∀ p : affineChartBranches η U,
      Mono ((CategoryTheory.Limits.Cofan.mk _ (affineChartBranchSchemeMap c η hc U)).inj p) :=
    fun p ↦ by
      change Mono (affineChartBranchSchemeMap c η hc U p)
      exact Over.mono_of_mono_left _
  apply (Scheme.fppfTopology.over S).isColimitCofanMkYoneda
    (affineChartBranchOver η U)
    (c := CategoryTheory.Limits.Cofan.mk _ (affineChartBranchSchemeMap c η hc U))
    (affineChartBranchSchemeMap_covering c η hc U)
  · intro Y hY
    letI : IsEmpty Y.left := AlgebraicGeometry.isInitial_iff_isEmpty.mp
      ⟨CategoryTheory.Limits.IsInitial.isInitialObj (Over.forget S) Y hY⟩
    apply (Scheme.fppfTopology.mem_over_iff _).mpr
    rw [(Sieve.overEquiv Y).map_bot]
    exact Scheme.bot_mem_grothendieckTopology Y.left
  · intro p q hpq Y a b hab
    letI : IsEmpty Y.left := ⟨fun y ↦
      Set.disjoint_left.mp (affineChartBranchSchemeMap_disjoint c η hc U hpq)
        ⟨a.left y, rfl⟩ ⟨b.left y,
          congrArg (fun t ↦ t.left y) hab.symm⟩⟩
    let hY : CategoryTheory.Limits.IsInitial Y.left := AlgebraicGeometry.isInitialOfIsEmpty
    exact ⟨CategoryTheory.Limits.IsInitial.ofUniqueHom
      (fun Z ↦ Over.homMk (hY.to Z.left) (hY.hom_ext _ _))
      (fun Z f ↦ Over.OverMorphism.ext (hY.hom_ext _ _))⟩

/-- The actual finite disjoint branch cover makes the specified coproduct comparison
invertible. Finiteness is kept explicit and is supplied by finite components on compact
opens via `affineChartBranches_finite`. The geometric inputs are open immersions, their
pairwise disjoint images and their cover, rather than a bijection on points. -/
theorem affineChartBranchesToFiber_isIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    [Finite (affineChartBranches η U)] : IsIso (affineChartBranchesToFiber c η hc U) := by
  let B := fun p : affineChartBranches η U ↦ ofOver (affineChartBranchOver η U p)
  let W := AlgebraicSpace.schemePullback c.stalkMap U.obj.hom
  let j := affineChartBranchSchemeMap c η hc U
  let C := AlgebraicSpace.coproduct B
  let h := affineChartBranchSchemeSheafIsColimit c η hc U
  let r : (Scheme.fppfTopology.over S).yoneda.obj W ⟶ toSmallSheaf C :=
    CategoryTheory.Limits.Cofan.IsColimit.desc h (fun p ↦ sheafHom (AlgebraicSpace.coproductι B p))
  let f : C ⟶ ofOver W := AlgebraicSpace.coproductDesc (fun p ↦ ofOverMap (j p))
  have hr (p : affineChartBranches η U) :
      ofOverMap (j p) ≫ r.hom = AlgebraicSpace.coproductι B p :=
    congrArg (fun t : (Scheme.fppfTopology.over S).yoneda.obj (affineChartBranchOver η U p) ⟶
      toSmallSheaf C ↦ t.hom)
      (CategoryTheory.Limits.Cofan.IsColimit.fac h
        (fun p ↦ sheafHom (AlgebraicSpace.coproductι B p)) p)
  have hfr : f ≫ r.hom = 𝟙 C := by
    obtain ⟨q, hq, huniq⟩ := AlgebraicSpace.coproductSheaf_universal B C.functorOfPoints
      C.isSheaf (fun p ↦ AlgebraicSpace.coproductι B p)
    apply (huniq (NatTrans.vcomp f r.hom) ?_).trans
      (huniq (𝟙 C.functorOfPoints) ?_).symm
    · intro p
      change AlgebraicSpace.coproductι B p ≫ f ≫ r.hom = _
      rw [← Category.assoc, AlgebraicSpace.coproductι_desc]
      exact hr p
    · intro p
      exact Category.comp_id (AlgebraicSpace.coproductι B p :
        (B p).functorOfPoints ⟶ C.functorOfPoints)
  have hrf : r.hom ≫ f = 𝟙 (ofOver W) := by
    have hh : r ≫ toSmallSheafMap f = 𝟙 ((Scheme.fppfTopology.over S).yoneda.obj W) := by
      apply CategoryTheory.Limits.Cofan.IsColimit.hom_ext h
      intro p
      apply Sheaf.hom_ext
      change ofOverMap (j p) ≫ r.hom ≫ f = ofOverMap (j p) ≫ 𝟙 _
      rw [← Category.assoc, hr, AlgebraicSpace.coproductι_desc, Category.comp_id]
    exact congrArg (fun t ↦ t.hom) hh
  let e : C ≅ ofOver W := ⟨f, r.hom, hfr, hrf⟩
  have hfe : affineChartBranchesToFiber c η hc U =
      e.hom ≫ (affineChartStalkFiberSchemeIso c U).hom := by
    obtain ⟨q, hq, huniq⟩ := AlgebraicSpace.coproductSheaf_universal B
      (affineChartStalkFiber c U).functorOfPoints (affineChartStalkFiber c U).isSheaf
      (affineChartBranchFiberMap c η hc U)
    apply (huniq (affineChartBranchesToFiber c η hc U) ?_).trans
      (huniq (NatTrans.vcomp f (affineChartStalkFiberSchemeIso c U).hom) ?_).symm
    · intro p
      exact affineChartBranchesToFiber_ι c η hc U p
    · intro p
      change AlgebraicSpace.coproductι B p ≫ f ≫ _ = _
      rw [← Category.assoc, AlgebraicSpace.coproductι_desc]
      exact (affineChartBranchToFiber_eq_schemeMap c η hc U p).symm
  let d := e ≪≫ affineChartStalkFiberSchemeIso c U
  exact ⟨⟨d.inv, by rw [hfe]; exact d.hom_inv_id, by rw [hfe]; exact d.inv_hom_id⟩⟩

/-- The isomorphism of the actual fibre with the finite coproduct of the specified
ordinary stalk spectra. Its forward map is fixed before its inverse is taken. -/
def affineChartBranchesFiberIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    [Finite (affineChartBranches η U)] :
    AlgebraicSpace.coproduct (fun p : affineChartBranches η U ↦
      ofOver (affineChartBranchOver η U p)) ≅ affineChartStalkFiber c U := by
  letI := affineChartBranchesToFiber_isIso c η hc U
  exact asIso (affineChartBranchesToFiber c η hc U)

/-- The decomposition isomorphism has the specified comparison as its forward map. -/
@[simp]
theorem affineChartBranchesFiberIso_hom (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (U : affineEtaleSite X)
    [Finite (affineChartBranches η U)] :
    (affineChartBranchesFiberIso c η hc U).hom = affineChartBranchesToFiber c η hc U := rfl

/-- The unique inverse sends each specified actual branch to its original coproduct
inclusion. This is a calculation rule for the inverse, not a choice of a branch object. -/
@[reassoc]
theorem affineChartBranchesFiberIso_ι_inv (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) [Finite (affineChartBranches η U)] (p : affineChartBranches η U) :
    affineChartBranchFiberMap c η hc U p ≫ (affineChartBranchesFiberIso c η hc U).inv =
      AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
        ofOver (affineChartBranchOver η U q)) p := by
  rw [← affineChartBranchesToFiber_ι c η hc U p, Category.assoc]
  change _ ≫ (affineChartBranchesFiberIso c η hc U).hom ≫
    (affineChartBranchesFiberIso c η hc U).inv = _
  rw [Iso.hom_inv_id, Category.comp_id]

/-- The first projection of the decomposition on each original summand. -/
@[reassoc]
theorem affineChartBranchesToFiber_ι_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
        ofOver (affineChartBranchOver η U q)) p ≫
      affineChartBranchesToFiber c η hc U ≫ etaleBaseChangeHom c.stalkMap U.obj =
        ofOverMap (affineChartBranchToStalk c η hc U p) := by
  rw [affineChartBranchesToFiber_ι_assoc, affineChartBranchFiberMap_fst]

/-- The chart projection of the decomposition on each original summand. -/
@[reassoc]
theorem affineChartBranchesToFiber_ι_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) (p : affineChartBranches η U) :
    AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
        ofOver (affineChartBranchOver η U q)) p ≫
      affineChartBranchesToFiber c η hc U ≫ etaleBaseChangeSnd c.stalkMap U.obj =
        ofOverMap (affineChartBranchChartMap η U p) := by
  rw [affineChartBranchesToFiber_ι_assoc, affineChartBranchFiberMap_snd]

/-- Maps out of the fixed branch coproduct are determined by its original inclusions. -/
theorem affineChartBranches_hom_ext (η : codimZeroPoints X) (U : affineEtaleSite X)
    {Y : AlgebraicSpace S}
    (f g : AlgebraicSpace.coproduct (fun p : affineChartBranches η U ↦
      ofOver (affineChartBranchOver η U p)) ⟶ Y)
    (h : ∀ p, AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
      ofOver (affineChartBranchOver η U q)) p ≫ f =
        AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
          ofOver (affineChartBranchOver η U q)) p ≫ g) : f = g := by
  obtain ⟨q, hq, huniq⟩ := AlgebraicSpace.coproductSheaf_universal
    (fun p : affineChartBranches η U ↦ ofOver (affineChartBranchOver η U p))
    Y.functorOfPoints Y.isSheaf (fun p ↦
      NatTrans.vcomp (AlgebraicSpace.coproductι
        (fun q : affineChartBranches η U ↦ ofOver (affineChartBranchOver η U q)) p) g)
  exact (huniq f h).trans (huniq g (fun _ ↦ rfl)).symm

/-- The marked projection of the fixed coproduct is the coproduct of the original
branch maps to the marked stalk spectrum. -/
@[reassoc]
theorem affineChartBranchesToFiber_fst (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    affineChartBranchesToFiber c η hc U ≫ etaleBaseChangeHom c.stalkMap U.obj =
      AlgebraicSpace.coproductDesc (fun p : affineChartBranches η U ↦
        ofOverMap (affineChartBranchToStalk c η hc U p)) := by
  apply affineChartBranches_hom_ext η U
  intro p
  rw [affineChartBranchesToFiber_ι_fst, AlgebraicSpace.coproductι_desc]

/-- The chart projection of the fixed coproduct is the coproduct of the ordinary
local-spectrum maps to the chart. -/
@[reassoc]
theorem affineChartBranchesToFiber_snd (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    (U : affineEtaleSite X) :
    affineChartBranchesToFiber c η hc U ≫ etaleBaseChangeSnd c.stalkMap U.obj =
      AlgebraicSpace.coproductDesc (fun p : affineChartBranches η U ↦
        ofOverMap (affineChartBranchChartMap η U p)) := by
  apply affineChartBranches_hom_ext η U
  intro p
  rw [affineChartBranchesToFiber_ι_snd, AlgebraicSpace.coproductι_desc]

/-- The morphism of the fixed branch coproducts induced by any affine chart arrow.
The target inverse is the unique inverse of the proved, specified decomposition.
The formula is defined on each original branch and uses the actual base-change map. -/
def affineChartBranchesMap (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    {U V : affineEtaleSite X} (f : U ⟶ V) [Finite (affineChartBranches η V)] :
    AlgebraicSpace.coproduct (fun p : affineChartBranches η U ↦
      ofOver (affineChartBranchOver η U p)) ⟶
        AlgebraicSpace.coproduct (fun p : affineChartBranches η V ↦
          ofOver (affineChartBranchOver η V p)) :=
  AlgebraicSpace.coproductDesc (fun p : affineChartBranches η U ↦
    affineChartBranchFiberMap c η hc U p ≫ etaleBaseChangeMapNat c.stalkMap f.hom ≫
      (affineChartBranchesFiberIso c η hc V).inv)

/-- The chart transition retains its specified component formula. -/
@[reassoc]
theorem affineChartBranchesMap_ι (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    {U V : affineEtaleSite X} (f : U ⟶ V) [Finite (affineChartBranches η V)]
    (p : affineChartBranches η U) :
    AlgebraicSpace.coproductι (fun q : affineChartBranches η U ↦
        ofOver (affineChartBranchOver η U q)) p ≫ affineChartBranchesMap c η hc f =
      affineChartBranchFiberMap c η hc U p ≫ etaleBaseChangeMapNat c.stalkMap f.hom ≫
        (affineChartBranchesFiberIso c η hc V).inv :=
  AlgebraicSpace.coproductι_desc _ p

/-- Naturality of the decomposition for every affine chart morphism. -/
@[reassoc]
theorem affineChartBranchesToFiber_naturality (c : OpenImmersionChart X)
    (η : codimZeroPoints X) (hc : Points.mapOfOver c.ι c.u = (η : Points X))
    {U V : affineEtaleSite X} (f : U ⟶ V) [Finite (affineChartBranches η V)] :
    affineChartBranchesMap c η hc f ≫ affineChartBranchesToFiber c η hc V =
      affineChartBranchesToFiber c η hc U ≫ etaleBaseChangeMapNat c.stalkMap f.hom := by
  apply affineChartBranches_hom_ext η U
  intro p
  rw [affineChartBranchesMap_ι_assoc, affineChartBranchesToFiber_ι_assoc]
  change _ ≫ _ ≫ (affineChartBranchesFiberIso c η hc V).inv ≫
    (affineChartBranchesFiberIso c η hc V).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

/-- Pulling the projection comparison to the actual branch coproduct identifies its
two descriptions of the marked-stalk module. -/
def affineChartBranchesFiberModuleIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (F : X.Modules)
    (U : affineEtaleSite X) :
    (Modules.pullback (affineChartBranchesToFiber c η hc U)).obj
        (affineChartStalkFiberModule c F U) ≅
      (Modules.pullback (affineChartBranchesToFiber c η hc U)).obj
        ((Modules.pullback (etaleBaseChangeSnd c.stalkMap U.obj)).obj
          ((Modules.pullback U.obj.hom).obj F)) :=
  (Modules.pullback (affineChartBranchesToFiber c η hc U)).mapIso
    (affineChartStalkFiberModuleIso c F U)

/-- The ordinary stalk-spectrum module is the restriction to the original
coproduct summand of the actual marked-fibre module. This directly consumes the
existing actual-branch comparison and the fixed inclusion equation. Its scheme/space
inverse has exactly the inherited D1 debt of `affineChartBranchPullbackIso`. -/
def affineChartBranchesFiberPullbackIso (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = (η : Points X)) (F : X.Modules)
    (hF : F.IsQuasicoherent) (U : affineEtaleSite X) [Finite (affineChartBranches η U)]
    (p : affineChartBranches η U) :
    (Scheme.Modules.pullback (affineChartBranchChartMap η U p).left).obj
        (affineMeromorphicChartModule X F U) ≅
      (Modules.restrictToScheme (affineChartBranchOver η U p)).obj
        ((Modules.pullback (AlgebraicSpace.coproductι
            (fun q : affineChartBranches η U ↦ ofOver (affineChartBranchOver η U q)) p)).obj
          ((Modules.pullback (affineChartBranchesToFiber c η hc U)).obj
            ((Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
              ((Modules.pullback c.stalkMap).obj F)))) :=
  affineChartBranchMarkedPullbackIso c η hc F hF U p ≪≫
    (Modules.restrictToScheme (affineChartBranchOver η U p)).mapIso
      (((Modules.pullbackCompIso (AlgebraicSpace.coproductι
          (fun q : affineChartBranches η U ↦ ofOver (affineChartBranchOver η U q)) p)
          (affineChartBranchesToFiber c η hc U)).app
          ((Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
            ((Modules.pullback c.stalkMap).obj F)) ≪≫
        eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj
          ((Modules.pullback (etaleBaseChangeHom c.stalkMap U.obj)).obj
            ((Modules.pullback c.stalkMap).obj F)))
          (affineChartBranchesToFiber_ι c η hc U p))).symm)

/-- The product of the ordinary module stalks on precisely the marked generic branches.
It is defined for arbitrary module sheaves; finiteness is a separate property. -/
def affineChartBranchProduct (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) : ModuleCat Γ(U.obj.left.left, ⊤) :=
  ModuleCat.of _ (∀ p : affineChartBranches η U, affineMeromorphicChartStalk X F U p.val)

/-- Actual scheme pullback sections on the stalk spectra of the marked chart branches,
with their scalars restricted to the original affine chart ring. -/
def affineChartBranchPullbackSections (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) : ModuleCat Γ(U.obj.left.left, ⊤) :=
  ModuleCat.of _ (∀ p : affineChartBranches η U,
    (ModuleCat.restrictScalars (U.obj.left.left.presheaf.germ ⊤
      (affineMeromorphicChartPoint X U p.val) trivial).hom).obj
        (Scheme.Modules.stalkPullbackSections (affineMeromorphicChartModule X F U)
          (affineMeromorphicChartPoint X U p.val)))

/-- Interpret every marked ordinary stalk as sections of its actual scheme stalk pullback.
This consumes the specified stalk-spectrum comparison, whose bijectivity is already proved.
Its definition is independent of the geometric fibre decomposition above. -/
def affineChartBranchStalkSectionsEquiv (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) :
    affineChartBranchProduct η F U ≃ₗ[Γ(U.obj.left.left, ⊤)]
      affineChartBranchPullbackSections η F U :=
  LinearEquiv.piCongrRight fun p ↦
    ((ModuleCat.restrictScalars (U.obj.left.left.presheaf.germ ⊤
      (affineMeromorphicChartPoint X U p.val) trivial).hom).mapIso
        (Scheme.Modules.stalkPullbackSectionsIso (affineMeromorphicChartModule X F U)
          (affineMeromorphicChartPoint X U p.val))).toLinearEquiv

/-- The ordinary germs of chart sections on the marked branches. -/
def affineChartBranchGerms (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) :
    Γ(affineMeromorphicChartModule X F U, ⊤) →ₗ[Γ(U.obj.left.left, ⊤)]
      affineChartBranchProduct η F U :=
  LinearMap.pi (fun p ↦ Scheme.Modules.sectionToStalk (affineMeromorphicChartModule X F U)
    ⊤ (affineMeromorphicChartPoint X U p.val) trivial)

/-- On ordinary germs the branchwise comparison is the actual pullback of the section
to each stalk spectrum, rather than a recovered global section on the original chart. -/
@[simp]
theorem affineChartBranchStalkSectionsEquiv_germ (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) (m : Γ(affineMeromorphicChartModule X F U, ⊤))
    (p : affineChartBranches η U) :
    affineChartBranchStalkSectionsEquiv η F U (affineChartBranchGerms η F U m) p =
      Scheme.Modules.sectionToStalkPullback (affineMeromorphicChartModule X F U)
        (affineMeromorphicChartPoint X U p.val) ⊤ trivial m :=
  Scheme.Modules.stalkToPullbackSections_germ (affineMeromorphicChartModule X F U)
    (affineMeromorphicChartPoint X U p.val) ⊤ trivial m

/-- Restrict the specified localization-to-ordinary-stalk map to the marked branches. -/
def affineChartMeromorphicToBranches (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) :
    affineMeromorphicSectionOverChartRing X F U →ₗ[Γ(U.obj.left.left, ⊤)]
      affineChartBranchProduct η F U :=
  LinearMap.pi (fun p ↦ (LinearMap.proj p.val).comp (chartGenericModuleStalkComparison X F U))

/-- The marked-branch map retains the ordinary numerator/denominator germ formula. -/
theorem affineChartMeromorphicToBranches_fraction (η : codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj)) :
    s.1.down • affineChartMeromorphicToBranches η F U (LocalizedModule.mk m s) =
      affineChartBranchGerms η F U ((affineMeromorphicChartSectionsLinearEquiv X F U).symm
        m.down) := by
  funext p
  exact chartGenericModuleStalkComparison_mk X F U m s p.val

/-- A chart avoiding the marked point has no ordinary generic branch above it. -/
theorem affineChartBranches_isEmpty_of_not_mem_range (η : codimZeroPoints X)
    (U : affineEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver U.obj.hom)) :
    IsEmpty (affineChartBranches η U) :=
  ⟨fun p ↦ hη ⟨affineMeromorphicChartPoint X U p.val, p.property⟩⟩

private theorem sections_subsingleton_of_isEmpty {Z : AlgebraicSpace S}
    (M : Z.Modules) (B : smallEtaleSite Z) [IsEmpty B.left.left] :
    Subsingleton (M.val.obj (op B)) := by
  haveI : Subsingleton ((structureSheaf Z).obj.obj (op B)) := by
    change Subsingleton Γ(B.left.left, ⊤)
    have h : (⊤ : B.left.left.Opens) = ⊥ := by
      ext x
      exact isEmptyElim x
    rw [h]
    infer_instance
  exact Module.subsingleton ((structureSheaf Z).obj.obj (op B)) (M.val.obj (op B))

set_option backward.isDefEq.respectTransparency false in
/-- The actual direct image of any module on a marked stalk spectrum has only the zero
section on a chart avoiding the marked codimension-zero point. -/
theorem sections_subsingleton_of_not_mem_range
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (M : (ofOver c.stalkOver).Modules)
    (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom)) :
    Subsingleton (((pushforward c.stalkMap).obj M).val.obj (op A)) := by
  let Q := (CategoryTheory.Sheaf.InternalModule.ToInternal.underlying
    (structureSheaf (ofOver c.stalkOver))).obj M
  let e : ((pushforward c.stalkMap).obj M).val.obj (op A) ≃
      ((EtaleTopos.extension (ofOver c.stalkOver)).obj Q).obj.obj
        (op ((etaleBaseChange c.stalkMap).obj A)) :=
    (CategoryTheory.Sheaf.InternalModule.ToInternal.sectionEquiv (structureSheaf X)
      ((pushforward c.stalkMap).obj M) (op A)).symm.trans
      (((sheafToPresheaf (smallEtaleTopology X) (Type u)).mapIso
        ((RingedSite.ToposHom.ModulePushforward.forgetIso
          (ringedToposHom c.stalkMap)).app M)).app (op A)).toEquiv
  refine ⟨fun x y ↦ e.injective ?_⟩
  have he : (↾fun _ : PUnit.{u+1} ↦ e x) = (↾fun _ : PUnit.{u+1} ↦ e y) := by
    apply (EtaleTopos.allChartIsLimit (ofOver c.stalkOver) Q
      ((etaleBaseChange c.stalkMap).obj A)).hom_ext
    intro q
    ext t
    let sq := etaleSquareOfArrow c.stalkMap A q
    haveI : IsEmpty q.right.unop.left.left :=
      c.isEmpty_of_stalkMap_square_of_not_mem_range η hc A hη q.right.unop sq.map sq.w
    apply (CategoryTheory.Sheaf.InternalModule.ToInternal.sectionEquiv
      (structureSheaf (ofOver c.stalkOver)) M q.right).injective
    exact (sections_subsingleton_of_isEmpty M q.right.unop).elim _ _
  exact CategoryTheory.congr_fun he PUnit.unit

/-- Universe lifting preserves the proved vanishing of actual direct-image sections. -/
theorem lifted_sections_subsingleton_of_not_mem_range
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (M : (ofOver c.stalkOver).Modules)
    (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom)) :
    Subsingleton ((liftModule ((pushforward c.stalkMap).obj M)).val.obj (op A)) := by
  letI := sections_subsingleton_of_not_mem_range c η hc M A hη
  change Subsingleton (ULift (((pushforward c.stalkMap).obj M).val.obj (op A)))
  infer_instance

/-- Every lifted stalk-pushforward section on an avoided chart equals zero. -/
theorem lifted_section_eq_zero_of_not_mem_range
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (F : X.Modules) (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom))
    (z : (liftModule ((pushforward c.stalkMap).obj
      ((Modules.pullback c.stalkMap).obj F))).val.obj (op A)) : z = 0 :=
  (lifted_sections_subsingleton_of_not_mem_range c η hc
    ((Modules.pullback c.stalkMap).obj F) A hη).elim _ _

/-- On an avoided affine chart, the empty ordinary branch product and the actual lifted
direct-image value are canonically identified by their zero sections. No one-point or
quasi-coherence hypothesis is needed for this empty-fibre comparison. -/
def affineChartComparisonOfNotMemRange (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (F : X.Modules) (U : affineEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver U.obj.hom)) :
    affineChartBranchProduct η F U ≃
      (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.obj (op U.obj) := by
  letI := affineChartBranches_isEmpty_of_not_mem_range η U hη
  haveI : Subsingleton (affineChartBranchProduct η F U) := by
    change Subsingleton (∀ p : affineChartBranches η U, affineMeromorphicChartStalk X F U p.val)
    infer_instance
  letI := lifted_sections_subsingleton_of_not_mem_range c η hc
    ((Modules.pullback c.stalkMap).obj F) U.obj hη
  exact
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

section OnePointChart

open CategoryTheory.Limits TopologicalSpace

set_option backward.isDefEq.respectTransparency false

/-- Every open neighbourhood of a point in a one-point space contains the top open. -/
theorem top_le_of_mem_of_subsingleton {T : TopCat.{u}} [Subsingleton T]
    (x : T) (V : Opens T) (hx : x ∈ V) : ⊤ ≤ V := by
  intro y _
  simpa only [Subsingleton.elim y x] using hx

/-- On a one-point space, every additive germ has a global representative. The representative
is constructed by the stalk colimit, using restriction from each neighbourhood to the top open. -/
def stalkToSectionsOfSubsingleton {T : TopCat.{u}} [Subsingleton T]
    (P : T.Presheaf AddCommGrpCat.{u}) (x : T) : P.stalk x ⟶ P.obj (op ⊤) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ P)
    { pt := P.obj (op ⊤)
      ι :=
        { app := fun V ↦ P.map
            (homOfLE (top_le_of_mem_of_subsingleton x V.unop.val V.unop.property)).op
          naturality := by
            intro V W f
            change P.map _ ≫ P.map _ = P.map _ ≫ 𝟙 _
            rw [Category.comp_id, ← P.map_comp]
            rfl } }

private theorem singleton_germ_toSections {T : TopCat.{u}} [Subsingleton T]
    (P : T.Presheaf AddCommGrpCat.{u}) (x : T) (V : Opens T) (hx : x ∈ V) :
    P.germ V x hx ≫ stalkToSectionsOfSubsingleton P x =
      P.map (homOfLE (top_le_of_mem_of_subsingleton x V hx)).op := by
  exact colimit.ι_desc _ _

private theorem singleton_topGerm_toSections {T : TopCat.{u}} [Subsingleton T]
    (P : T.Presheaf AddCommGrpCat.{u}) (x : T) :
    P.germ ⊤ x trivial ≫ stalkToSectionsOfSubsingleton P x = 𝟙 _ := by
  rw [singleton_germ_toSections]
  exact P.map_id _

private theorem singleton_toSections_topGerm {T : TopCat.{u}} [Subsingleton T]
    (P : T.Presheaf AddCommGrpCat.{u}) (x : T) :
    stalkToSectionsOfSubsingleton P x ≫ P.germ ⊤ x trivial = 𝟙 _ := by
  apply P.stalk_hom_ext
  intro V hx
  rw [← Category.assoc, singleton_germ_toSections, Category.comp_id]
  exact P.germ_res (homOfLE (top_le_of_mem_of_subsingleton x V hx)) x trivial

/-- Inverse of the ordinary germ on a one-point affine chart. Both inverse equations follow
from the explicit colimit map, without selecting a preimage from a bijectivity certificate. -/
def onePointChartStalkToSections (F : X.Modules) (U : affineEtaleSite X)
    [Subsingleton U.obj.left.left] (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    affineMeromorphicChartStalk X F U p →ₗ[Γ(U.obj.left.left, ⊤)]
      Γ(affineMeromorphicChartModule X F U, ⊤) where
  toFun := stalkToSectionsOfSubsingleton (affineMeromorphicChartModule X F U).presheaf
    (affineMeromorphicChartPoint X U p)
  map_add' := (stalkToSectionsOfSubsingleton (affineMeromorphicChartModule X F U).presheaf
    (affineMeromorphicChartPoint X U p)).hom.map_add
  map_smul' := by
    intro r z
    let M := affineMeromorphicChartModule X F U
    let x := affineMeromorphicChartPoint X U p
    let g := Scheme.Modules.sectionToStalk M ⊤ x trivial
    have hleft (m : Γ(M, ⊤)) : stalkToSectionsOfSubsingleton M.presheaf x (g m) = m :=
      ConcreteCategory.congr_hom (singleton_topGerm_toSections M.presheaf x) m
    have hright (n : affineMeromorphicChartStalk X F U p) :
        g (stalkToSectionsOfSubsingleton M.presheaf x n) = n :=
      ConcreteCategory.congr_hom (singleton_toSections_topGerm M.presheaf x) n
    apply (Function.LeftInverse.injective hleft)
    rw [hright, g.map_smul, hright]
    rfl

@[simp]
theorem onePointChartStalkToSections_germ (F : X.Modules) (U : affineEtaleSite X)
    [Subsingleton U.obj.left.left] (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    onePointChartStalkToSections F U p
      ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
        (affineMeromorphicChartPoint X U p) trivial m) = m :=
  ConcreteCategory.congr_hom
    (singleton_topGerm_toSections (affineMeromorphicChartModule X F U).presheaf
      (affineMeromorphicChartPoint X U p)) m

@[simp]
theorem germ_onePointChartStalkToSections (F : X.Modules) (U : affineEtaleSite X)
    [Subsingleton U.obj.left.left] (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (z : affineMeromorphicChartStalk X F U p) :
    (affineMeromorphicChartModule X F U).presheaf.germ ⊤
      (affineMeromorphicChartPoint X U p) trivial (onePointChartStalkToSections F U p z) = z :=
  ConcreteCategory.congr_hom
    (singleton_toSections_topGerm (affineMeromorphicChartModule X F U).presheaf
      (affineMeromorphicChartPoint X U p)) z

/-- Ordinary stalk to the value of the actual lifted marked-stalk direct image, for an affine
étale chart with one underlying point. The input is first read as its unique global section
by the explicit stalk colimit, then pulled back and pushed forward by the specified unit.
The general affine chart comparison requires a separate decomposition over the fibre. -/
def onePointChartComparison (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    affineMeromorphicChartStalk X F U p →
      (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.obj (op U.obj) :=
  fun z ↦ ULift.up
    (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op U.obj)
      (affineMeromorphicChartSectionsLinearEquiv X F U
        (onePointChartStalkToSections F U p z)))

/-- On ordinary section germs, the one-point comparison is exactly the specified unit on
sections, with only the universe lift added. -/
@[simp]
theorem onePointChartComparison_germ (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    onePointChartComparison c F U p
        ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) =
      ULift.up (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op U.obj)
        (affineMeromorphicChartSectionsLinearEquiv X F U m)) := by
  unfold onePointChartComparison
  rw [onePointChartStalkToSections_germ]

/-- Scalar compatibility uses the actual lifted chart coefficient ring. -/
theorem onePointChartComparison_smul (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) (r : Γ(U.obj.left.left, ⊤))
    (z : affineMeromorphicChartStalk X F U p) :
    onePointChartComparison c F U p (r • z) =
      (ULift.up r : (commStructureSheafLift X).obj.obj (op U.obj)) •
        onePointChartComparison c F U p z := by
  change ULift.up
      (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op U.obj)
        (affineMeromorphicChartSectionsLinearEquiv X F U
          (onePointChartStalkToSections F U p (r • z)))) = _
  rw [(onePointChartStalkToSections F U p).map_smul,
    (affineMeromorphicChartSectionsLinearEquiv X F U).map_smul]
  rw [((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op U.obj) |>.hom.map_smul]
  rfl

/-- The one-point comparison preserves addition. -/
theorem onePointChartComparison_add (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (z w : affineMeromorphicChartStalk X F U p) :
    onePointChartComparison c F U p (z + w) =
      onePointChartComparison c F U p z + onePointChartComparison c F U p w := by
  unfold onePointChartComparison
  rw [(onePointChartStalkToSections F U p).map_add,
    (affineMeromorphicChartSectionsLinearEquiv X F U).map_add, map_add]
  rfl

/-- The comparison of a localized meromorphic fraction satisfies the original numerator and
 denominator equation in the actual direct-image value. -/
theorem onePointChartComparison_fraction (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj)) :
    s.1 • onePointChartComparison c F U p
        (chartGenericModuleStalkComparison X F U (LocalizedModule.mk m s) p) =
      ULift.up (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app
        (op U.obj) m.down) := by
  change (ULift.up s.1.down : (commStructureSheafLift X).obj.obj (op U.obj)) •
    onePointChartComparison c F U p
      (chartGenericModuleStalkComparison X F U (LocalizedModule.mk m s) p) = _
  rw [← onePointChartComparison_smul, chartGenericModuleStalkComparison_mk,
    onePointChartComparison_germ, LinearEquiv.apply_symm_apply]

set_option maxRecDepth 2048 in
/-- Restriction of actual direct-image values commutes with the one-point comparison on
ordinary section germs, including the original universe lift. -/
theorem onePointChartComparison_restrict_germ (c : OpenImmersionChart X) (F : X.Modules)
    {V U : affineEtaleSite X} [Subsingleton U.obj.left.left] [Subsingleton V.obj.left.left]
    (f : V ⟶ U) (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.map f.hom.op
      (onePointChartComparison c F U p
        ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m)) =
      onePointChartComparison c F V q
        ((affineMeromorphicChartModule X F V).presheaf.germ ⊤
          (affineMeromorphicChartPoint X V q) trivial
          (affineMeromorphicChartSectionMap X F f m)) := by
  rw [onePointChartComparison_germ, onePointChartComparison_germ]
  change ULift.up
      ((((pushforward c.stalkMap).obj ((Modules.pullback c.stalkMap).obj F)).val.map f.hom.op)
        (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op U.obj)
          (affineMeromorphicChartSectionsLinearEquiv X F U m))) =
    ULift.up (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app (op V.obj)
      (affineMeromorphicChartSectionsLinearEquiv X F V
        ((affineMeromorphicChartSectionsLinearEquiv X F V).symm
          (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F U m)))))
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg ULift.up
    (PresheafOfModules.naturality_apply
      ((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val f.hom.op
      (affineMeromorphicChartSectionsLinearEquiv X F U m)).symm

/-- The one-point comparison commutes with the actual ordinary chart-stalk map.
The source prime is the one below the target prime. -/
theorem onePointChartComparison_restrict (c : OpenImmersionChart X) (F : X.Modules)
    [F.IsQuasicoherent] {V U : affineEtaleSite X}
    [Subsingleton U.obj.left.left] [Subsingleton V.obj.left.left]
    (f : V ⟶ U) (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : affineMeromorphicChartStalk X F U p) :
    (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.map f.hom.op
      (onePointChartComparison c F U p z) =
      onePointChartComparison c F V q (affineMeromorphicChartStalkMap X F f p q hpq z) := by
  let m := onePointChartStalkToSections F U p z
  have hz : z = (affineMeromorphicChartModule X F U).presheaf.germ ⊤
      (affineMeromorphicChartPoint X U p) trivial m :=
    (germ_onePointChartStalkToSections F U p z).symm
  rw [hz, affineMeromorphicChartStalkMap_germ]
  exact onePointChartComparison_restrict_germ c F f p q m

/-- The one-point comparison also vanishes on charts avoiding the marked point. -/
theorem onePointChartComparison_eq_zero_of_not_mem_range
    (c : OpenImmersionChart X) (η : codimZeroPoints X)
    (hc : Points.mapOfOver c.ι c.u = η) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver U.obj.hom))
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) (z : affineMeromorphicChartStalk X F U p) :
    onePointChartComparison c F U p z = 0 :=
  lifted_section_eq_zero_of_not_mem_range c η hc F U.obj hη _

/-- The localized meromorphic-section comparison on a one-point affine chart. The forward
map uses the actual localization-to-ordinary-stalk map before the direct-image comparison. -/
def onePointChartMeromorphicComparison (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    affineMeromorphicSectionOverChartRing X F U →
      (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.obj (op U.obj) :=
  fun z ↦ onePointChartComparison c F U p (chartGenericModuleStalkComparison X F U z p)

/-- The localized comparison has the same numerator/denominator formula. -/
theorem onePointChartMeromorphicComparison_fraction (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj)) :
    s.1 • onePointChartMeromorphicComparison c F U p (LocalizedModule.mk m s) =
      ULift.up (((pullbackPushforwardAdjunction c.stalkMap).unit.app F).val.app
        (op U.obj) m.down) :=
  onePointChartComparison_fraction c F U p m s

/-- Scalar compatibility of the actual localized comparison, over the original chart ring. -/
theorem onePointChartMeromorphicComparison_smul (c : OpenImmersionChart X) (F : X.Modules)
    (U : affineEtaleSite X) [Subsingleton U.obj.left.left]
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) (r : Γ(U.obj.left.left, ⊤))
    (z : affineMeromorphicSectionOverChartRing X F U) :
    onePointChartMeromorphicComparison c F U p (r • z) =
      (ULift.up r : (commStructureSheafLift X).obj.obj (op U.obj)) •
        onePointChartMeromorphicComparison c F U p z := by
  unfold onePointChartMeromorphicComparison
  have h := congrFun ((chartGenericModuleStalkComparison X F U).map_smul r z) p
  change chartGenericModuleStalkComparison X F U (r • z) p =
    r • chartGenericModuleStalkComparison X F U z p at h
  rw [h, onePointChartComparison_smul]

/-- Restriction naturality of localized meromorphic sections on one-point affine charts. -/
theorem onePointChartMeromorphicComparison_restrict
    (c : OpenImmersionChart X) (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} [Subsingleton U.obj.left.left] [Subsingleton V.obj.left.left]
    (f : V ⟶ U) (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : meromorphicSectionObj X F (op U.obj)) :
    (liftModule ((pushforward c.stalkMap).obj
        ((Modules.pullback c.stalkMap).obj F))).val.map f.hom.op
      (onePointChartMeromorphicComparison c F U p z) =
      onePointChartMeromorphicComparison c F V q
        (meromorphicSectionRestrict X F f.hom.op z) := by
  unfold onePointChartMeromorphicComparison
  rw [chartGenericModuleStalkComparison_naturality X F f p q hpq z]
  exact onePointChartComparison_restrict c F f p q hpq _

end OnePointChart

end AlgebraicGeometry.AlgebraicSpace.StalkPushforwardComparison
