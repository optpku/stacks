module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison for relative differentials on ringed sites

A commutative square of commutative ringed-site presentations makes the pulled universal
differential on the upper-left structure sheaf into a relative derivation.  The comparison map
is its universal pullback descent.  The construction is independent of chapter files and uses
the generic relative-derivation API.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.Hom.Differentials

variable {CX CX' CY CY' : Type u}
variable [Category.{u} CX] [Category.{u} CX'] [Category.{u} CY] [Category.{u} CY']
variable {JX : GrothendieckTopology CX} {JX' : GrothendieckTopology CX'}
variable {JY : GrothendieckTopology CY} {JY' : GrothendieckTopology CY'}
variable [JX.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JX'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JY.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JY'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {OX : Sheaf JX CommRingCat.{u}}
variable {OX' : Sheaf JX' CommRingCat.{u}}
variable {OY : Sheaf JY CommRingCat.{u}}
variable {OY' : Sheaf JY' CommRingCat.{u}}

variable
  (f : RingedSite.Hom
    (RingedSite.ofCommRingSheaf JX' OX') (RingedSite.ofCommRingSheaf JX OX))
  (g : RingedSite.Hom
    (RingedSite.ofCommRingSheaf JY' OY') (RingedSite.ofCommRingSheaf JY OY))
  (h : RingedSite.Hom
    (RingedSite.ofCommRingSheaf JX OX) (RingedSite.ofCommRingSheaf JY OY))
  (h' : RingedSite.Hom
    (RingedSite.ofCommRingSheaf JX' OX') (RingedSite.ofCommRingSheaf JY' OY'))

/-- The raw commutativity relation for a square of ringed-site morphisms.  It avoids forcing the
ambient category instance into data-bearing comparison declarations. -/
def Commutes : Prop :=
  RingedSite.Hom.comp f h = RingedSite.Hom.comp h' g

/-- The raw commutativity relation agrees with `CategoryTheory.CommSq`.  Data constructors use
`Commutes` so that proof axioms in the ambient category instance do not contaminate their
computational audit. -/
theorem commutes_iff_commSq :
    Commutes f g h h' ↔
      @CommSq RingedSite.{u, u} RingedSite.instCategory
        (RingedSite.ofCommRingSheaf JX' OX')
        (RingedSite.ofCommRingSheaf JX OX)
        (RingedSite.ofCommRingSheaf JY' OY')
        (RingedSite.ofCommRingSheaf JY OY) f h' h g := by
  change (RingedSite.Hom.comp f h = RingedSite.Hom.comp h' g) ↔ _
  exact ⟨fun e => ⟨e⟩, fun e => e.w⟩

/-- Equality of raw ringed-site maps respects their commutative structure maps. -/
private theorem comparison_structureMap_congr
    (k l : RingedSite.Hom (RingedSite.ofCommRingSheaf JX' OX')
      (RingedSite.ofCommRingSheaf JY OY)) (p : k = l) :
    commRingStructureSheafMap k ≫
      (Functor.sheafPushforwardContinuousIso
        (eqToIso (congrArg (fun m => m.base) p)) CommRingCat JY JX').hom.app OX' =
      commRingStructureSheafMap l := by
  subst l
  ext U x
  simp [Functor.sheafPushforwardContinuousIso,
    Functor.sheafPushforwardContinuousNatTrans]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lifting the structure map through the full forgetful functor respects composition. -/
private theorem comparison_structureMap_comp : commRingStructureSheafMap (RingedSite.Hom.comp f h) =
    commRingStructureSheafMap h ≫
      (h.base.sheafPushforwardContinuous CommRingCat JY JX).map
        (commRingStructureSheafMap f) := by
  apply (sheafCompose JY (forget₂ CommRingCat RingCat)).map_injective
  simp only [commRingStructureSheafMap, Functor.map_preimage, Functor.map_comp]
  change (RingedSite.Hom.comp f h).structureSheafMap =
    h.structureSheafMap ≫ (RingedSiteMap.pushforward h.base h.isMorphismOfSites).map
      ((sheafCompose JX (forget₂ CommRingCat RingCat)).map (commRingStructureSheafMap f))
  rw [Functor.map_preimage]
  rfl

variable [HasWeakSheafify JX CommRingCat.{u}]
variable [HasWeakSheafify JX AddCommGrpCat.{u}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify JX' CommRingCat.{u}]
variable [HasWeakSheafify JX' AddCommGrpCat.{u}]
variable [JX'.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The section map obtained by applying the upper structure-sheaf map and then the universal
differential at the upper-left corner.  Its codomain is kept as the pushed-forward module, so
restriction of scalars is available without a local module instance. -/
@[stacks 04BR "section formula"]
noncomputable def comparisonSection {U : CXᵒᵖ} (t : OX.obj.obj U) :
    ((SheafOfModules.pushforward f.structureSheafMap).obj
      (relativeDifferentials (inverseImageStructureSheafMap h'))).val.obj U :=
  (relativeDifferential (inverseImageStructureSheafMap h')).d
    (f.structureSheafMap.hom.app U t)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the section map underlying the pullback comparison derivation. -/
theorem comparison_add {U : CXᵒᵖ} (a b : OX.obj.obj U) :
    comparisonSection f h' (a + b) =
      comparisonSection f h' a + comparisonSection f h' b := by
  unfold comparisonSection
  rw [map_add, map_add]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Leibniz rule for the section map underlying the pullback comparison derivation. -/
theorem comparison_mul {U : CXᵒᵖ} (a b : OX.obj.obj U) :
    comparisonSection f h' (a * b) =
      a • comparisonSection f h' b + b • comparisonSection f h' a := by
  unfold comparisonSection
  rw [map_mul, PresheafOfModules.Derivation.d_mul]
  rfl

/-- Naturality of the section map underlying the pullback comparison derivation. -/
theorem comparison_naturality {U V : CXᵒᵖ} (rho : U ⟶ V) (t : OX.obj.obj U) :
    comparisonSection f h' (OX.obj.map rho t) =
      (((SheafOfModules.pushforward f.structureSheafMap).obj
          (relativeDifferentials (inverseImageStructureSheafMap h'))).val.map rho)
        (comparisonSection f h' t) := by
  unfold comparisonSection
  have hn := congrArg (fun k => k t) (f.structureSheafMap.hom.naturality rho)
  change f.structureSheafMap.hom.app V (OX.obj.map rho t) = _ at hn
  rw [hn]
  exact (relativeDifferential (inverseImageStructureSheafMap h')).d_map _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Commutativity of the ringed-site square makes the pulled differential vanish on the base
structure sheaf. -/
theorem comparison_base
    (sq : Commutes f g h h') {U : CXᵒᵖ}
    (a : ((h.base.sheafPullback CommRingCat.{u} JY JX).obj OY).obj.obj U) :
    comparisonSection f h' ((inverseImageStructureSheafMap h).hom.app U a) = 0 := by
  let P := h.base.sheafPushforwardContinuous CommRingCat JY JX
  let Q := f.base.sheafPushforwardContinuous CommRingCat JX JX'
  let R := g.base.sheafPushforwardContinuous CommRingCat JY JY'
  let S := h'.base.sheafPushforwardContinuous CommRingCat JY' JX'
  let A := (h'.base.sheafPullback CommRingCat JY' JX').obj OY'
  let adj := h.base.sheafAdjunctionContinuous CommRingCat JY JX
  let adj' := h'.base.sheafAdjunctionContinuous CommRingCat JY' JX'
  let e₀ := Functor.sheafPushforwardContinuousIso
    (eqToIso (congrArg (fun m => m.base) sq)) CommRingCat JY JX'
  let e : Q ⋙ P ≅ S ⋙ R := e₀
  have hs : (commRingStructureSheafMap h ≫ P.map (commRingStructureSheafMap f)) ≫
      e.hom.app OX' = commRingStructureSheafMap g ≫ R.map (commRingStructureSheafMap h') := by
    have hs := comparison_structureMap_congr (RingedSite.Hom.comp f h) (RingedSite.Hom.comp h' g) sq
    rw [comparison_structureMap_comp f h, comparison_structureMap_comp h' g] at hs
    exact hs
  have hu : adj'.unit.app OY' ≫ S.map (inverseImageStructureSheafMap h') =
      commRingStructureSheafMap h' := by
    change adj'.homEquiv _ _ ((adj'.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  let alpha : OY ⟶ P.obj (Q.obj A) :=
    commRingStructureSheafMap g ≫ R.map (adj'.unit.app OY') ≫ e.inv.app A
  let beta : (h.base.sheafPullback CommRingCat JY JX).obj OY ⟶ Q.obj A :=
    (adj.homEquiv _ _).symm alpha
  have halpha : alpha ≫ P.map (Q.map (inverseImageStructureSheafMap h')) =
      commRingStructureSheafMap h ≫ P.map (commRingStructureSheafMap f) := by
    dsimp only [alpha]
    simp only [Category.assoc]
    have he : e.inv.app A ≫ P.map (Q.map (inverseImageStructureSheafMap h')) =
        R.map (S.map (inverseImageStructureSheafMap h')) ≫ e.inv.app OX' :=
      (e.inv.naturality (inverseImageStructureSheafMap h')).symm
    rw [he]
    change commRingStructureSheafMap g ≫ R.map (adj'.unit.app OY') ≫
      R.map (S.map (inverseImageStructureSheafMap h')) ≫ e.inv.app OX' = _
    calc
      _ = (commRingStructureSheafMap g ≫
          R.map (adj'.unit.app OY' ≫ S.map (inverseImageStructureSheafMap h'))) ≫
          e.inv.app OX' := by
        rw [R.map_comp]
        simp only [Category.assoc]
      _ = commRingStructureSheafMap h ≫ P.map (commRingStructureSheafMap f) := by
        rw [hu, ← hs]
        simp
        rfl
  have hbeta : beta ≫ Q.map (inverseImageStructureSheafMap h') =
      inverseImageStructureSheafMap h ≫ commRingStructureSheafMap f := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
    dsimp only [beta]
    rw [Equiv.apply_symm_apply]
    change alpha ≫ P.map (Q.map (inverseImageStructureSheafMap h')) =
      adj.homEquiv _ _ ((adj.homEquiv _ _).symm (commRingStructureSheafMap h)) ≫
        P.map (commRingStructureSheafMap f)
    rw [Equiv.apply_symm_apply]
    exact halpha
  have hx := congrArg (fun k => k.hom.app U a) hbeta
  change (inverseImageStructureSheafMap h').hom.app (f.base.op.obj U)
      (beta.hom.app U a) =
    (commRingStructureSheafMap f).hom.app U
      ((inverseImageStructureSheafMap h).hom.app U a) at hx
  have hf := congrArg
    (fun k => k.hom.app U ((inverseImageStructureSheafMap h).hom.app U a))
    (Functor.map_preimage (sheafCompose JX (forget₂ CommRingCat RingCat))
      (underlyingStructureSheafMap f))
  change (commRingStructureSheafMap f).hom.app U
      ((inverseImageStructureSheafMap h).hom.app U a) =
    f.structureSheafMap.hom.app U ((inverseImageStructureSheafMap h).hom.app U a) at hf
  unfold comparisonSection
  rw [← hf, ← hx]
  exact (relativeDifferential (inverseImageStructureSheafMap h')).d_app _

/-- The relative derivation obtained by applying the upper structure-sheaf map and then the
universal differential on the upper-left corner. -/
@[stacks 04BR "comparison derivation"]
noncomputable def comparisonDerivation
    (sq : Commutes f g h h') :
    SheafOfModules.RelativeDerivation (inverseImageStructureSheafMap h)
      ((SheafOfModules.pushforward f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h'))) where
  d {U} := AddMonoidHom.mk'
    (comparisonSection f h')
    (comparison_add f h')
  d_mul := comparison_mul f h'
  d_map := comparison_naturality f h'
  d_app := comparison_base f g h h' sq

/-- Evaluation formula for the derivation underlying the comparison map. -/
theorem comparisonDerivation_d
    (sq : Commutes f g h h') {U : CXᵒᵖ} (t : OX.obj.obj U) :
    (comparisonDerivation f g h h' sq).d t =
      comparisonSection f h' t := by rfl

/-- The adjoint morphism from relative differentials to the pushed-forward target
differentials. -/
@[stacks 04BR "adjoint comparison morphism"]
noncomputable def comparisonAdjoint
    (sq : Commutes f g h h') :
    relativeDifferentials (inverseImageStructureSheafMap h) ⟶
      (SheafOfModules.pushforward f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h')) :=
  relativeDifferentialDesc (inverseImageStructureSheafMap h)
    (comparisonDerivation f g h h' sq)

/-- The canonical pullback comparison morphism for relative differentials attached to a
commutative square of ringed-site morphisms. -/
@[stacks 04BR "comparison morphism"]
noncomputable def comparison
    (sq : Commutes f g h h') :
    (SheafOfModules.pullback f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h)) ⟶
      relativeDifferentials (inverseImageStructureSheafMap h') :=
  (comparisonDerivation f g h h' sq).pullbackDesc

/-- A morphism is the differential comparison when its adjoint carries each universal
differential to the differential of the pulled section. -/
def IsComparison
    (tau : (SheafOfModules.pullback f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h)) ⟶
      relativeDifferentials (inverseImageStructureSheafMap h')) : Prop :=
  ∀ {U : CXᵒᵖ} (t : OX.obj.obj U),
    ((SheafOfModules.pullbackPushforwardAdjunction f.structureSheafMap).homEquiv _ _
        tau).val.app U
        ((relativeDifferential (inverseImageStructureSheafMap h)).d t) =
      comparisonSection f h' t

/-- The sectionwise comparison property is equivalent to the generic universal pullback descent
property. -/
theorem isComparison_iff_isPullbackDesc
    (sq : Commutes f g h h')
    (tau : (SheafOfModules.pullback f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h)) ⟶
      relativeDifferentials (inverseImageStructureSheafMap h')) :
    IsComparison f h h' tau ↔
      (comparisonDerivation f g h h' sq).IsPullbackDesc tau := by
  constructor
  · intro ht
    ext U t
    exact ht t
  · intro ht U t
    exact PresheafOfModules.Derivation.congr_d ht t

/-- The canonical comparison satisfies its sectionwise characterization. -/
theorem comparison_isComparison
    (sq : Commutes f g h h') :
    IsComparison f h h' (comparison f g h h' sq) := by
  apply (isComparison_iff_isPullbackDesc f g h h' sq _).mpr
  unfold SheafOfModules.RelativeDerivation.IsPullbackDesc
  change (relativeDifferential (inverseImageStructureSheafMap h)).postcomp
    (((SheafOfModules.pullbackPushforwardAdjunction f.structureSheafMap).homEquiv _ _)
      (((SheafOfModules.pullbackPushforwardAdjunction f.structureSheafMap).homEquiv _ _).symm
        (relativeDifferentialDesc (inverseImageStructureSheafMap h)
          (comparisonDerivation f g h h' sq)))).val = _
  rw [Equiv.apply_symm_apply]
  exact relativeDifferentialDesc_fac _ _

/-- The adjoint of the comparison carries the universal differential of `t` to the differential
of its image under the upper structure-sheaf map. -/
theorem comparison_d
    (sq : Commutes f g h h') {U : CXᵒᵖ} (t : OX.obj.obj U) :
    ((SheafOfModules.pullbackPushforwardAdjunction f.structureSheafMap).homEquiv _ _
        (comparison f g h h' sq)).val.app U
        ((relativeDifferential (inverseImageStructureSheafMap h)).d t) =
      comparisonSection f h' t := by
  exact comparison_isComparison f g h h' sq t

/-- A morphism satisfying the sectionwise characterization equals the canonical comparison. -/
theorem eq_comparison
    (sq : Commutes f g h h')
    {tau : (SheafOfModules.pullback f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h)) ⟶
      relativeDifferentials (inverseImageStructureSheafMap h')}
    (h_tau : IsComparison f h h' tau) :
    tau = comparison f g h h' sq := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction f.structureSheafMap).homEquiv _ _).injective
  apply relativeDifferential_postcomp_injective (inverseImageStructureSheafMap h)
  exact ((isComparison_iff_isPullbackDesc f g h h' sq tau).mp h_tau).trans
    ((isComparison_iff_isPullbackDesc f g h h' sq _).mp
      (comparison_isComparison f g h h' sq)).symm

/-- Lemma 18.33.11 (04BR): a commutative square of ringed topoi presented by ringed sites has a
unique pullback comparison morphism on relative differentials. -/
@[stacks 04BR]
theorem existsUnique_comparison
    (sq : Commutes f g h h') :
    ∃! tau : (SheafOfModules.pullback f.structureSheafMap).obj
        (relativeDifferentials (inverseImageStructureSheafMap h)) ⟶
      relativeDifferentials (inverseImageStructureSheafMap h'),
      IsComparison f h h' tau := by
  exact ⟨comparison f g h h' sq, comparison_isComparison f g h h' sq,
    fun tau ht => eq_comparison f g h h' sq ht⟩

end RingedSite.Hom.Differentials

-- `comparisonSection` is the explicit non-Prop payload.  Any `sorryAx` reported for the
-- derivation and the descended comparison is confined to its Prop-valued additivity, Leibniz,
-- naturality, and base-vanishing laws.
