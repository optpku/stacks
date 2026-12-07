module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.Charts
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalTwist
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Tactic
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.AffineExplicit
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal

/-!
# Integral numerators of local pole forms

On the actual polynomial charts of `Charts`, construct the cleared numerator
on every exterior basis element.  The power used to clear denominators is
`n - 1`, independently of exterior degree.  This file treats differentials
relative to the coefficient ring. Explicit affine Kähler isomorphisms identify
the target with the actual ambient forms pulled back to the chart; the
exceptional line bundle trivialization remains separate.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter.LocalForms

open CategoryTheory
open Charts

variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin n)

abbrev Index := Option {j : Fin n // j ≠ i}
local instance indexOrder : LinearOrder (Index n i) :=
  inferInstanceAs (LinearOrder (WithBot {j : Fin n // j ≠ i}))

abbrev ChartOmega := KaehlerDifferential R (Model R n i)
abbrev AmbientModule := Fin n → Model R n i

/-- The numerator of `dyᵢ` or `dtⱼ = (dyⱼ - tⱼ dyᵢ)/yᵢ`. -/
def numerator : Index n i → AmbientModule R n i
  | none => Pi.single i 1
  | some j => Pi.single j.1 1 - ratio R n i j.1 • Pi.single i 1

@[simp] theorem numerator_parameter :
    numerator R n i none = Pi.single i 1 := rfl

@[simp] theorem numerator_ratio (j : {j : Fin n // j ≠ i}) :
    numerator R n i (some j) =
      Pi.single j.1 1 - ratio R n i j.1 • Pi.single i 1 := rfl

/-- Count ratio differentials, rather than all differentials in a wedge. -/
def ratioCount (s : Finset (Index n i)) : ℕ :=
  (s.filter fun v => v ≠ none).card

/-- Every exterior basis wedge has at most `n-1` ratio factors, including
in top degree.  No upper bound on its exterior degree is assumed. -/
theorem ratioCount_le (s : Finset (Index n i)) :
    ratioCount n i s ≤ n - 1 := by
  have h : s.filter (fun v => v ≠ none) ⊆
      (Finset.univ : Finset (Index n i)).erase none := by
    intro v hv
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using
      (Finset.mem_filter.mp hv).2
  have hc := Finset.card_le_card h
  have hi : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    simpa using Fintype.card_subtype_compl (fun j : Fin n => j = i)
  simpa [ratioCount, Finset.card_erase_of_mem, Fintype.card_option, hi] using hc

/-- The actual basis of ring Kähler differentials, not an assumed free model. -/
def chartBasis : Module.Basis (Index n i) (Model R n i) (ChartOmega R n i) :=
  KaehlerDifferential.mvPolynomialBasis R (Index n i)

/-- Integral value on an exterior basis vector.  There is no division and no
choice of a preimage: the unused portion of the uniform pole bound is a
nonnegative exponent. -/
def clearedBasisValue (a : ℕ) (s : Set.powersetCard (Index n i) a) :
    ⋀[Model R n i]^a (AmbientModule R n i) :=
  parameter R n i ^ (n - 1 - ratioCount n i s.val) •
    exteriorPower.ιMulti (Model R n i) a
      (fun k => numerator R n i (Set.powersetCard.ofFinEmbEquiv.symm s k))

/-- The integral map on every exterior degree, specified on the genuine
Kähler exterior basis.  Empty bases also handle degrees greater than `n`. -/
def clearedFormsMap (a : ℕ) :
    (⋀[Model R n i]^a (ChartOmega R n i)) →ₗ[Model R n i]
      ⋀[Model R n i]^a (AmbientModule R n i) :=
  ((chartBasis R n i).exteriorPower a).constr (Model R n i)
    (clearedBasisValue R n i a)

/-- Public computation on every coordinate wedge. -/
@[simp] theorem clearedFormsMap_basis (a : ℕ)
    (s : Set.powersetCard (Index n i) a) :
    clearedFormsMap R n i a ((chartBasis R n i).exteriorPower a s) =
      clearedBasisValue R n i a s := by
  exact Module.Basis.constr_basis _ _ _ _

/-- Multiplying the numerator by its denominator recovers the *same*
uniform power, even when `a = n`. -/
theorem clearing_exponent (s : Finset (Index n i)) :
    (n - 1 - ratioCount n i s) + ratioCount n i s = n - 1 :=
  Nat.sub_add_cancel (ratioCount_le n i s)

/-- There are no ratio poles in codimension one. -/
@[simp] theorem ratioCount_one (i : Fin 1) (s : Finset (Index 1 i)) :
    ratioCount 1 i s = 0 := by
  have h := ratioCount_le 1 i s
  omega

/-- Above the chart dimension the exterior module has an empty basis,
so the constructed map is zero over every coefficient ring. -/
theorem clearedFormsMap_eq_zero_of_lt (a : ℕ) (ha : n < a) :
    clearedFormsMap R n i a = 0 := by
  apply ((chartBasis R n i).exteriorPower a).ext
  intro s
  have hs : a ≤ Fintype.card (Index n i) := by
    have hsa : s.val.card = a := s.prop
    simpa only [hsa] using Finset.card_le_univ s.val
  have hi : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    simpa using Fintype.card_subtype_compl (fun j : Fin n => j = i)
  have hc : Fintype.card (Index n i) = n := by
    simp only [Index, Fintype.card_option, hi]
    have := i.isLt
    omega
  omega

open scoped AlgebraicGeometry

/-- The relative structure map of the ambient polynomial affine space. -/
abbrev ambientStructure : ambient R n ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Base R n)))

/-- The relative structure map of the polynomial chart. -/
abbrev chartStructure : Spec (.of (Model R n i)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Model R n i)))

set_option backward.isDefEq.respectTransparency false in
/-- The actual chart lies over the coefficient scheme. -/
theorem chart_over_base (π : Blowup (ambient R n) (center R n)) :
    chartι R n π i ≫ (π.hom ≫ ambientStructure R n) = chartStructure R n i := by
  rw [← Category.assoc, chartι_over]
  dsimp only [ambientStructure, chartStructure]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  simp [baseMap]

/-- Sheafification of the explicit integral map.  Its target is the trivial
coordinate module, before identifying it with the exceptional-twisted pullback. -/
def clearedTildeMap (a : ℕ) :
    (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (ChartOmega R n i))) ⟶
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (AmbientModule R n i))) :=
  (tilde.functor (.of (Model R n i))).map
    (ModuleCat.ofHom (clearedFormsMap R n i a))

section PolynomialOmega

variable (σ : Type)

/-- The native universal differential as a derivation of the coefficient
ring homomorphism, keeping the two algebra instances separate. -/
def polynomialNativeDerivation :
    (ModuleCat.of (MvPolynomial σ R) (KaehlerDifferential R (MvPolynomial σ R))).Derivation
      (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) :=
  ModuleCat.Derivation.mk
    (fun p => KaehlerDifferential.D R (MvPolynomial σ R) p)
    (by intro p q; exact map_add _ p q)
    (by intro p q; exact (KaehlerDifferential.D R (MvPolynomial σ R)).leibniz p q)
    (by intro r; exact (KaehlerDifferential.D R (MvPolynomial σ R)).map_algebraMap r)

/-- The canonical map from bundled ring differentials to the native algebra
Kähler module.  These modules use different algebra instances and are not
definitionally equal; the universal derivation supplies the actual map. -/
def polynomialKahlerHom :
    CommRingCat.KaehlerDifferential
      (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) ⟶
    ModuleCat.of (MvPolynomial σ R) (KaehlerDifferential R (MvPolynomial σ R)) :=
  (polynomialNativeDerivation R σ).desc

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem polynomialKahlerHom_d (p : MvPolynomial σ R) :
    polynomialKahlerHom R σ (CommRingCat.KaehlerDifferential.d p) =
      KaehlerDifferential.D R (MvPolynomial σ R) p := by
  exact ModuleCat.Derivation.desc_d (polynomialNativeDerivation R σ) p

set_option backward.isDefEq.respectTransparency false in
/-- Explicit inverse to the bundled/native Kähler comparison: each polynomial
coordinate differential is sent to the same universal differential. -/
def polynomialKahlerInverse :
    ModuleCat.of (MvPolynomial σ R) (KaehlerDifferential R (MvPolynomial σ R)) ⟶
      CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) :=
  ModuleCat.ofHom ((KaehlerDifferential.mvPolynomialBasis R σ).constr (MvPolynomial σ R)
    (fun v => CommRingCat.KaehlerDifferential.d (MvPolynomial.X v)))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem polynomialKahlerInverse_basis (v : σ) :
    polynomialKahlerInverse R σ (KaehlerDifferential.mvPolynomialBasis R σ v) =
      CommRingCat.KaehlerDifferential.d (MvPolynomial.X v) := by
  exact Module.Basis.constr_basis _ _ _ _

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem polynomialKahlerInverse_d (p : MvPolynomial σ R) :
    polynomialKahlerInverse R σ (KaehlerDifferential.D R (MvPolynomial σ R) p) =
      CommRingCat.KaehlerDifferential.d p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      rw [MvPolynomial.derivation_C, map_zero]
      exact (ModuleCat.Derivation.d_map
        (CommRingCat.KaehlerDifferential.D
          (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R)))) r).symm
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      exact (ModuleCat.Derivation.d_add
        (CommRingCat.KaehlerDifferential.D
          (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R)))) p q).symm
  | mul_X p v hp =>
      rw [(KaehlerDifferential.D R (MvPolynomial σ R)).leibniz, map_add,
        map_smul, map_smul, hp,
        ← KaehlerDifferential.mvPolynomialBasis_apply R σ v]
      rw [polynomialKahlerInverse_basis]
      exact (ModuleCat.Derivation.d_mul
        (CommRingCat.KaehlerDifferential.D
          (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R)))) p (MvPolynomial.X v)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The affine Kähler identification has two specified maps; neither is selected
from an existence or invertibility proposition. -/
def polynomialModelOmegaIso :
    CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) ≅
      ModuleCat.of (MvPolynomial σ R) (KaehlerDifferential R (MvPolynomial σ R)) where
  hom := polynomialKahlerHom R σ
  inv := polynomialKahlerInverse R σ
  hom_inv_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro p
    change polynomialKahlerInverse R σ
      (polynomialKahlerHom R σ (CommRingCat.KaehlerDifferential.d p)) = _
    rw [polynomialKahlerHom_d, polynomialKahlerInverse_d]
    rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply (KaehlerDifferential.mvPolynomialBasis R σ).ext
    intro v
    change polynomialKahlerHom R σ (polynomialKahlerInverse R σ
      (KaehlerDifferential.mvPolynomialBasis R σ v)) = KaehlerDifferential.mvPolynomialBasis R σ v
    rw [polynomialKahlerInverse_basis, polynomialKahlerHom_d]
    exact (KaehlerDifferential.mvPolynomialBasis_apply R σ v).symm

end PolynomialOmega

/-- The native universal differential as a derivation of the coefficient
ring homomorphism, keeping the two algebra instances separate. -/
def chartNativeDerivation :
    (ModuleCat.of (Model R n i) (ChartOmega R n i)).Derivation
      (CommRingCat.ofHom (algebraMap R (Model R n i))) :=
  ModuleCat.Derivation.mk
    (fun p => KaehlerDifferential.D R (Model R n i) p)
    (by intro p q; exact map_add _ p q)
    (by intro p q; exact (KaehlerDifferential.D R (Model R n i)).leibniz p q)
    (by intro r; exact (KaehlerDifferential.D R (Model R n i)).map_algebraMap r)

/-- The canonical map from bundled ring differentials to the native algebra
Kähler module.  These modules use different algebra instances and are not
definitionally equal; the universal derivation supplies the actual map. -/
def chartKahlerHom :
    CommRingCat.KaehlerDifferential
      (CommRingCat.ofHom (algebraMap R (Model R n i))) ⟶
    ModuleCat.of (Model R n i) (ChartOmega R n i) :=
  (chartNativeDerivation R n i).desc

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem chartKahlerHom_d (p : Model R n i) :
    chartKahlerHom R n i (CommRingCat.KaehlerDifferential.d p) =
      KaehlerDifferential.D R (Model R n i) p := by
  exact ModuleCat.Derivation.desc_d (chartNativeDerivation R n i) p

/-- Explicit inverse, sending coordinate differentials to universal differentials. -/
def chartKahlerInverse :
    ModuleCat.of (Model R n i) (ChartOmega R n i) ⟶
      CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (Model R n i))) :=
  polynomialKahlerInverse R (Index n i)

@[simp] theorem chartKahlerInverse_basis (v : Index n i) :
    chartKahlerInverse R n i (chartBasis R n i v) =
      CommRingCat.KaehlerDifferential.d (MvPolynomial.X v) :=
  polynomialKahlerInverse_basis R (Index n i) v

@[simp] theorem chartKahlerInverse_d (p : Model R n i) :
    chartKahlerInverse R n i (KaehlerDifferential.D R (Model R n i) p) =
      CommRingCat.KaehlerDifferential.d p :=
  polynomialKahlerInverse_d R (Index n i) p

/-- Actual polynomial Kähler identification with an explicit inverse. -/
def chartModelOmegaIso :
    CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (Model R n i))) ≅
      ModuleCat.of (Model R n i) (ChartOmega R n i) :=
  polynomialModelOmegaIso R (Index n i)

/-- The ambient affine Kähler module, using the same explicit inverse. -/
def ambientModelOmegaIso :
    CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (Base R n))) ≅
      ModuleCat.of (Base R n) (KaehlerDifferential R (Base R n)) :=
  polynomialModelOmegaIso R (Fin n)

set_option backward.isDefEq.respectTransparency false in
/-- Base change of the actual ambient polynomial Ω, expressed in the `dy` basis.
The scalar extension uses the specified chart substitution `baseMap`. -/
def ambientChartModuleIso :
    (ModuleCat.extendScalars (baseMap R n i)).obj
        (CommRingCat.KaehlerDifferential
          (CommRingCat.ofHom (algebraMap R (Base R n)))) ≅
      ModuleCat.of (Model R n i) (AmbientModule R n i) := by
  letI := (baseMap R n i).toAlgebra
  exact (ModuleCat.extendScalars (baseMap R n i)).mapIso
      (ambientModelOmegaIso R n) ≪≫
    ((KaehlerDifferential.mvPolynomialBasis R (Fin n)).baseChange
      (Model R n i)).equivFun.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient Ω pulled back to the polynomial chart is the tilde
of the displayed coordinate module. This identification does not assert that
the ambient-to-blowup differential comparison is invertible. -/
def ambientChartSheafOmegaIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (baseMap R n i)))).obj
        Ω[(ambientStructure R n).toShHom] ≅
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (AmbientModule R n i)) :=
  (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (baseMap R n i)))).mapIso
      (Scheme.RelativeDifferentials.affineOmegaIso
        (CommRingCat.ofHom (algebraMap R (Base R n)))) ≪≫
    Scheme.RelativeDifferentials.affinePullbackTildeIso
      (CommRingCat.ofHom (baseMap R n i))
      (CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (Base R n)))) ≪≫
    (tilde.functor (.of (Model R n i))).mapIso (ambientChartModuleIso R n i)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ambient exterior forms on the polynomial chart in coordinate modules.
The two inverse comparisons use their existing named canonical invertibility
certificates; no inverse of the blowup differential comparison is used. -/
def ambientChartFormsIso (a : ℕ) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (baseMap R n i)))).obj
        (Λ[a] Ω[(ambientStructure R n).toShHom]) ≅
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (AmbientModule R n i))) :=
  by
  let A : CommRingCat := .of (Model R n i)
  let M : ModuleCat A := ModuleCat.of (Model R n i) (AmbientModule R n i)
  let h := tilde.ExteriorPower.comparisonIsIso M a
  let c : (Λ[a] ((tilde.functor A).obj M)) ≅
      (tilde.functor A).obj (M.exteriorPower a) :=
    { hom := tilde.ExteriorPower.comparisonInv M a h
      inv := tilde.ExteriorPower.comparison M a
      hom_inv_id := tilde.ExteriorPower.comparisonInv_comp_comparison M a h
      inv_hom_id := tilde.ExteriorPower.comparison_comp_comparisonInv M a h }
  let f := (Spec.map (CommRingCat.ofHom (baseMap R n i))).toShHom
  let F := Ω[(ambientStructure R n).toShHom]
  letI := RingedSpace.ExteriorPower.Pullback.comparison_isIso f F a
  let e : (Λ[a] ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (baseMap R n i)))).obj F)) ≅
      (Λ[a] ((tilde.functor A).obj M)) :=
    RingedSpace.ExteriorPower.mapIso (ambientChartSheafOmegaIso R n i) a
  exact asIso (RingedSpace.ExteriorPower.Pullback.comparison f F a) ≪≫ e ≪≫ c

set_option backward.isDefEq.respectTransparency false in
/-- The preceding coordinate identification on the actual chart of the supplied
blowup, using `chartι_over` and pullback coherence. -/
def ambientBlowupChartFormsIso
    (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj
        ((Scheme.Modules.pullback π.hom).obj
          (Λ[a] Ω[(ambientStructure R n).toShHom])) ≅
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (AmbientModule R n i))) :=
  (Scheme.Modules.pullbackComp (chartι R n π i) π.hom).app
      (Λ[a] Ω[(ambientStructure R n).toShHom]) ≪≫
    (Scheme.Modules.pullbackCongr (chartι_over R n π i)).app
      (Λ[a] Ω[(ambientStructure R n).toShHom]) ≪≫
    ambientChartFormsIso R n i a

/-- Actual relative Ω on the chart, with the explicit polynomial Kähler inverse. -/
def chartSheafOmegaIso :
    Ω[(chartStructure R n i).toShHom] ≅
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (ChartOmega R n i)) :=
  Scheme.RelativeDifferentials.affineOmegaIso
      (CommRingCat.ofHom (algebraMap R (Model R n i))) ≪≫
    (tilde.functor (.of (Model R n i))).mapIso (chartModelOmegaIso R n i)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The numerator map with source the restriction of the *actual* relative
forms of the blowup.  The affine exterior comparison is inverted only using
its named canonical invertibility theorem (D1).  The target still awaits the
exceptional-twist trivialization; this is not a global pole comparison. -/
def chartNumeratorSheafMap (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj
        (Λ[a] Ω[(π.hom ≫ ambientStructure R n).toShHom]) ⟶
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (AmbientModule R n i))) := by
  let A : CommRingCat := .of (Model R n i)
  let M : ModuleCat A := ModuleCat.of (Model R n i) (ChartOmega R n i)
  let e : Ω[(chartStructure R n i).toShHom] ⟶ (tilde.functor A).obj M :=
    (chartSheafOmegaIso R n i).hom
  let c : (Λ[a] ((tilde.functor A).obj M)) ⟶
      (tilde.functor A).obj (M.exteriorPower a) :=
    tilde.ExteriorPower.comparisonInv M a (tilde.ExteriorPower.comparisonIsIso M a)
  exact Scheme.RelativeDifferentials.formComparison
      (show CommSq (chartι R n π i) (chartStructure R n i)
        (π.hom ≫ ambientStructure R n) (𝟙 _) from
          ⟨by simpa using chart_over_base R n i π⟩) a ≫
    RingedSpace.ExteriorPower.map e a ≫ c ≫ clearedTildeMap R n i a

set_option backward.isDefEq.respectTransparency false in
/-- The integral numerator with both source and target actual relative-form
sheaves restricted to the chart. The exceptional line-bundle factor has not
been inserted: this is the cleared numerator, not the pole comparison. -/
def chartActualNumeratorMap (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj
        (Λ[a] Ω[(π.hom ≫ ambientStructure R n).toShHom]) ⟶
      (Scheme.Modules.pullback (chartι R n π i)).obj
        ((Scheme.Modules.pullback π.hom).obj
          (Λ[a] Ω[(ambientStructure R n).toShHom])) :=
  chartNumeratorSheafMap R n i π a ≫ (ambientBlowupChartFormsIso R n i π a).inv

/-- The actual numerator computes in the specified coordinate trivialization. -/
@[simp] theorem chartActualNumeratorMap_coordinates
    (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    chartActualNumeratorMap R n i π a ≫
        (ambientBlowupChartFormsIso R n i π a).hom =
      chartNumeratorSheafMap R n i π a := by
  simp [chartActualNumeratorMap]


open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The specified dual exceptional generator, normalized by the chart parameter. -/
def chartTwistGenerator (π : Blowup (ambient R n) (center R n)) (k : ℕ) :
    (𝟙_ (Spec (.of (Model R n i))).Modules) ⟶
      (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist k) :=
  (RingedSpace.unitIsoTensorUnit (Spec (.of (Model R n i))).toRingedSpace).inv ≫
    chartExceptionalTwistInv R n π i k

/-- The actual pole map on the supplied chart. Its twist is uniformly `(n-1)E`.
The integral numerator is multiplied by the specified dual generator, rather
than by the canonical section (which already contains the parameter power). -/
def chartActualPoleMap (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R n).toShHom]) ⟶
    (Scheme.Modules.pullback (chartι R n π i)).obj
      ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R n).toShHom])) ⊗
        (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist (n - 1)) :=
  chartActualNumeratorMap R n i π a ≫ (ρ_ _).inv ≫
    tensorHom (𝟙 _) (chartTwistGenerator R n i π (n - 1))

/-- Comparison with the fixed ambient-to-blowup differential map. -/
theorem formComparison_chartActualPoleMap
    (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).map
      (Scheme.RelativeDifferentials.formComparison
        (show CommSq π.hom (π.hom ≫ ambientStructure R n)
          (ambientStructure R n) (𝟙 _) from ⟨by simp⟩) a) ≫
        chartActualPoleMap R n i π a =
      (ρ_ _).inv ≫ tensorHom (𝟙 _)
        ((Scheme.Modules.pullbackUnitIso (chartι R n π i)).inv ≫
          (Scheme.Modules.pullback (chartι R n π i)).map
            (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
          (Scheme.Modules.pullback (chartι R n π i)).map
            (π.exceptionalTwistSectionHom (n - 1))) := sorry


set_option backward.isDefEq.respectTransparency false in
/-- Exterior affine coordinates for the actual coefficient-relative chart forms. -/
def chartSheafFormsIso (a : ℕ) :
    (Λ[a] Ω[(chartStructure R n i).toShHom]) ≅
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (ChartOmega R n i))) := by
  let A : CommRingCat := .of (Model R n i)
  let M : ModuleCat A := ModuleCat.of (Model R n i) (ChartOmega R n i)
  let h := tilde.ExteriorPower.comparisonIsIso M a
  let c : (Λ[a] ((tilde.functor A).obj M)) ≅
      (tilde.functor A).obj (M.exteriorPower a) :=
    { hom := tilde.ExteriorPower.comparisonInv M a h
      inv := tilde.ExteriorPower.comparison M a
      hom_inv_id := tilde.ExteriorPower.comparisonInv_comp_comparison M a h
      inv_hom_id := tilde.ExteriorPower.comparison_comp_comparisonInv M a h }
  exact RingedSpace.ExteriorPower.mapIso (chartSheafOmegaIso R n i) a ≪≫ c

/-- Coordinates of the pole map, with the specified exceptional generator as tensor factor. -/
def chartPoleCoordinatesMap (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Λ[a] Ω[(chartStructure R n i).toShHom]) ⟶
      (tilde.functor (.of (Model R n i))).obj
        (ModuleCat.of (Model R n i) (⋀[Model R n i]^a (AmbientModule R n i))) ⊗
          (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist (n - 1)) :=
  (chartSheafFormsIso R n i a).hom ≫ clearedTildeMap R n i a ≫
    (ρ_ _).inv ≫ tensorHom (𝟙 _) (chartTwistGenerator R n i π (n - 1))

/-- Actual chart Ω and exterior powers into the actual exceptional-twisted ambient forms. -/
def chartPoleMap (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Λ[a] Ω[(chartStructure R n i).toShHom]) ⟶
      (Scheme.Modules.pullback (chartι R n π i)).obj
        ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R n).toShHom])) ⊗
          (Scheme.Modules.pullback (chartι R n π i)).obj (π.exceptionalTwist (n - 1)) :=
  chartPoleCoordinatesMap R n i π a ≫
    tensorHom (ambientBlowupChartFormsIso R n i π a).inv (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem chartPoleMap_coordinates
    (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    chartPoleMap R n i π a ≫
      tensorHom (ambientBlowupChartFormsIso R n i π a).hom (𝟙 _) =
        chartPoleCoordinatesMap R n i π a := by
  simp only [chartPoleMap, Category.assoc, tensorHom_comp_tensorHom]
  erw [(ambientBlowupChartFormsIso R n i π a).inv_hom_id]
  simp

/-- The same pole map with the tensor product inside the actual chart pullback. -/
def chartActualPoleMapToTwistedPullback
    (π : Blowup (ambient R n) (center R n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R n π i)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R n).toShHom]) ⟶
    (Scheme.Modules.pullback (chartι R n π i)).obj
      ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R n).toShHom]) ⊗
        π.exceptionalTwist (n - 1)) :=
  chartActualPoleMap R n i π a ≫
    (Scheme.Modules.pullbackTensorIso (chartι R n π i) _ _).inv

end AlgebraicGeometry.Blowup.CoordinateCenter.LocalForms
