module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.LocalForms
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Sum.Order

/-!
# Coordinate forms relative to the original base ring

The coefficient ring of `Charts` is `R[x]`. We flatten its polynomial
chart using `sumAlgEquiv`, so that differentiation is over `R`, including
all `dx` directions. The specified exceptional trivialization is transported
through the same flattening to construct actual pole maps.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter.GeneralLocalForms

open CategoryTheory
open scoped AlgebraicGeometry

variable (R : Type u) [CommRing R] (m n : ℕ) (i : Fin n)

abbrev Coeff := MvPolynomial (Fin m) R
abbrev Index := LocalForms.Index n i ⊕ Fin m
abbrev AmbientIndex := Fin n ⊕ Fin m
local instance ambientIndexOrder : LinearOrder (AmbientIndex m n) :=
  inferInstanceAs (LinearOrder (Fin n ⊕ₗ Fin m))
local instance indexOrder : LinearOrder (Index m n i) :=
  letI : LinearOrder (LocalForms.Index n i) :=
    inferInstanceAs (LinearOrder (WithBot {j : Fin n // j ≠ i}))
  inferInstanceAs (LinearOrder (LocalForms.Index n i ⊕ₗ Fin m))

abbrev Model := MvPolynomial (Index m n i) R
abbrev Base := Charts.Base (Coeff R m) n
abbrev ambient := Charts.ambient (Coeff R m) n
abbrev center := Charts.center (Coeff R m) n

/-- Standard flattening, with `y` variables first and `x` variables second. -/
def modelEquiv : Model R m n i ≃ₐ[R] Charts.Model (Coeff R m) n i :=
  MvPolynomial.sumAlgEquiv R (LocalForms.Index n i) (Fin m)

/-- The spectrum of the flattened ring is the existing actual polynomial chart. -/
def modelSpecIso : Spec (.of (Model R m n i)) ≅
    Spec (.of (Charts.Model (Coeff R m) n i)) :=
  (Scheme.Spec.mapIso (modelEquiv R m n i).toRingEquiv.toCommRingCatIso.op).symm

/-- Chart of the supplied blowup, reusing the original Rees chart construction. -/
def chartι (π : Blowup (ambient R m n) (center R m n)) :
    Spec (.of (Model R m n i)) ⟶ π.scheme :=
  (modelSpecIso R m n i).hom ≫ Charts.chartι (Coeff R m) n π i

instance chartι_isOpenImmersion (π : Blowup (ambient R m n) (center R m n)) :
    IsOpenImmersion (chartι R m n i π) := by
  dsimp only [chartι]
  infer_instance

/-- Exceptional parameter and ratios are exactly the existing chart coordinates. -/
def parameter : Model R m n i :=
  (modelEquiv R m n i).symm (Charts.parameter (Coeff R m) n i)
def ratio (j : Fin n) : Model R m n i :=
  (modelEquiv R m n i).symm (Charts.ratio (Coeff R m) n i j)

/-- The old ambient substitution, transported to the flattened chart. -/
def baseMap : Base R m n →+* Model R m n i :=
  (modelEquiv R m n i).symm.toRingHom.comp (Charts.baseMap (Coeff R m) n i)

/-- Both structure maps are relative to the original ring, not `R[x]`. -/
abbrev ambientStructure : ambient R m n ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Base R m n)))
abbrev chartStructure : Spec (.of (Model R m n i)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Model R m n i)))

set_option backward.isDefEq.respectTransparency false in
/-- The reused chart has exactly the transported ambient substitution. -/
theorem chartι_over (π : Blowup (ambient R m n) (center R m n)) :
    chartι R m n i π ≫ π.hom = Spec.map (CommRingCat.ofHom (baseMap R m n i)) := by
  rw [chartι, Category.assoc, Charts.chartι_over]
  change Spec.map (CommRingCat.ofHom (modelEquiv R m n i).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Charts.baseMap (Coeff R m) n i)) = _
  rw [← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The flattened actual chart lies over the original base. -/
theorem chart_over_base (π : Blowup (ambient R m n) (center R m n)) :
    chartι R m n i π ≫ (π.hom ≫ ambientStructure R m n) =
      chartStructure R m n i := by
  rw [← Category.assoc, chartι_over]
  dsimp only [ambientStructure, chartStructure]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (modelEquiv R m n i).symm
    (Charts.baseMap (Coeff R m) n i (MvPolynomial.C (MvPolynomial.C r))) = MvPolynomial.C r
  simp only [Charts.baseMap, MvPolynomial.eval₂Hom_C]
  exact (modelEquiv R m n i).symm.commutes r

abbrev ChartOmega := KaehlerDifferential R (Model R m n i)
abbrev AmbientModule := AmbientIndex m n → Model R m n i

/-- The genuine Kähler basis over `R`, including the coefficient variables. -/
def chartBasis : Module.Basis (Index m n i) (Model R m n i) (ChartOmega R m n i) :=
  KaehlerDifferential.mvPolynomialBasis R (Index m n i)

/-- Numerators preserve dx; only ratio differentials have a denominator. -/
def numerator : Index m n i → AmbientModule R m n i
  | .inl none => Pi.single (.inl i) 1
  | .inl (some j) => Pi.single (.inl j.1) 1 - ratio R m n i j.1 • Pi.single (.inl i) 1
  | .inr k => Pi.single (.inr k) 1

@[simp] theorem numerator_dx (k : Fin m) :
    numerator R m n i (.inr k) = Pi.single (.inr k) 1 := rfl
@[simp] theorem numerator_parameter :
    numerator R m n i (.inl none) = Pi.single (.inl i) 1 := rfl
@[simp] theorem numerator_ratio (j : {j : Fin n // j ≠ i}) :
    numerator R m n i (.inl (some j)) =
      Pi.single (.inl j.1) 1 - ratio R m n i j.1 • Pi.single (.inl i) 1 := rfl

/-- Project a wedge's support onto its ratio coordinates, ignoring every dx. -/
def ratioSupport (s : Finset (Index m n i)) : Finset (LocalForms.Index n i) :=
  (s.filterMap (fun v => match v with | .inl j => some j | .inr _ => none)
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)).filter (· ≠ none)

def ratioCount (s : Finset (Index m n i)) : ℕ := (ratioSupport m n i s).card

theorem ratioCount_le (s : Finset (Index m n i)) : ratioCount m n i s ≤ n - 1 := by
  have h : ratioSupport m n i s ⊆
      (Finset.univ : Finset (LocalForms.Index n i)).erase none := by
    intro v hv
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using
      (Finset.mem_filter.mp hv).2
  have hc := Finset.card_le_card h
  have hi : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    simpa using Fintype.card_subtype_compl (fun j : Fin n => j = i)
  simpa [ratioCount, Finset.card_erase_of_mem, Fintype.card_option, hi] using hc

/-- Uniform clearing by yᵢ^(n-1), in every exterior degree. -/
def clearedBasisValue (a : ℕ) (s : Set.powersetCard (Index m n i) a) :
    ⋀[Model R m n i]^a (AmbientModule R m n i) :=
  parameter R m n i ^ (n - 1 - ratioCount m n i s.val) •
    exteriorPower.ιMulti (Model R m n i) a
      (fun k => numerator R m n i (Set.powersetCard.ofFinEmbEquiv.symm s k))

def clearedFormsMap (a : ℕ) :
    (⋀[Model R m n i]^a (ChartOmega R m n i)) →ₗ[Model R m n i]
      ⋀[Model R m n i]^a (AmbientModule R m n i) :=
  ((chartBasis R m n i).exteriorPower a).constr (Model R m n i)
    (clearedBasisValue R m n i a)

@[simp] theorem clearedFormsMap_basis (a : ℕ) (s : Set.powersetCard (Index m n i) a) :
    clearedFormsMap R m n i a ((chartBasis R m n i).exteriorPower a s) =
      clearedBasisValue R m n i a s := by
  exact Module.Basis.constr_basis _ _ _ _

theorem clearing_exponent (s : Finset (Index m n i)) :
    (n - 1 - ratioCount m n i s) + ratioCount m n i s = n - 1 :=
  Nat.sub_add_cancel (ratioCount_le m n i s)

@[simp] theorem ratioCount_one (i : Fin 1) (s : Finset (Index m 1 i)) :
    ratioCount m 1 i s = 0 := by
  have h := ratioCount_le m 1 i s
  omega

theorem clearedFormsMap_eq_zero_of_lt (a : ℕ) (ha : m + n < a) :
    clearedFormsMap R m n i a = 0 := by
  apply ((chartBasis R m n i).exteriorPower a).ext
  intro s
  have hs : a ≤ Fintype.card (Index m n i) := by
    have hsa : s.val.card = a := s.prop
    simpa only [hsa] using Finset.card_le_univ s.val
  have hi : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    simpa using Fintype.card_subtype_compl (fun j : Fin n => j = i)
  simp only [Index, LocalForms.Index, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin, hi] at hs
  have := i.isLt
  omega

/-- Actual affine Kähler comparison relative to R; its inverse is explicit. -/
def chartModelOmegaIso :
    CommRingCat.KaehlerDifferential
      (CommRingCat.ofHom (algebraMap R (Model R m n i))) ≅
      ModuleCat.of (Model R m n i) (ChartOmega R m n i) :=
  LocalForms.polynomialModelOmegaIso R (Index m n i)

/-- Coordinate isomorphism for the actual relative differential sheaf. -/
def chartSheafOmegaIso :
    Ω[(chartStructure R m n i).toShHom] ≅
      (tilde.functor (.of (Model R m n i))).obj
        (ModuleCat.of (Model R m n i) (ChartOmega R m n i)) :=
  Scheme.RelativeDifferentials.affineOmegaIso
      (CommRingCat.ofHom (algebraMap R (Model R m n i))) ≪≫
    (tilde.functor (.of (Model R m n i))).mapIso (chartModelOmegaIso R m n i)

/-- Coordinates of the actual Kähler module: both dx and chart dy occur. -/
def chartOmegaCoordinates : ChartOmega R m n i ≃ₗ[Model R m n i]
    (Index m n i → Model R m n i) :=
  (chartBasis R m n i).equivFun

@[simp] theorem chartOmegaCoordinates_dx (k : Fin m) :
    chartOmegaCoordinates R m n i
      (KaehlerDifferential.D R (Model R m n i) (MvPolynomial.X (.inr k))) =
        Pi.single (.inr k) 1 := by
  rw [← KaehlerDifferential.mvPolynomialBasis_apply R (Index m n i)]
  change (chartBasis R m n i).equivFun (chartBasis R m n i (.inr k)) = _
  ext j
  rw [Module.Basis.equivFun_self]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

/-- When m=0 the general index has exactly the old chart directions. -/
def zeroCoeffIndexEquiv : Index 0 n i ≃ LocalForms.Index n i where
  toFun := fun v => match v with | .inl j => j | .inr k => Fin.elim0 k
  invFun := Sum.inl
  left_inv := by intro v; cases v with | inl j => rfl | inr k => exact Fin.elim0 k
  right_inv := by intro v; rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual chart exterior forms over the original R. The only inverse
certificate is the named canonical tilde exterior comparison (D1). -/
def chartSheafFormsIso (a : ℕ) :
    (Λ[a] Ω[(chartStructure R m n i).toShHom]) ≅
      (tilde.functor (.of (Model R m n i))).obj
        (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (ChartOmega R m n i))) := by
  let A : CommRingCat := .of (Model R m n i)
  let M : ModuleCat A := ModuleCat.of (Model R m n i) (ChartOmega R m n i)
  let h := tilde.ExteriorPower.comparisonIsIso M a
  let c : (Λ[a] ((tilde.functor A).obj M)) ≅
      (tilde.functor A).obj (M.exteriorPower a) :=
    { hom := tilde.ExteriorPower.comparisonInv M a h
      inv := tilde.ExteriorPower.comparison M a
      hom_inv_id := tilde.ExteriorPower.comparisonInv_comp_comparison M a h
      inv_hom_id := tilde.ExteriorPower.comparison_comp_comparisonInv M a h }
  exact RingedSpace.ExteriorPower.mapIso (chartSheafOmegaIso R m n i) a ≪≫ c

/-- Sheafification of the uniform integral coordinate map. -/
def clearedTildeMap (a : ℕ) :
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (ChartOmega R m n i))) ⟶
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) :=
  (tilde.functor (.of (Model R m n i))).map
    (ModuleCat.ofHom (clearedFormsMap R m n i a))

set_option backward.isDefEq.respectTransparency false in
/-- Integral numerator from the actual blowup's R-relative forms on its chart. -/
def chartNumeratorSheafMap (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R m n).toShHom]) ⟶
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) :=
  Scheme.RelativeDifferentials.formComparison
    (show CommSq (chartι R m n i π) (chartStructure R m n i)
      (π.hom ≫ ambientStructure R m n) (𝟙 _) from
        ⟨by simpa using chart_over_base R m n i π⟩) a ≫
    (chartSheafFormsIso R m n i a).hom ≫ clearedTildeMap R m n i a

/-- Flattened ambient polynomial coordinates, over the original base. -/
abbrev FlatBase := MvPolynomial (AmbientIndex m n) R
abbrev flatAmbientStructure : Spec (.of (FlatBase R m n)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FlatBase R m n)))

def ambientEquiv : FlatBase R m n ≃ₐ[R] Base R m n :=
  MvPolynomial.sumAlgEquiv R (Fin n) (Fin m)

def ambientSpecIso : Spec (.of (FlatBase R m n)) ≅ ambient R m n :=
  (Scheme.Spec.mapIso (ambientEquiv R m n).toRingEquiv.toCommRingCatIso.op).symm

def flatBaseMap : FlatBase R m n →+* Model R m n i :=
  (baseMap R m n i).comp (ambientEquiv R m n).toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- Ambient Kähler coordinates after scalar extension to the chart. -/
def flatAmbientChartModuleIso :
    (ModuleCat.extendScalars (flatBaseMap R m n i)).obj
      (CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (FlatBase R m n)))) ≅
      ModuleCat.of (Model R m n i) (AmbientModule R m n i) := by
  letI := (flatBaseMap R m n i).toAlgebra
  exact (ModuleCat.extendScalars (flatBaseMap R m n i)).mapIso
      (LocalForms.polynomialModelOmegaIso R (AmbientIndex m n)) ≪≫
    ((KaehlerDifferential.mvPolynomialBasis R (AmbientIndex m n)).baseChange
      (Model R m n i)).equivFun.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Both dx and dy in the actual ambient relative differential sheaf. -/
def flatAmbientChartSheafOmegaIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)))).obj
      Ω[(flatAmbientStructure R m n).toShHom] ≅
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (AmbientModule R m n i)) :=
  (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)))).mapIso
      (Scheme.RelativeDifferentials.affineOmegaIso
        (CommRingCat.ofHom (algebraMap R (FlatBase R m n)))) ≪≫
    Scheme.RelativeDifferentials.affinePullbackTildeIso
      (CommRingCat.ofHom (flatBaseMap R m n i))
      (CommRingCat.KaehlerDifferential
        (CommRingCat.ofHom (algebraMap R (FlatBase R m n)))) ≪≫
    (tilde.functor (.of (Model R m n i))).mapIso (flatAmbientChartModuleIso R m n i)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ambient exterior forms in the dx,dy coordinates. Inverses use the
named canonical exterior comparison certificates (D1). -/
def flatAmbientChartFormsIso (a : ℕ) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)))).obj
      (Λ[a] Ω[(flatAmbientStructure R m n).toShHom]) ≅
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) := by
  let A : CommRingCat := .of (Model R m n i)
  let M : ModuleCat A := ModuleCat.of (Model R m n i) (AmbientModule R m n i)
  let h := tilde.ExteriorPower.comparisonIsIso M a
  let c : (Λ[a] ((tilde.functor A).obj M)) ≅
      (tilde.functor A).obj (M.exteriorPower a) :=
    { hom := tilde.ExteriorPower.comparisonInv M a h
      inv := tilde.ExteriorPower.comparison M a
      hom_inv_id := tilde.ExteriorPower.comparisonInv_comp_comparison M a h
      inv_hom_id := tilde.ExteriorPower.comparison_comp_comparisonInv M a h }
  let f := (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i))).toShHom
  let F := Ω[(flatAmbientStructure R m n).toShHom]
  letI := RingedSpace.ExteriorPower.Pullback.comparison_isIso f F a
  exact asIso (RingedSpace.ExteriorPower.Pullback.comparison f F a) ≪≫
    RingedSpace.ExteriorPower.mapIso (flatAmbientChartSheafOmegaIso R m n i) a ≪≫ c

set_option backward.isDefEq.respectTransparency false in
theorem ambient_over_base :
    (ambientSpecIso R m n).hom ≫ ambientStructure R m n =
      flatAmbientStructure R m n := by
  change Spec.map (CommRingCat.ofHom (ambientEquiv R m n).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Base R m n))) =
    Spec.map (CommRingCat.ofHom (algebraMap R (FlatBase R m n)))
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (ambientEquiv R m n).symm.commutes r

set_option backward.isDefEq.respectTransparency false in
/-- Reparametrizing ambient space preserves its actual R-relative Ω. -/
def ambientOmegaReparamIso :
    (Scheme.Modules.pullback (ambientSpecIso R m n).hom).obj
      Ω[(ambientStructure R m n).toShHom] ≅
      Ω[(flatAmbientStructure R m n).toShHom] :=
  Scheme.RelativeDifferentials.comparisonIsoAcrossIsos
    (ambientSpecIso R m n) (Iso.refl _)
    ⟨by simpa using ambient_over_base R m n⟩

set_option backward.isDefEq.respectTransparency false in
theorem ambient_chart_factor :
    Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)) ≫ (ambientSpecIso R m n).hom =
      Spec.map (CommRingCat.ofHom (baseMap R m n i)) := by
  change Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)) ≫
    Spec.map (CommRingCat.ofHom (ambientEquiv R m n).symm.toRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact congrArg (baseMap R m n i) ((ambientEquiv R m n).apply_symm_apply p)

set_option backward.isDefEq.respectTransparency false in
/-- Actual ambient differential sheaf pulled back by the existing chart map. -/
def ambientChartSheafOmegaIso :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (baseMap R m n i)))).obj
      Ω[(ambientStructure R m n).toShHom] ≅
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (AmbientModule R m n i)) :=
  (Scheme.Modules.pullbackCongr (ambient_chart_factor R m n i).symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)))
      (ambientSpecIso R m n).hom).app _).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (flatBaseMap R m n i)))).mapIso
      (ambientOmegaReparamIso R m n) ≪≫ flatAmbientChartSheafOmegaIso R m n i

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual ambient exterior forms retain all m+n directions. -/
def ambientChartFormsIso (a : ℕ) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (baseMap R m n i)))).obj
      (Λ[a] Ω[(ambientStructure R m n).toShHom]) ≅
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) := by
  let A : CommRingCat := .of (Model R m n i)
  let M : ModuleCat A := ModuleCat.of (Model R m n i) (AmbientModule R m n i)
  let h := tilde.ExteriorPower.comparisonIsIso M a
  let c : (Λ[a] ((tilde.functor A).obj M)) ≅
      (tilde.functor A).obj (M.exteriorPower a) :=
    { hom := tilde.ExteriorPower.comparisonInv M a h
      inv := tilde.ExteriorPower.comparison M a
      hom_inv_id := tilde.ExteriorPower.comparisonInv_comp_comparison M a h
      inv_hom_id := tilde.ExteriorPower.comparison_comp_comparisonInv M a h }
  let f := (Spec.map (CommRingCat.ofHom (baseMap R m n i))).toShHom
  let F := Ω[(ambientStructure R m n).toShHom]
  letI := RingedSpace.ExteriorPower.Pullback.comparison_isIso f F a
  exact asIso (RingedSpace.ExteriorPower.Pullback.comparison f F a) ≪≫
    RingedSpace.ExteriorPower.mapIso (ambientChartSheafOmegaIso R m n i) a ≪≫ c

set_option backward.isDefEq.respectTransparency false in
/-- The ambient coordinate comparison on the supplied blowup chart. -/
def ambientBlowupChartFormsIso
    (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      ((Scheme.Modules.pullback π.hom).obj
        (Λ[a] Ω[(ambientStructure R m n).toShHom])) ≅
    (tilde.functor (.of (Model R m n i))).obj
      (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) :=
  (Scheme.Modules.pullbackComp (chartι R m n i π) π.hom).app _ ≪≫
    (Scheme.Modules.pullbackCongr (chartι_over R m n i π)).app _ ≪≫
    ambientChartFormsIso R m n i a

/-- Uniform cleared numerator with actual R-relative forms at both endpoints. -/
def chartActualNumeratorMap (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R m n).toShHom]) ⟶
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      ((Scheme.Modules.pullback π.hom).obj
        (Λ[a] Ω[(ambientStructure R m n).toShHom])) :=
  chartNumeratorSheafMap R m n i π a ≫ (ambientBlowupChartFormsIso R m n i π a).inv

@[simp] theorem chartActualNumeratorMap_coordinates
    (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    chartActualNumeratorMap R m n i π a ≫
      (ambientBlowupChartFormsIso R m n i π a).hom = chartNumeratorSheafMap R m n i π a := by
  simp [chartActualNumeratorMap]

/-- Actual coefficient variables are the dx coordinates, under flattening. -/
@[simp] theorem modelEquiv_dx (k : Fin m) :
    modelEquiv R m n i (MvPolynomial.X (.inr k)) = MvPolynomial.C (MvPolynomial.X k) :=
  MvPolynomial.sumAlgEquiv_X_inr R (LocalForms.Index n i) (Fin m) k

/-- The Kähler exterior power is zero above the full dimension m+n. -/
theorem chartExterior_eq_zero_of_lt (a : ℕ) (ha : m + n < a)
    (ω : ⋀[Model R m n i]^a (ChartOmega R m n i)) : ω = 0 := by
  apply ((chartBasis R m n i).exteriorPower a).ext_elem
  intro s
  have hs : a ≤ Fintype.card (Index m n i) := by
    have hsa : s.val.card = a := s.prop
    simpa only [hsa] using Finset.card_le_univ s.val
  have hi : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    simpa using Fintype.card_subtype_compl (fun j : Fin n => j = i)
  simp only [Index, LocalForms.Index, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin, hi] at hs
  have := i.isLt
  omega

/-- The target exterior power also vanishes above m+n, over every ring. -/
theorem ambientExterior_eq_zero_of_lt (a : ℕ) (ha : m + n < a)
    (ω : ⋀[Model R m n i]^a (AmbientModule R m n i)) : ω = 0 := by
  apply ((Pi.basisFun (Model R m n i) (AmbientIndex m n)).exteriorPower a).ext_elem
  intro s
  have hs : a ≤ Fintype.card (AmbientIndex m n) := by
    have hsa : s.val.card = a := s.prop
    simpa only [hsa] using Finset.card_le_univ s.val
  simp only [AmbientIndex, Fintype.card_sum, Fintype.card_fin] at hs
  omega

/-- Exterior coordinate isomorphism induced by the explicit Kähler coordinates. -/
def chartFormsCoordinatesIso (a : ℕ) :
    ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (ChartOmega R m n i)) ≅
      ModuleCat.of (Model R m n i)
        (⋀[Model R m n i]^a (Index m n i → Model R m n i)) :=
  (ModuleCat.exteriorPower.functor (Model R m n i) a).mapIso
    (chartOmegaCoordinates R m n i).toModuleIso


open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The specified exceptional trivialization transported through polynomial flattening. -/
def chartExceptionalTwistIso
    (π : Blowup (ambient R m n) (center R m n)) (k : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj (π.exceptionalTwist k) ≅
      SheafOfModules.unit (Spec (.of (Model R m n i))).ringCatSheaf :=
  ((Scheme.Modules.pullbackComp (modelSpecIso R m n i).hom
    (Charts.chartι (Coeff R m) n π i)).app _).symm ≪≫
    (Scheme.Modules.pullback (modelSpecIso R m n i).hom).mapIso
      (Charts.chartExceptionalTwistIso (Coeff R m) n π i k) ≪≫
    (Scheme.Modules.pullback (modelSpecIso R m n i).hom).mapIso
      (RingedSpace.unitIsoTensorUnit
        (Spec (.of (Charts.Model (Coeff R m) n i))).toRingedSpace) ≪≫
    Scheme.Modules.pullbackUnitIso (modelSpecIso R m n i).hom ≪≫
    (RingedSpace.unitIsoTensorUnit (Spec (.of (Model R m n i))).toRingedSpace).symm

set_option backward.isDefEq.respectTransparency false in
/-- The dual generator whose evaluation at parameter^k is one. -/
def chartTwistGenerator (π : Blowup (ambient R m n) (center R m n)) (k : ℕ) :
    (𝟙_ (Spec (.of (Model R m n i))).Modules) ⟶
      (Scheme.Modules.pullback (chartι R m n i π)).obj (π.exceptionalTwist k) :=
  (RingedSpace.unitIsoTensorUnit (Spec (.of (Model R m n i))).toRingedSpace).inv ≫
    (chartExceptionalTwistIso R m n i π k).inv

/-- Actual chart forms, with all dx directions, mapping to the actual ambient
pullback tensored with O((n-1)E). On a coordinate wedge this tensors
parameter^(n-1-ratioCount) times its numerator with the specified twist generator. -/
def chartActualPoleMap (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R m n).toShHom]) ⟶
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R m n).toShHom])) ⊗
        (Scheme.Modules.pullback (chartι R m n i π)).obj (π.exceptionalTwist (n - 1)) :=
  chartActualNumeratorMap R m n i π a ≫ (ρ_ _).inv ≫
    tensorHom (𝟙 _) (chartTwistGenerator R m n i π (n - 1))

/-- The two different constructions have the prescribed section-power composite. -/
theorem formComparison_chartActualPoleMap
    (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).map
      (Scheme.RelativeDifferentials.formComparison
        (show CommSq π.hom (π.hom ≫ ambientStructure R m n)
          (ambientStructure R m n) (𝟙 _) from ⟨by simp⟩) a) ≫
        chartActualPoleMap R m n i π a =
      (ρ_ _).inv ≫ tensorHom (𝟙 _)
        ((Scheme.Modules.pullbackUnitIso (chartι R m n i π)).inv ≫
          (Scheme.Modules.pullback (chartι R m n i π)).map
            (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
          (Scheme.Modules.pullback (chartι R m n i π)).map
            (π.exceptionalTwistSectionHom (n - 1))) := sorry


/-- Pole coordinates of actual chart forms, retaining the actual exceptional line factor. -/
def chartPoleCoordinatesMap (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Λ[a] Ω[(chartStructure R m n i).toShHom]) ⟶
      (tilde.functor (.of (Model R m n i))).obj
        (ModuleCat.of (Model R m n i) (⋀[Model R m n i]^a (AmbientModule R m n i))) ⊗
          (Scheme.Modules.pullback (chartι R m n i π)).obj (π.exceptionalTwist (n - 1)) :=
  (chartSheafFormsIso R m n i a).hom ≫ clearedTildeMap R m n i a ≫
    (ρ_ _).inv ≫ tensorHom (𝟙 _) (chartTwistGenerator R m n i π (n - 1))

/-- The map directly on the actual chart differential sheaf and its exterior powers. -/
def chartPoleMap (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Λ[a] Ω[(chartStructure R m n i).toShHom]) ⟶
      (Scheme.Modules.pullback (chartι R m n i π)).obj
        ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R m n).toShHom])) ⊗
          (Scheme.Modules.pullback (chartι R m n i π)).obj (π.exceptionalTwist (n - 1)) :=
  chartPoleCoordinatesMap R m n i π a ≫
    tensorHom (ambientBlowupChartFormsIso R m n i π a).inv (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The public coordinates of the actual pole map are the specified numerator
and twist generator. Together with `clearedFormsMap_basis` this computes every wedge. -/
@[simp] theorem chartPoleMap_coordinates
    (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    chartPoleMap R m n i π a ≫
      tensorHom (ambientBlowupChartFormsIso R m n i π a).hom (𝟙 _) =
        chartPoleCoordinatesMap R m n i π a := by
  simp only [chartPoleMap, Category.assoc, tensorHom_comp_tensorHom]
  erw [(ambientBlowupChartFormsIso R m n i π a).inv_hom_id]
  simp

/-- Degree-one coordinate wedges are singleton exterior basis vectors. -/
theorem clearedFormsMap_singleton (v : Index m n i) :
    clearedFormsMap R m n i 1
      (exteriorPower.ιMulti (Model R m n i) 1
        (fun _ => KaehlerDifferential.D R (Model R m n i) (MvPolynomial.X v))) =
      parameter R m n i ^ (n - 1 - ratioCount m n i {v}) •
        exteriorPower.ιMulti (Model R m n i) 1 (fun _ => numerator R m n i v) := by
  classical
  let s : Set.powersetCard (Index m n i) 1 := ⟨{v}, Finset.card_singleton v⟩
  have hs (k : Fin 1) : Set.powersetCard.ofFinEmbEquiv.symm s k = v := by
    have h := Finset.orderEmbOfFin_mem s.val s.prop k
    exact Finset.mem_singleton.mp h
  have hb : (chartBasis R m n i).exteriorPower 1 s =
      exteriorPower.ιMulti (Model R m n i) 1
        (fun _ => KaehlerDifferential.D R (Model R m n i) (MvPolynomial.X v)) := by
    simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      Function.comp_def, hs, chartBasis, KaehlerDifferential.mvPolynomialBasis_apply]
  rw [← hb, clearedFormsMap_basis]
  simp only [clearedBasisValue, hs]
  rfl

/-- The cleared one-form rules encode dx ↦ dx and
 dt_j ↦ (dy_j-t_j dy_i)/parameter in the fixed `(n-1)E` trivialization.
Only a ratio differential consumes one parameter from the uniform power. -/
theorem clearedFormsMap_oneForm :
    (∀ k : Fin m,
      clearedFormsMap R m n i 1
        (exteriorPower.ιMulti (Model R m n i) 1
          (fun _ => KaehlerDifferential.D R (Model R m n i) (MvPolynomial.X (.inr k)))) =
        parameter R m n i ^ (n - 1) •
          exteriorPower.ιMulti (Model R m n i) 1 (fun _ => Pi.single (.inr k) 1)) ∧
    (∀ j : {j : Fin n // j ≠ i},
      clearedFormsMap R m n i 1
        (exteriorPower.ιMulti (Model R m n i) 1
          (fun _ => KaehlerDifferential.D R (Model R m n i)
            (MvPolynomial.X (.inl (some j))))) =
        parameter R m n i ^ (n - 1 - 1) •
          exteriorPower.ιMulti (Model R m n i) 1
            (fun _ => Pi.single (.inl j.1) 1 -
              ratio R m n i j.1 • Pi.single (.inl i) 1)) := by
  constructor
  · intro k
    have h : ratioSupport m n i {Sum.inr k} = ∅ := by
      ext z
      simp [ratioSupport, Finset.mem_filterMap]
    simpa [ratioCount, h, numerator] using
      clearedFormsMap_singleton R m n i (.inr k)
  · intro j
    have h : ratioSupport m n i {Sum.inl (some j)} = {some j} := by
      ext z
      simp [ratioSupport, Finset.mem_filterMap, eq_comm]
      intro hz
      subst z
      simp
    simpa [ratioCount, h, numerator] using
      clearedFormsMap_singleton R m n i (.inl (some j))

/-- Public dx computation for the integral coordinates of the pole map. -/
theorem clearedFormsMap_dx (k : Fin m) :
    clearedFormsMap R m n i 1
      (exteriorPower.ιMulti (Model R m n i) 1
        (fun _ => KaehlerDifferential.D R (Model R m n i) (MvPolynomial.X (.inr k)))) =
      parameter R m n i ^ (n - 1) •
        exteriorPower.ιMulti (Model R m n i) 1 (fun _ => Pi.single (.inr k) 1) :=
  (clearedFormsMap_oneForm R m n i).1 k

/-- Public dt computation: dividing the uniform parameter power by one
leaves the numerator dy_j-t_j dy_i and the same exceptional twist. -/
theorem clearedFormsMap_dt (j : {j : Fin n // j ≠ i}) :
    clearedFormsMap R m n i 1
      (exteriorPower.ιMulti (Model R m n i) 1
        (fun _ => KaehlerDifferential.D R (Model R m n i)
          (MvPolynomial.X (.inl (some j))))) =
      parameter R m n i ^ (n - 1 - 1) •
        exteriorPower.ιMulti (Model R m n i) 1
          (fun _ => Pi.single (.inl j.1) 1 -
            ratio R m n i j.1 • Pi.single (.inl i) 1) :=
  (clearedFormsMap_oneForm R m n i).2 j


/-- The identical pole map into the restriction of the actual twisted ambient sheaf. -/
def chartActualPoleMapToTwistedPullback
    (π : Blowup (ambient R m n) (center R m n)) (a : ℕ) :
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      (Λ[a] Ω[(π.hom ≫ ambientStructure R m n).toShHom]) ⟶
    (Scheme.Modules.pullback (chartι R m n i π)).obj
      ((Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R m n).toShHom]) ⊗
        π.exceptionalTwist (n - 1)) :=
  chartActualPoleMap R m n i π a ≫
    (Scheme.Modules.pullbackTensorIso (chartι R m n i π) _ _).inv

end AlgebraicGeometry.Blowup.CoordinateCenter.GeneralLocalForms
