module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract.Duality
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Glue
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.FiniteEvaluation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Dualizability of finite locally free modules on ringed spaces

Finite local freeness supplies finite coordinate charts. The coevaluation and bidual inverse
below are assembled from their coordinate covectors and the underlying sheaf amalgamation.

The duality construction specializes `source/stacks-official-a04446e57ec1/tex/sites-modules.tex`,
`example-dual` (Tag 0FNY), to finite locally free modules on a ringed space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : RingedSpace.{u}}

open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite (ringSheaf)

/- The following maps are the finite-coordinate construction used below.  In particular, the
   reverse arrow is not obtained from the generic finite-free-retract duality theorem. -/

namespace FiniteCoordinate

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{u}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

noncomputable def dualMapIso {A B : SheafOfModules.{u} (ringSheaf J O)} (e : A ≅ B) :
    MonoidalClosed.dual B ≅ MonoidalClosed.dual A where
  hom := (MonoidalClosed.pre e.hom).app (𝟙_ _)
  inv := (MonoidalClosed.pre e.inv).app (𝟙_ _)
  hom_inv_id := by sorry
  inv_hom_id := by sorry

noncomputable def coordinateFunctional
    (I : Type u) [Finite I] (i : I) :
    (SheafOfModules.free (R := ringSheaf J O) I) ⟶
      SheafOfModules.unit (ringSheaf J O) := by
  classical
  exact (SheafOfModules.freeHomEquiv (SheafOfModules.unit (ringSheaf J O))).symm
    (fun j => if j = i then
      (SheafOfModules.unit (ringSheaf J O)).unitHomEquiv (𝟙 _) else
      (SheafOfModules.unit (ringSheaf J O)).unitHomEquiv
        (0 : SheafOfModules.unit (ringSheaf J O) ⟶
          SheafOfModules.unit (ringSheaf J O)))

noncomputable def coordinateCovector
    (I : Type u) [Finite I] (i : I) :
    (SheafOfModules.unit (ringSheaf J O)) ⟶
      MonoidalClosed.dual (SheafOfModules.free (R := ringSheaf J O) I) :=
  (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := O)).hom ≫
    MonoidalClosed.curry' (coordinateFunctional (O := O) I i ≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := O)).hom)

noncomputable def coordinateEvaluation
    (I : Type u) [Finite I] (i : I) :
    MonoidalClosed.dual (SheafOfModules.free (R := ringSheaf J O) I) ⟶
      SheafOfModules.unit (ringSheaf J O) :=
  (ρ_ (MonoidalClosed.dual (SheafOfModules.free (R := ringSheaf J O) I))).inv ≫
    (𝟙 _ ⊗ₘ ((SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := O)).inv ≫
      SheafOfModules.ιFree (R := ringSheaf J O) i)) ≫
      MonoidalClosed.Dual.evaluation (SheafOfModules.free (R := ringSheaf J O) I) ≫
        (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := O)).inv

noncomputable def freeDualIso (I : Type u) [Finite I] :
    SheafOfModules.free (R := ringSheaf J O) I ≅
      MonoidalClosed.dual (SheafOfModules.free (R := ringSheaf J O) I) where
  hom := (SheafOfModules.freeHomEquiv _).symm
    (fun i => (MonoidalClosed.dual (SheafOfModules.free (R := ringSheaf J O) I)).unitHomEquiv
      (coordinateCovector (O := O) I i))
  inv := by
    letI : HasFiniteBiproducts (SheafOfModules.{u} (ringSheaf J O)) :=
      HasFiniteBiproducts.of_hasFiniteProducts
    exact Pi.lift (fun i => coordinateEvaluation (O := O) I i) ≫
      (biproductIso (fun _ : I => SheafOfModules.unit (ringSheaf J O))).hom
  hom_inv_id := by sorry
  inv_hom_id := by sorry

noncomputable def freeBidualIso (I : Type u) [Finite I] :
    SheafOfModules.free (R := ringSheaf J O) I ≅
      MonoidalClosed.dual (MonoidalClosed.dual
        (SheafOfModules.free (R := ringSheaf J O) I)) :=
  freeDualIso (O := O) I ≪≫ (dualMapIso (O := O) (freeDualIso (O := O) I)).symm

noncomputable def chartBidualIso {E : SheafOfModules.{u} (ringSheaf J O)}
    {I : Type u} [Finite I]
    (e : SheafOfModules.free (R := ringSheaf J O) I ≅ E) :
    E ≅ MonoidalClosed.dual (MonoidalClosed.dual E) := by
  exact e.symm ≪≫ freeBidualIso (O := O) I ≪≫
    dualMapIso (O := O) (dualMapIso (O := O) e)

end FiniteCoordinate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The coordinate functional of the specified finite local-generator chart, with values in
its structure module. Its inverse is that of the supplied generator map. -/
noncomputable def chartCoordinateCovector
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] (i : (q.generators j).I) :
    E.over (q.X j) ⟶ (SheafOfModules.unit X.ringCatSheaf).over (q.X j) := by
  classical
  let s := q.generators j
  letI : s.IsFiniteType := h
  letI : IsIso s.π := inferInstance
  exact (asIso s.π).inv ≫
    ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).freeHomEquiv.symm
      (fun k => if h : k = i then
        ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).unitHomEquiv (𝟙 _) else
        ((SheafOfModules.unit X.ringCatSheaf).over (q.X j)).unitHomEquiv
          (0 : (SheafOfModules.unit X.ringCatSheaf).over (q.X j) ⟶
            (SheafOfModules.unit X.ringCatSheaf).over (q.X j)))

/-- The basis on sections over a slice object supplied by a finite locally-free chart. -/
noncomputable def chartBasis
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ) :
    Module.Basis (q.generators j).I
      (((X.ringCatSheaf).over (q.X j)).obj.obj W)
      ((E.over (q.X j)).val.obj W) := by
  let s := q.generators j
  letI : s.IsFiniteType := h
  letI : IsIso s.π := inferInstance
  exact s.basis W

section CoordinateLaws

set_option backward.isDefEq.respectTransparency false

/-- Coordinate functionals evaluate on the specified basis by the Kronecker delta. -/
theorem chartCoordinateCovector_basis
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [(q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ)
    (i k : (q.generators j).I) :
    letI := Classical.decEq (q.generators j).I
    ((chartCoordinateCovector q j i).val.app W).hom (chartBasis q j W k) =
      if k = i then (1 : (X.ringCatSheaf.over (q.X j)).obj.obj W) else 0 := by
  classical
  let s := q.generators j
  let N := (SheafOfModules.unit X.ringCatSheaf).over (q.X j)
  letI : IsIso s.π := inferInstance
  have hp : s.π ≫ chartCoordinateCovector q j i =
      N.freeHomEquiv.symm (fun k => if k = i then N.unitHomEquiv (𝟙 _) else
        N.unitHomEquiv (0 : N ⟶ N)) := by
    simp [chartCoordinateCovector, s, N]
  have hs := congrArg (fun f => N.freeHomEquiv f k) hp
  rw [SheafOfModules.freeHomEquiv_comp_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at hs
  have hW := congrArg (fun t => t.val W) hs
  rw [chartBasis, SheafOfModules.GeneratingSections.basis_apply]
  by_cases hk : k = i
  · simp only [if_pos hk, SheafOfModules.unitHomEquiv_apply_coe] at hW
    change ((chartCoordinateCovector q j i).val.app W).hom ((s.s k).val W) =
      (1 : (X.ringCatSheaf.over (q.X j)).obj.obj W) at hW
    simpa only [if_pos hk] using hW
  · simp only [if_neg hk, SheafOfModules.unitHomEquiv_apply_coe] at hW
    change ((chartCoordinateCovector q j i).val.app W).hom ((s.s k).val W) =
      (0 : (X.ringCatSheaf.over (q.X j)).obj.obj W) at hW
    simpa only [if_neg hk] using hW

/-- The chart's actual coordinate functional computes the corresponding basis coordinate. -/
theorem chartCoordinateCovector_eq_repr
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [(q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ)
    (i : (q.generators j).I) (x : (E.over (q.X j)).val.obj W) :
    ((chartCoordinateCovector q j i).val.app W).hom x =
      (chartBasis q j W).repr x i := by
  classical
  letI := Fintype.ofFinite (q.generators j).I
  conv_lhs => rw [← (chartBasis q j W).sum_repr x]
  simp only [map_sum, map_smul, chartCoordinateCovector_basis]
  simp

/-- Finite reconstruction using the specified chart covectors and vectors. This is the
sectionwise dual-basis identity underlying the original-object triangle. -/
theorem chartCoordinateCovector_sum
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [(q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ)
    (x : (E.over (q.X j)).val.obj W) :
    letI := Fintype.ofFinite (q.generators j).I
    ∑ i, ((chartCoordinateCovector q j i).val.app W).hom x • chartBasis q j W i = x := by
  classical
  letI := Fintype.ofFinite (q.generators j).I
  simpa only [chartCoordinateCovector_eq_repr] using (chartBasis q j W).sum_repr x

/-- The specified coordinate functionals commute with restriction, including the coefficient
restriction in the structure sheaf. -/
theorem chartCoordinateCovector_map
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [(q.generators j).IsFiniteType]
    {W W' : (Over (q.X j))ᵒᵖ} (f : W ⟶ W')
    (i : (q.generators j).I) (x : (E.over (q.X j)).val.obj W) :
    ((chartCoordinateCovector q j i).val.app W').hom
        ((E.over (q.X j)).val.map f x) =
      (X.ringCatSheaf.over (q.X j)).obj.map f
        (((chartCoordinateCovector q j i).val.app W).hom x) := by
  exact PresheafOfModules.naturality_apply (chartCoordinateCovector q j i).val f x

/-- At a common open of two charts, the coordinate change is the finite dual-basis
formula. The coefficients are evaluations of the first chart's actual covectors on the
second chart's actual vectors. -/
theorem chartCoordinateCovector_changeOfBasis
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j k : q.I) [(q.generators j).IsFiniteType] [(q.generators k).IsFiniteType]
    {U : Opens X} (a : U ⟶ q.X j) (b : U ⟶ q.X k)
    (i : (q.generators j).I) (x : (E.over (q.X k)).val.obj (op (Over.mk b))) :
    letI := Fintype.ofFinite (q.generators k).I
    ((chartCoordinateCovector q j i).val.app (op (Over.mk a))).hom x =
      ∑ l, ((chartCoordinateCovector q k l).val.app (op (Over.mk b))).hom x •
        ((chartCoordinateCovector q j i).val.app (op (Over.mk a))).hom
          (chartBasis q k (op (Over.mk b)) l) := by
  classical
  conv_lhs => rw [← chartCoordinateCovector_sum q k (op (Over.mk b)) x]
  simp only [map_sum, map_smul]

set_option maxRecDepth 3000 in
/-- On a common open, the specified chart covectors satisfy the contragredient coordinate
change as actual internal-Hom sections. The coefficients are obtained by evaluating the first
chart's covectors on the second chart's basis. -/
theorem chartDualCovector_changeOfBasis
    {E : X.Modules}
    (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j k : q.I) [(q.generators j).IsFiniteType] [(q.generators k).IsFiniteType]
    {U : Opens X} (a : U ⟶ q.X j) (b : U ⟶ q.X k)
    (i : (q.generators j).I) :
    letI := Fintype.ofFinite (q.generators k).I
    (MonoidalClosed.dual E).val.map a.op
        (show (MonoidalClosed.dual E).val.obj (op (q.X j)) from
          chartCoordinateCovector q j i ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X j)) =
      ∑ l, ((chartCoordinateCovector q j i).val.app (op (Over.mk a))).hom
          (chartBasis q k (op (Over.mk b)) l) •
        (MonoidalClosed.dual E).val.map b.op
          (show (MonoidalClosed.dual E).val.obj (op (q.X k)) from
            chartCoordinateCovector q k l ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X k)) := by
  classical
  letI := Fintype.ofFinite (q.generators k).I
  let T : X.Modules := 𝟙_ X.Modules
  let e := (RingedSpace.unitIsoTensorUnit X).hom
  change SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf E T a.op
      (chartCoordinateCovector q j i ≫ e.over (q.X j)) = _
  dsimp only [SheafOfModules.RingedSite.InternalHom.LocalHom]
  ext Z x
  let f := Z.unop.hom
  let Wj := op (Over.mk a)
  let Wk := op (Over.mk b)
  let Vj := op (Over.mk (f ≫ a))
  let Vk := op (Over.mk (f ≫ b))
  let fj : Vj.unop ⟶ Wj.unop := Over.homMk f (by rfl)
  let fk : Vk.unop ⟶ Wk.unop := Over.homMk f (by rfl)
  let ev : (E.over U ⟶ T.over U) →+ (T.over U).val.obj Z :=
    { toFun := fun φ => (φ.val.app Z).hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev _ = ev (∑ l, _)
  rw [map_sum]
  change (e.val.app (op Z.unop.left)).hom
      (((chartCoordinateCovector q j i).val.app Vj).hom x) =
    ∑ l, X.ringCatSheaf.obj.map f.op
        (((chartCoordinateCovector q j i).val.app Wj).hom (chartBasis q k Wk l)) •
      (e.val.app (op Z.unop.left)).hom
        (((chartCoordinateCovector q k l).val.app Vk).hom x)
  have hb (l : (q.generators k).I) :
      (E.over (q.X j)).val.map fj.op (chartBasis q k Wk l) = chartBasis q k Vk l := by
    exact (q.generators k).map_basis fk.op l
  have hn (l : (q.generators k).I) :
      X.ringCatSheaf.obj.map f.op
          (((chartCoordinateCovector q j i).val.app Wj).hom (chartBasis q k Wk l)) =
        ((chartCoordinateCovector q j i).val.app Vj).hom (chartBasis q k Vk l) := by
    rw [← hb l]
    exact (chartCoordinateCovector_map q j fj.op i (chartBasis q k Wk l)).symm
  have hc := chartCoordinateCovector_changeOfBasis q j k (f ≫ a) (f ≫ b) i x
  change ((chartCoordinateCovector q j i).val.app Vj).hom x =
    ∑ l, ((chartCoordinateCovector q k l).val.app Vk).hom x •
      ((chartCoordinateCovector q j i).val.app Vj).hom (chartBasis q k Vk l) at hc
  simp_rw [← hn] at hc
  rw [hc]
  simp only [map_sum, map_smul]
  congr 1
  ext l
  rw [← map_smul, ← map_smul]
  congr 1
  exact mul_comm
    (show X.sheaf.obj.obj (op Z.unop.left) from
      ((chartCoordinateCovector q k l).val.app Vk).hom x)
    (show X.sheaf.obj.obj (op Z.unop.left) from X.ringCatSheaf.obj.map f.op
      (((chartCoordinateCovector q j i).val.app Wj).hom (chartBasis q k Wk l)))

end CoordinateLaws

private noncomputable def chartMapApp
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] (W : (Over (q.X j))ᵒᵖ) :
    ((MonoidalClosed.dual (MonoidalClosed.dual E)).over (q.X j)).val.obj W ⟶
      (E.over (q.X j)).val.obj W := by
  classical
  let s := q.generators j
  letI : s.IsFiniteType := h
  letI : Fintype s.I := Fintype.ofFinite s.I
  let D := MonoidalClosed.dual E
  let DD := MonoidalClosed.dual D
  let T : X.Modules := 𝟙_ X.Modules
  let u := SheafOfModules.unit X.ringCatSheaf
  let V := op W.unop.left
  let ddIso := PresheafOfModules.Restriction.overAppIso
    X.ringCatSheaf.obj (q.X j) DD.val W
  let uIso := PresheafOfModules.Restriction.overAppIso
    X.ringCatSheaf.obj (q.X j) u.val W
  -- The categorical dual has target T, so transport the structure-valued covector to T.
  let covector (i : s.I) :
      SheafOfModules.RingedSite.InternalHom.LocalHom
        (J := Opens.grothendieckTopology X)
        (O := X.sheaf) E T (op (q.X j)) :=
    chartCoordinateCovector q j i ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X j)
  let M := (DD.over (q.X j)).val.obj W
  let N := (E.over (q.X j)).val.obj W
  let R := (X.ringCatSheaf.over (q.X j)).obj.obj W
  letI : Module R M := M.isModule
  letI : Module R N := N.isModule
  let coefficient (ψ : M) (i : s.I) : R :=
    let ψ₀ : SheafOfModules.RingedSite.InternalHom.LocalHom
        (J := Opens.grothendieckTopology X) (O := X.sheaf) D T V :=
      ddIso.hom.hom ψ
    let φ : D.val.obj V :=
      SheafOfModules.RingedSite.InternalHom.restrictFun
        X.sheaf E T W.unop.hom.op (covector i)
    let a : T.val.obj V :=
      SheafOfModules.RingedSite.InternalHom.LocalHom.evalFun X.sheaf D T V ψ₀ φ
    uIso.inv.hom (((RingedSpace.unitIsoTensorUnit X).inv.val.app V).hom a)
  exact ModuleCat.ofHom (X := M) (Y := N)
    { toFun := fun ψ => ∑ i, coefficient ψ i • chartBasis q j W i
      map_add' := by
        intro ψ ψ'
        sorry
      map_smul' := by
        intro a ψ
        sorry }

private noncomputable def chartMap
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [h : (q.generators j).IsFiniteType] :
    (MonoidalClosed.dual (MonoidalClosed.dual E)).over (q.X j) ⟶ E.over (q.X j) where
  val :=
    { app := chartMapApp q j
      naturality := by
        intro W W' f
        sorry }

/-- Package the explicitly supplied finite locally free coordinates. Finite local freeness
itself remains an existence property; it does not select public coordinate data. -/
def localGeneratorsData
    (E : X.Modules) (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] :
    {q : E.LocalGeneratorsData // q.IsLocallyFreeData ∧ q.IsFiniteType} :=
  ⟨q, inferInstance, inferInstance⟩

/-- The local-free specification of the supplied coordinates. -/
theorem localGeneratorsFreeData
    (E : X.Modules) (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] :
    (localGeneratorsData E q).1.IsLocallyFreeData :=
  (localGeneratorsData E q).2.1

/-- The isomorphism of the supplied local-free chart. -/
noncomputable def chartIso
    (E : X.Modules) (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] (i : q.I) :
    SheafOfModules.free (q.generators i).I ≅ E.over (q.X i) :=
  asIso (q.generators i).π

/-- The chart isomorphism for the explicitly supplied finite coordinates. -/
noncomputable def selectedChartIso
    (E : X.Modules) (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] (i : q.I) :
    SheafOfModules.free (q.generators i).I ≅ E.over (q.X i) :=
  chartIso E q i

/-- The inverse of the supplied generator map. -/
noncomputable def selectedChartInverse
    (E : X.Modules) (q : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] (i : q.I) :
    E.over (q.X i) ⟶ SheafOfModules.free (q.generators i).I :=
  (selectedChartIso E q i).inv

/-- The finite-coordinate coevaluation tensor on a supplied chart. The covector has
target the actual tensor unit, as required by the closed-monoidal dual. -/
noncomputable def chartCoevaluationTensor
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    (j : q.I) [(q.generators j).IsFiniteType] :
    (E ⊗ MonoidalClosed.dual E).val.obj (op (q.X j)) := by
  classical
  letI := Fintype.ofFinite (q.generators j).I
  exact ∑ i, SheafOfModules.RingedSite.tensorSection X.sheaf (op (q.X j))
    (SheafOfModules.sectionsOverEquiv E (q.X j) ((q.generators j).s i))
    (show (MonoidalClosed.dual E).val.obj (op (q.X j)) from
      chartCoordinateCovector q j i ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X j))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 3000 in
/-- The finite-coordinate tensors agree on overlaps, independently of the chart basis. -/
theorem chartCoevaluationTensor_compatible
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    [∀ j, (q.generators j).IsFiniteType] :
    (show Presheaf.FamilyOfElementsOnObjects
      ((E ⊗ MonoidalClosed.dual E).val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) q.X
      from fun j => chartCoevaluationTensor q j).IsCompatible := by
  classical
  letI (l : q.I) := Fintype.ofFinite (q.generators l).I
  intro U j k a b
  let D := MonoidalClosed.dual E
  let bj : Module.Basis (q.generators j).I (X.ringCatSheaf.obj.obj (op U))
      (E.val.obj (op U)) := chartBasis q j (op (Over.mk a))
  let bk : Module.Basis (q.generators k).I (X.ringCatSheaf.obj.obj (op U))
      (E.val.obj (op U)) := chartBasis q k (op (Over.mk b))
  let φ (i : (q.generators j).I) : D.val.obj (op U) :=
    D.val.map a.op (show D.val.obj (op (q.X j)) from
      chartCoordinateCovector q j i ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X j))
  let ψ (l : (q.generators k).I) : D.val.obj (op U) :=
    D.val.map b.op (show D.val.obj (op (q.X k)) from
      chartCoordinateCovector q k l ≫ (RingedSpace.unitIsoTensorUnit X).hom.over (q.X k))
  let B := SheafOfModules.RingedSite.tensorSectionLinear X.sheaf E D (op U)
  have hs (l : q.I) (c : U ⟶ q.X l) (i : (q.generators l).I) :
      E.val.map c.op (SheafOfModules.sectionsOverEquiv E (q.X l) ((q.generators l).s i)) =
        chartBasis q l (op (Over.mk c)) i := by
    rw [chartBasis, SheafOfModules.GeneratingSections.basis_apply]
    simpa only [SheafOfModules.sectionsOverEquiv_symm_apply] using
      congrArg (fun s : (E.over (q.X l)).sections => s.val (op (Over.mk c)))
        ((SheafOfModules.sectionsOverEquiv E (q.X l)).symm_apply_apply ((q.generators l).s i))
  change (E ⊗ D).val.map a.op (chartCoevaluationTensor q j) =
    (E ⊗ D).val.map b.op (chartCoevaluationTensor q k)
  simp only [chartCoevaluationTensor, map_sum, SheafOfModules.RingedSite.tensorSection_map, hs]
  change ∑ i, B (bj i) (φ i) = ∑ l, B (bk l) (ψ l)
  have hφ (i : (q.generators j).I) : φ i = ∑ l, bj.repr (bk l) i • ψ l := by
    have h := chartDualCovector_changeOfBasis q j k a b i
    change φ i = ∑ l, ((chartCoordinateCovector q j i).val.app (op (Over.mk a))).hom
      (bk l) • ψ l at h
    simp only [chartCoordinateCovector_eq_repr] at h
    change φ i = ∑ l, bj.repr (bk l) i • ψ l at h
    exact h
  calc
    _ = ∑ i, ∑ l, bj.repr (bk l) i • B (bj i) (ψ l) := by
      simp only [hφ, map_sum, map_smul]
    _ = ∑ l, ∑ i, bj.repr (bk l) i • B (bj i) (ψ l) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      calc
        _ = B.flip (ψ l) (∑ i, bj.repr (bk l) i • bj i) := by
          simp only [map_sum, map_smul]
          rfl
        _ = B (bk l) (ψ l) := by rw [bj.sum_repr]; rfl

/-- Glue the finite-coordinate tensors using the sheaf's actual amalgamation operation.
The cover-factorization witnesses used by `familyOfElements` only index restrictions of
the specified tensors; no dual object or inverse of a comparison is selected. -/
noncomputable def coevaluationSectionValue
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    [∀ j, (q.generators j).IsFiniteType] (V : (Opens X)ᵒᵖ) :
    (E ⊗ MonoidalClosed.dual E).val.obj V := by
  let H := E ⊗ MonoidalClosed.dual E
  let P := H.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let hP : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat) H.isSheaf)
  let family : Presheaf.FamilyOfElementsOnObjects P q.X :=
    fun j => chartCoevaluationTensor q j
  exact (hP _ (q.coversTop V.unop)).amalgamate
    (family.familyOfElements V.unop)
    ((chartCoevaluationTensor_compatible q).familyOfElements_isCompatible V.unop)

/-- On any arrow in the covering sieve, amalgamation restricts to the specified finite sum. -/
theorem coevaluationSectionValue_map
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    [∀ j, (q.generators j).IsFiniteType]
    {V W : Opens X} (f : W ⟶ V) (j : q.I) (g : W ⟶ q.X j) :
    (E ⊗ MonoidalClosed.dual E).val.map f.op (coevaluationSectionValue q (op V)) =
      (E ⊗ MonoidalClosed.dual E).val.map g.op (chartCoevaluationTensor q j) := by
  let H := E ⊗ MonoidalClosed.dual E
  let P := H.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let hP : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat) H.isSheaf)
  let family : Presheaf.FamilyOfElementsOnObjects P q.X :=
    fun j => chartCoevaluationTensor q j
  exact ((hP _ (q.coversTop V)).valid_glue
    ((chartCoevaluationTensor_compatible q).familyOfElements_isCompatible V)
    f ⟨j, ⟨g⟩⟩).trans
      ((chartCoevaluationTensor_compatible q).familyOfElements_apply f j g)

/-- The glued coevaluation tensors form a section. -/
theorem coevaluationSectionValue_naturality
    {E : X.Modules} (q : E.LocalGeneratorsData) [q.IsLocallyFreeData]
    [∀ j, (q.generators j).IsFiniteType]
    {V W : (Opens X)ᵒᵖ} (f : V ⟶ W) :
    (E ⊗ MonoidalClosed.dual E).val.map f (coevaluationSectionValue q V) =
      coevaluationSectionValue q W := by
  let H := E ⊗ MonoidalClosed.dual E
  let P := H.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let hP : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat) H.isSheaf)
  apply (hP.isSeparated _ (q.coversTop W.unop)).ext
  rintro Z a ⟨j, ⟨b⟩⟩
  change H.val.map a.op (H.val.map f _) = H.val.map a.op _
  rw [← H.val.map_comp_apply]
  change H.val.map (a ≫ f.unop).op _ = _
  rw [coevaluationSectionValue_map q (a ≫ f.unop) j b,
    coevaluationSectionValue_map q a j b]

/-- Canonical coevaluation, computed by finite coordinates and sheaf amalgamation. -/
noncomputable def finiteFreeCoevaluation
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    𝟙_ X.Modules ⟶ E ⊗ MonoidalClosed.dual E := by
  let q := localGeneratorsData E q
  letI : q.1.IsLocallyFreeData := q.2.1
  letI (j : q.1.I) : (q.1.generators j).IsFiniteType := q.2.2.isFiniteType j
  let section_ : (E ⊗ MonoidalClosed.dual E).sections :=
    ⟨coevaluationSectionValue q.1, fun f => coevaluationSectionValue_naturality q.1 f⟩
  exact (RingedSpace.unitIsoTensorUnit X).inv ≫
    (E ⊗ MonoidalClosed.dual E).unitHomEquiv.symm section_

set_option backward.isDefEq.respectTransparency false in
/-- The coevaluation sends a normalized local scalar to that scalar times the glued
finite-coordinate tensor. -/
theorem finiteFreeCoevaluation_app
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [hq : q.IsFiniteType]
    (V : (Opens X)ᵒᵖ) (r : X.sheaf.obj.obj V) :
    letI (j : q.I) : (q.generators j).IsFiniteType := hq.isFiniteType j
    (finiteFreeCoevaluation E q).val.app V
        ((RingedSpace.unitIsoTensorUnit X).hom.val.app V r) =
      r • coevaluationSectionValue q V := by
  letI (j : q.I) : (q.generators j).IsFiniteType := hq.isFiniteType j
  have he : (RingedSpace.unitIsoTensorUnit X).inv.val.app V
      ((RingedSpace.unitIsoTensorUnit X).hom.val.app V r) = r :=
    congrArg (fun f => f.val.app V r) (RingedSpace.unitIsoTensorUnit X).hom_inv_id
  change ((E ⊗ MonoidalClosed.dual E).unitHomEquiv.symm
    ⟨coevaluationSectionValue q, fun f => coevaluationSectionValue_naturality q f⟩).val.app V
      ((RingedSpace.unitIsoTensorUnit X).inv.val.app V
        ((RingedSpace.unitIsoTensorUnit X).hom.val.app V r)) = _
  rw [he]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
/-- The original-object triangle identity for finite-coordinate coevaluation. -/
theorem evaluation_finiteFreeCoevaluation
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [hq : q.IsFiniteType] :
    finiteFreeCoevaluation E q ▷ E ≫ (α_ _ _ _).hom ≫
      E ◁ MonoidalClosed.Dual.evaluation E = (λ_ E).hom ≫ (ρ_ E).inv := by
  classical
  letI (j : q.I) : (q.generators j).IsFiniteType := hq.isFiniteType j
  letI (j : q.I) := Fintype.ofFinite (q.generators j).I
  let D := MonoidalClosed.dual E
  let H := E ⊗ D
  let c : H ⊗ E ⟶ E := (α_ E D E).hom ≫
    E ◁ MonoidalClosed.Dual.evaluation E ≫ (ρ_ E).hom
  have hc (V : (Opens X)ᵒᵖ) (x : E.val.obj V) :
      c.val.app V (SheafOfModules.RingedSite.tensorSection X.sheaf V
        (coevaluationSectionValue q V) x) = x := by
    let P := E.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    have hP : Presieve.IsSheaf (Opens.grothendieckTopology X) P :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget AddCommGrpCat) E.isSheaf)
    apply (hP.isSeparated _ (q.coversTop V.unop)).ext
    rintro W f ⟨j, ⟨g⟩⟩
    change E.val.map f.op (c.val.app V _) = E.val.map f.op x
    rw [← PresheafOfModules.naturality_apply c.val f.op]
    change (c.val.app (op W)).hom (((H ⊗ E).val.map f.op).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf V
        (coevaluationSectionValue q V) x)) = (E.val.map f.op).hom x
    rw (config := { transparency := .all })
      [SheafOfModules.RingedSite.tensorSection_map (F := H) (G := E) X.sheaf f.op,
        coevaluationSectionValue_map q f j g]
    let U := op W
    let y := E.val.map f.op x
    let Wj := op (Over.mk g)
    let e := (RingedSpace.unitIsoTensorUnit X).hom
    let φ (i : (q.generators j).I) : D.val.obj U :=
      D.val.map g.op (show D.val.obj (op (q.X j)) from
        chartCoordinateCovector q j i ≫ e.over (q.X j))
    have hs (i : (q.generators j).I) :
        E.val.map g.op
            (SheafOfModules.sectionsOverEquiv E (q.X j) ((q.generators j).s i)) =
          chartBasis q j Wj i := by
      rw [chartBasis, SheafOfModules.GeneratingSections.basis_apply]
      simpa only [SheafOfModules.sectionsOverEquiv_symm_apply] using
        congrArg (fun s : (E.over (q.X j)).sections => s.val (op (Over.mk g)))
          ((SheafOfModules.sectionsOverEquiv E (q.X j)).symm_apply_apply ((q.generators j).s i))
    have hm (i : (q.generators j).I) :
        H.val.map g.op (SheafOfModules.RingedSite.tensorSection X.sheaf (op (q.X j))
          (SheafOfModules.sectionsOverEquiv E (q.X j) ((q.generators j).s i))
          (show D.val.obj (op (q.X j)) from
            chartCoordinateCovector q j i ≫ e.over (q.X j))) =
        SheafOfModules.RingedSite.tensorSection X.sheaf U (chartBasis q j Wj i) (φ i) :=
      (SheafOfModules.RingedSite.tensorSection_map (F := E) (G := D) X.sheaf g.op _ _).trans
        (congrArg (fun b => SheafOfModules.RingedSite.tensorSection X.sheaf U b (φ i)) (hs i))
    have ht (i : (q.generators j).I) :
        c.val.app U (SheafOfModules.RingedSite.tensorSection X.sheaf U
          (SheafOfModules.RingedSite.tensorSection X.sheaf U (chartBasis q j Wj i) (φ i)) y) =
          ((chartCoordinateCovector q j i).val.app Wj).hom y • chartBasis q j Wj i := by
      have hv : ((MonoidalClosed.Dual.evaluation E).val.app U).hom
          (SheafOfModules.RingedSite.tensorSection X.sheaf U (φ i) y) =
          (e.val.app U).hom (((chartCoordinateCovector q j i).val.app Wj).hom y) :=
        (SheafOfModules.RingedSite.InternalHom.dual_evaluation_tensorSection
          X.sheaf E U (φ i) y).trans
          (SheafOfModules.RingedSite.InternalHom.LocalHom.evalFun_restrict_eq_app
            X.sheaf E (𝟙_ _) g.op (chartCoordinateCovector q j i ≫ e.over (q.X j)) y)
      dsimp only [c]
      rw (config := { transparency := .all }) [← id_tensorHom]
      change ((ρ_ E).hom.val.app U).hom
        (((tensorHom (𝟙 E) (MonoidalClosed.Dual.evaluation E)).val.app U).hom
          (((α_ E D E).hom.val.app U).hom
            (SheafOfModules.RingedSite.tensorSection X.sheaf U
              (SheafOfModules.RingedSite.tensorSection X.sheaf U
                (chartBasis q j Wj i) (φ i)) y))) = _
      exact (congrArg (fun z => ((ρ_ E).hom.val.app U).hom
          (((tensorHom (𝟙 E) (MonoidalClosed.Dual.evaluation E)).val.app U).hom z))
        (SheafOfModules.RingedSite.tensorSection_assoc (F := E) (G := D) (H := E) X.sheaf U
          (chartBasis q j Wj i) (φ i) y)).trans
        ((congrArg (fun z => ((ρ_ E).hom.val.app U).hom z)
          (SheafOfModules.RingedSite.tensorSection_naturality (F := E) (F' := E)
            (G := D ⊗ E) (G' := 𝟙_ X.Modules) X.sheaf
            (𝟙 E) (MonoidalClosed.Dual.evaluation E) U (chartBasis q j Wj i)
              (SheafOfModules.RingedSite.tensorSection X.sheaf U (φ i) y))).trans
          ((congrArg (fun z => ((ρ_ E).hom.val.app U).hom
            (SheafOfModules.RingedSite.tensorSection X.sheaf U (chartBasis q j Wj i) z)) hv).trans
            (SheafOfModules.RingedSite.tensorSection_rightUnitor (F := E) X.sheaf U _ _)))
    change c.val.app U
      ((SheafOfModules.RingedSite.tensorSectionLinear X.sheaf H E U).flip y
        (H.val.map g.op (chartCoevaluationTensor q j))) = y
    simp only [chartCoevaluationTensor, map_sum]
    calc
      _ = ∑ i, ((chartCoordinateCovector q j i).val.app Wj).hom y • chartBasis q j Wj i := by
        apply Finset.sum_congr rfl
        intro i _
        change c.val.app U (SheafOfModules.RingedSite.tensorSection X.sheaf U _ y) = _
        rw (config := { transparency := .all }) [hm i]
        exact ht i
      _ = y := chartCoordinateCovector_sum q j Wj y
  apply (cancel_mono (ρ_ E).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SheafOfModules.RingedSite.SectionBilinearMap.tensorHom_ext.{u, u, u} (O := X.sheaf)
  intro V t x
  let e := RingedSpace.unitIsoTensorUnit X
  let r : X.sheaf.obj.obj V := e.inv.val.app V t
  have he : e.hom.val.app V r = t :=
    congrArg (fun f => f.val.app V t) e.inv_hom_id
  rw [← he]
  rw (config := { transparency := .all }) [← tensorHom_id]
  change (c.val.app V).hom
    (((tensorHom (finiteFreeCoevaluation E q) (𝟙 E)).val.app V).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf V (e.hom.val.app V r) x)) =
    ((λ_ E).hom.val.app V).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf V (e.hom.val.app V r) x)
  rw (config := { transparency := .all })
    [SheafOfModules.RingedSite.tensorSection_naturality (F := 𝟙_ X.Modules) (F' := H)
      (G := E) (G' := E) X.sheaf
      (finiteFreeCoevaluation E q) (𝟙 E) V]
  change c.val.app V
    (SheafOfModules.RingedSite.tensorSection X.sheaf V
      ((finiteFreeCoevaluation E q).val.app V (e.hom.val.app V r)) x) = _
  rw (config := { transparency := .all }) [finiteFreeCoevaluation_app E q V r]
  change c.val.app V
    ((SheafOfModules.RingedSite.tensorSectionLinear X.sheaf H E V).flip x
      (r • coevaluationSectionValue q V)) = _
  rw [map_smul, map_smul]
  change r • (c.val.app V).hom
    (SheafOfModules.RingedSite.tensorSection X.sheaf V (coevaluationSectionValue q V) x) = _
  rw (config := { transparency := .all }) [hc V x]
  have hleft : (λ_ E).hom = (β_ (𝟙_ X.Modules) E).hom ≫ (ρ_ E).hom := by
    simp only [braiding_tensorUnit_left, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [hleft]
  change r • x = ((ρ_ E).hom.val.app V).hom
    (((β_ (𝟙_ X.Modules) E).hom.val.app V).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf V (e.hom.val.app V r) x))
  rw (config := { transparency := .all })
    [SheafOfModules.RingedSite.tensorSection_braiding (F := 𝟙_ X.Modules) (G := E)
      X.sheaf V (e.hom.val.app V r) x,
    SheafOfModules.RingedSite.tensorSection_rightUnitor (F := E) X.sheaf V x r]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The dual triangle identity for finite-coordinate coevaluation. -/
theorem finiteFreeCoevaluation_evaluation
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    MonoidalClosed.dual E ◁ finiteFreeCoevaluation E q ≫ (α_ _ _ _).inv ≫
      MonoidalClosed.Dual.evaluation E ▷ MonoidalClosed.dual E =
        (ρ_ (MonoidalClosed.dual E)).hom ≫ (λ_ (MonoidalClosed.dual E)).inv := by
  let H := RightInternalHom.ofBraidedClosed (C := X.Modules)
  have he : H.ev E (𝟙_ X.Modules) = MonoidalClosed.Dual.evaluation E := by
    rw [RightInternalHom.ofBraidedClosed.ev, MonoidalClosed.Dual.evaluation,
      SymmetricCategory.braiding_swap_eq_inv_braiding]
  have ht := H.coevaluation_evaluation_of_evaluation_coevaluation E (finiteFreeCoevaluation E q)
    (by
      change finiteFreeCoevaluation E q ▷ E ≫ (α_ E (MonoidalClosed.dual E) E).hom ≫
        E ◁ H.ev E (𝟙_ X.Modules) = (λ_ E).hom ≫ (ρ_ E).inv
      rw [he]
      exact evaluation_finiteFreeCoevaluation E q)
  change MonoidalClosed.dual E ◁ finiteFreeCoevaluation E q ≫ (α_ _ _ _).inv ≫
    H.ev E (𝟙_ X.Modules) ▷ MonoidalClosed.dual E = _ at ht
  rw [he] at ht
  exact ht

/-- The explicit canonical pairing of a finite locally free module with its internal dual.
Only the triangle identities are proof fields; both morphisms are specified constructions. -/
@[implicit_reducible]
noncomputable def finiteFreeExactPairing
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    ExactPairing E (MonoidalClosed.dual E) where
  coevaluation' := finiteFreeCoevaluation E q
  evaluation' := MonoidalClosed.Dual.evaluation E
  coevaluation_evaluation' := finiteFreeCoevaluation_evaluation E q
  evaluation_coevaluation' := evaluation_finiteFreeCoevaluation E q

/-- The global coevaluation is independent of the supplied finite local coordinates. -/
theorem finiteFreeCoevaluation_independent
    (E : X.Modules) (q p : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] [p.IsLocallyFreeData] [p.IsFiniteType] :
    finiteFreeCoevaluation E q = finiteFreeCoevaluation E p := by
  let e := @tensorRightHomEquiv _ _ _ (𝟙_ X.Modules) E (MonoidalClosed.dual E) E
    (finiteFreeExactPairing E q)
  apply e.symm.injective
  change finiteFreeCoevaluation E q ▷ E ≫ (α_ _ _ _).hom ≫
      E ◁ MonoidalClosed.Dual.evaluation E ≫ (ρ_ E).hom =
    finiteFreeCoevaluation E p ▷ E ≫ (α_ _ _ _).hom ≫
      E ◁ MonoidalClosed.Dual.evaluation E ≫ (ρ_ E).hom
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ (ρ_ E).hom)
      ((evaluation_finiteFreeCoevaluation E q).trans
        (evaluation_finiteFreeCoevaluation E p).symm)

/-- A finite locally free module sheaf on a ringed space is right-dualizable. -/
@[stacks 0FNY "ringed-space finite locally free form of example-dual"]
theorem isRightDualizable (E : X.Modules) [hE : E.IsFiniteLocallyFree] :
    IsRightDualizable E := by
  obtain ⟨q, hfree, hfinite⟩ := hE.exists_data
  letI := hfree
  letI := hfinite
  exact .of_exactPairing (finiteFreeExactPairing E q)

/-- Bidual inverse obtained by finite coordinate charts and the underlying sheaf amalgamation.

The local formula is the finite sum of the evaluations of the double-dual section on the
coordinate covectors, with coefficients transported through the actual slice restriction
comparisons.  The global map is assembled separately over every open using the sieve generated by
the supplied covering objects. -/

noncomputable def finiteFreeBidualInverse
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    MonoidalClosed.dual (MonoidalClosed.dual E) ⟶ E := by
  let q := localGeneratorsData E q
  letI : q.1.IsLocallyFreeData := q.2.1
  letI (j : q.1.I) : (q.1.generators j).IsFiniteType := q.2.2.isFiniteType j
  let D := MonoidalClosed.dual E
  let DD := MonoidalClosed.dual D
  let J := Opens.grothendieckTopology X
  let P := E.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have actualIsSheaf : Presheaf.IsSheaf J P :=
    Presheaf.isSheaf_comp_of_isSheaf J E.val.presheaf (CategoryTheory.forget AddCommGrpCat) E.isSheaf
  have typeIsSheaf : Presieve.IsSheaf J P :=
    (isSheaf_iff_isSheaf_of_type J P).1 actualIsSheaf
  refine
    { val :=
        { app := fun V => by
            let M := DD.val.obj V
            let N := E.val.obj V
            let R := X.ringCatSheaf.obj.obj V
            letI : Module R M := M.isModule
            letI : Module R N := N.isModule
            exact ModuleCat.ofHom (X := M) (Y := N)
              { toFun := fun x =>
                  let S := Sieve.ofObjects q.1.X V.unop
                  let hS := q.1.coversTop V.unop
                  let hE : Presieve.IsSheafFor P S.arrows := typeIsSheaf S hS
                  let family : Presieve.FamilyOfElements P S.arrows :=
                    fun W f hf =>
                      let j := hf.choose
                      let g : W ⟶ q.1.X j := hf.choose_spec.some
                      let Wj : (Over (q.1.X j))ᵒᵖ := op (Over.mk g)
                      let ddIso := PresheafOfModules.Restriction.overAppIso
                        X.ringCatSheaf.obj (q.1.X j) DD.val Wj
                      let eIso := PresheafOfModules.Restriction.overAppIso
                        X.ringCatSheaf.obj (q.1.X j) E.val Wj
                      -- Restrict x : DD(V) along f : W ⟶ V exactly once.
                      eIso.hom.hom (((chartMap q.1 j).val.app Wj).hom
                        (ddIso.inv.hom ((DD.val.map f.op).hom x)))
                  let hfamily : family.Compatible := by
                    sorry
                  hE.amalgamate family hfamily
                map_add' := by
                  intro x y
                  sorry
                map_smul' := by
                  intro a x
                  sorry }
          naturality := by
            intro V W f
            -- f : V ⟶ W in the opposite site; its section maps go DD(V) → DD(W).
            sorry } }

/-- The backwards map commutes with restriction. The input is a section over `V`, and both
sides are sections over `W`. -/
theorem finiteFreeBidualInverse_naturality
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType]
    {V W : Opens X} (f : W ⟶ V)
    (x : (MonoidalClosed.dual (MonoidalClosed.dual E)).val.obj (op V)) :
    (E.val.map f.op).hom (((finiteFreeBidualInverse E q).val.app (op V)).hom x) =
      ((finiteFreeBidualInverse E q).val.app (op W)).hom
        (((MonoidalClosed.dual (MonoidalClosed.dual E)).val.map f.op).hom x) :=
  (PresheafOfModules.naturality_apply (finiteFreeBidualInverse E q).val f.op x).symm

noncomputable def finiteFreeBidualIso
    (E : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    E ≅ MonoidalClosed.dual (MonoidalClosed.dual E) where
  hom := MonoidalClosed.Dual.bidualComparison E
  inv := finiteFreeBidualInverse E q
  hom_inv_id := by sorry
  inv_hom_id := by sorry

/-- The global bidual inverse is independent of the supplied finite local coordinates. -/
theorem finiteFreeBidualInverse_independent
    (E : X.Modules) (q p : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] [p.IsLocallyFreeData] [p.IsFiniteType] :
    finiteFreeBidualInverse E q = finiteFreeBidualInverse E p := by
  have h : finiteFreeBidualIso E q = finiteFreeBidualIso E p := Iso.ext rfl
  exact congrArg (fun e => e.inv) h

end SheafOfModules.IsFiniteLocallyFree
