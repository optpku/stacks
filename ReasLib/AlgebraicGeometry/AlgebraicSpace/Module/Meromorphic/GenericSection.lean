module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.UnitDenominators
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.ResidualConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Pullback.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Regular
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # A genuine ordinary generic vector and meromorphic section

At an ordinary residue point p, the actual pulled-back module on Spec K
has a terminal chart. Its sections there form its K-fibre through the
canonical Spec–Γ ring map. Evaluate actual meromorphic pullback at that
chart, contract its unit denominators, then invert that specified generic
restriction. No geometric/separable closure or chosen section is used.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.Limits
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.GenericSection

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

def fieldChart (p : FieldValuedPoint X) : smallEtaleSite (ofOver p.overObj) :=
  smallEtaleSite.mk (U := p.overObj) (𝟙 (ofOver p.overObj))

def fieldModule (p : FieldValuedPoint X) (F : X.Modules) : (ofOver p.overObj).Modules :=
  (Modules.pullback p.hom).obj F

/-- The ordinary K-fibre is the actual terminal-chart module, restricting
coefficients by K → Γ(Spec K,O). The carrier remains in universe u. -/
def fibre (p : FieldValuedPoint X) (F : X.Modules) : ModuleCat.{u} p.K :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of p.K)).inv.hom).obj
    ((fieldModule p F).val.obj (op (fieldChart p)))

/-- The top-open chart used by scheme restriction maps to the original field chart
by the inclusion of the top open. Its inverse is the inverse of that scheme isomorphism. -/
def fieldChartTopIso (p : FieldValuedPoint X) :
    Modules.RestrictToScheme.siteObject p.overObj ⊤ ≅ fieldChart p :=
  MorphismProperty.CostructuredArrow.isoMk (Over.isoMk p.overObj.left.topIso rfl)
    trivial trivial (by change _ ≫ 𝟙 _ = _; rfl)

/-- The chart inclusion acts on coefficients by the ring map used by scheme restriction. -/
theorem fieldChartTopIso_appTop (p : FieldValuedPoint X) :
    (fieldChartTopIso p).hom.left.left.appTop =
      (Scheme.restrictFunctorΓ (X := p.overObj.left)).inv.app (op ⊤) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the terminal-chart value to the top-open value of the scheme module. -/
def fieldChartTopHom (p : FieldValuedPoint X) (M : (ofOver p.overObj).Modules) :
    M.val.obj (op (fieldChart p)) ⟶
      ((Modules.restrictToScheme p.overObj).obj M).val.obj (op ⊤) :=
  M.val.map (fieldChartTopIso p).hom.op

/-- Top-open sections of the scheme restriction of the pulled-back module,
with the original Spec–Γ scalar comparison. -/
abbrev fieldSchemeSections (p : FieldValuedPoint X) (F : X.Modules) : ModuleCat.{u} p.K :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of p.K)).inv.hom).obj
    (((Modules.restrictToScheme p.overObj).obj (fieldModule p F)).val.obj (op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- Compare the fibre with the corresponding scheme module by restricting along
the top-open inclusion, with inverse induced by the reverse chart map. -/
def fibreSchemeSectionsEquiv (p : FieldValuedPoint X) (F : X.Modules) :
    fibre p F ≃ₗ[p.K] fieldSchemeSections p F := by
  let f : fibre p F ⟶ fieldSchemeSections p F :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of p.K)).inv.hom).map
      (fieldChartTopHom p (fieldModule p F))
  let e : fibre p F ≃+ fieldSchemeSections p F :=
    ((fieldModule p F).val.presheaf.mapIso (fieldChartTopIso p).op).addCommGroupIsoToAddEquiv
  exact
    { toFun := f.hom
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := f.hom.map_add
      map_smul' := f.hom.map_smul }

/-- The forward comparison restricts the given section to the top-open chart. -/
@[simp]
theorem fibreSchemeSectionsEquiv_apply (p : FieldValuedPoint X) (F : X.Modules)
    (x : fibre p F) :
    fibreSchemeSectionsEquiv p F x =
      (Modules.RestrictToScheme.sectionEquiv p.overObj (fieldModule p F) ⊤).symm
        ((fieldModule p F).val.map (fieldChartTopIso p).hom.op x) := rfl

/-- The reverse comparison restricts along the inverse top-open chart map. -/
@[simp]
theorem fibreSchemeSectionsEquiv_symm_apply (p : FieldValuedPoint X) (F : X.Modules)
    (x : fieldSchemeSections p F) :
    (fibreSchemeSectionsEquiv p F).symm x =
      (fieldModule p F).val.map (fieldChartTopIso p).inv.op
        (Modules.RestrictToScheme.sectionEquiv p.overObj (fieldModule p F) ⊤ x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- All regular denominators on schemes étale over a field are units.
This uses the actual regular-function definition, including disconnected charts. -/
theorem field_denominators_units (p : FieldValuedPoint X)
    (U : (smallEtaleSite (ofOver p.overObj))ᵒᵖ)
    (d : (regularStructureSections (ofOver p.overObj)).obj U) :
    IsUnit (d : (commStructureSheafLift (ofOver p.overObj)).obj.obj U) := by
  let T := U.unop.left.left
  have hd : Scheme.IsRegularStructureSection (X := T) d.val.down := d.property
  have hu : IsUnit d.val.down := by
    apply T.toRingedSpace.isUnit_of_isUnit_germ
    intro x hx
    let y := Points.mapOfOver U.unop.hom x
    let t : Spec (.of p.K) := (ofOver.pointsEquiv p.overObj).symm y
    have ht : t ∈ _root_.genericPoints p.overObj.left := by
      change t ∈ _root_.genericPoints (Spec (.of p.K))
      rw [_root_.genericPoints_eq_singleton]
      change t = genericPoint (Spec (.of p.K))
      exact Subsingleton.elim _ _
    have hy : localRingDimAt y = 0 := by
      simpa only [t, Equiv.apply_symm_apply] using
        (localRingDimAt_eq_zero_iff_mem_genericPoints_ofOver p.overObj t).mpr ht
    have hdim := localRingDimAt_eq_ringKrullDim_stalk U.unop.hom
      (U.unop.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.unop.left)) x rfl
    letI : Ring.KrullDimLE 0 (T.presheaf.stalk x) :=
      Ring.krullDimLE_iff.mpr (by rw [← hdim]; exact hy.le)
    have hr := (RingedSpace.isRegularStructureSection_iff_stalkwise
      (X := T.toRingedSpace) d.val.down).mp hd x
    apply (le_isUnit_iff_zero_notMem.mpr
      (zero_notMem_nonZeroDivisors (M₀ := T.presheaf.stalk x)))
    exact mem_nonZeroDivisors_iff_left.mpr fun a ha ↦ hr.right_eq_zero_of_smul ha
  exact hu.map ULift.ringEquiv.symm.toRingHom

def evaluate (p : FieldValuedPoint X) (F : X.Modules)
    (s : meromorphicSections (ofOver p.overObj) (fieldModule p F)) : fibre p F :=
  ((UnitDenominators.sheafEvaluation (ofOver p.overObj) (fieldModule p F)
    (field_denominators_units p)).app (op (fieldChart p))
      (s.val (op (fieldChart p)))).down

def alongPoint (p : FieldValuedPoint X) [PullbacksMeromorphicFunctionsDefined p.hom]
    (F : X.Modules) (s : meromorphicSections X F) : fibre p F :=
  evaluate p F (Pullback.pullback p.hom F s)

open TopologicalSpace in
private def topNeighborhoodIsTerminal {Y : TopCat.{u}} [Subsingleton Y] (x : Y) :
    IsTerminal (op (⟨⊤, trivial⟩ : OpenNhds x)) := by
  refine IsTerminal.ofUniqueHom (fun U ↦ ?_) (fun U f ↦ Subsingleton.elim _ _)
  apply Quiver.Hom.op
  exact homOfLE (show (⊤ : Opens Y) ≤ U.unop.1 from
    fun y _ ↦ (Subsingleton.elim x y) ▸ U.unop.2)

open TopologicalSpace in
/-- At a point of a singleton space, the top-open value computes the stalk colimit. -/
private def singletonGermIso {Y : TopCat.{u}} [Subsingleton Y]
    {C : Type (u + 1)} [Category.{u} C] [HasColimits.{u} C]
    (F : Y.Presheaf C) (x : Y) : F.obj (op ⊤) ≅ F.stalk x :=
  IsColimit.coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (topNeighborhoodIsTerminal x) ((OpenNhds.inclusion x).op ⋙ F))
    (colimit.isColimit _)

set_option backward.isDefEq.respectTransparency false in
private theorem specSections_rank_eq_stalk {K : Type u} [Field K] (A : (Spec (.of K)).Modules) :
    Module.rank K ((ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of K)).inv.hom).obj
      (A.val.obj (op ⊤))) =
      Module.rank (Spec (.of K)).functionField
        (RingedSpace.stalkModuleCat A (genericPoint (Spec (.of K)))) := by
  let T := Spec (.of K)
  let x : T := genericPoint T
  let α : K →+* T.presheaf.stalk x :=
    (T.presheaf.Γgerm x).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let M := (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of K)).inv.hom).obj
    (A.val.obj (op ⊤))
  let e : M ≃+ RingedSpace.stalkModuleCat A x :=
    (singletonGermIso A.val.presheaf x).addCommGroupIsoToAddEquiv
  have hα : Function.Bijective α := by
    exact (ConcreteCategory.bijective_of_isIso (singletonGermIso T.presheaf x).hom).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)
  have hsmul (r : K) (s :
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of K)).inv.hom).obj
        (A.val.obj (op ⊤))) :
      e (r • s) = α r • e s := by
    exact PresheafOfModules.germ_smul A.val x ⊤ trivial
      ((Scheme.ΓSpecIso (.of K)).inv.hom r) s
  exact rank_eq_of_equiv_equiv α e hα hsmul

private theorem rank_eq_of_module_isIso {k : Type u} [Field k] {A B : ModuleCat.{u} k}
    (f : A ⟶ B) [IsIso f] : Module.rank k A = Module.rank k B := by
  have hf := ConcreteCategory.bijective_of_isIso f
  exact (f.hom.rank_le_of_injective hf.1).antisymm (f.hom.rank_le_of_surjective hf.2)

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of an invertible module at any field-valued point has rank one.
After pullback and restriction, the tensor of the two ordinary stalks has rank
one by the comparison maps and the given tensor inverse. -/
theorem rank_fibre_of_isInvertible (p : FieldValuedPoint X) (L : X.Modules) [isInvertibleObject L] :
    Module.rank p.K (fibre p L) = 1 := by
  let T := Spec (.of p.K)
  let x : T := genericPoint T
  let W := Modules.restrictToScheme p.overObj
  let H := RingedSpace.stalkModuleFunctor (X := T.toRingedSpace) x
  let P := Modules.pullback p.hom
  obtain ⟨N, ⟨e⟩, ⟨e'⟩⟩ := (isInvertibleObject.iff_exists_tensorInverse L).mp inferInstance
  haveI : isInvertibleObject N :=
    (isInvertibleObject.iff_exists_tensorInverse N).mpr ⟨L, ⟨e'⟩, ⟨e⟩⟩
  let A := P.obj L
  let B := P.obj N
  haveI : A.IsQuasicoherent := Modules.pullback_isQuasicoherent p.hom L
  haveI : B.IsQuasicoherent := Modules.pullback_isQuasicoherent p.hom N
  haveI : IsIso (Modules.restrictTensorLax A B) := Modules.restrictTensorLax_isIso A B
  let V := H.obj (W.obj A)
  let V' := H.obj (W.obj B)
  let lhs : V ⊗ V' ⟶ H.obj (W.obj (A ⊗ B)) :=
    (RingedSpace.Tensor.Stalk.comparisonIso (W.obj A) (W.obj B) x).inv ≫
      H.map (Modules.restrictTensorLax A B)
  haveI : IsIso lhs := by dsimp only [lhs]; infer_instance
  let τ := Modules.DirectTensorComparison.pullbackTensor p.hom L N
  haveI : IsIso τ := (Modules.PullbackTensor.tensorIso p.hom L N).isIso_hom
  let rhs : H.obj (W.obj (P.obj (L ⊗ N))) ⟶ H.obj (W.obj (A ⊗ B)) :=
    H.map (W.map τ)
  haveI : IsIso rhs := by dsimp only [rhs]; infer_instance
  haveI : IsIso (IdealSubobject.pullbackUnit p.hom) :=
    (Modules.PullbackTensor.structureUnitPullbackIso p.hom).isIso_hom
  let U := H.obj (SheafOfModules.unit T.ringCatSheaf)
  let fromUnit : U ⟶ H.obj (W.obj (SheafOfModules.unit (structureSheaf (ofOver p.overObj)))) :=
    H.map (Modules.RestrictToScheme.unitMap p.overObj)
  haveI : IsIso (Modules.RestrictToScheme.unitMap p.overObj) :=
    Modules.RestrictToScheme.unitMap_isIso p.overObj
  haveI : IsIso fromUnit := Functor.map_isIso H (Modules.RestrictToScheme.unitMap p.overObj)
  let toUnit : H.obj (W.obj (P.obj (L ⊗ N))) ⟶
      H.obj (W.obj (SheafOfModules.unit (structureSheaf (ofOver p.overObj)))) :=
    H.map (W.map (P.map e.hom)) ≫
      H.map (W.map (P.map (Modules.PullbackTensor.structureUnitIso X).inv)) ≫
      H.map (W.map (IdealSubobject.pullbackUnit p.hom))
  haveI : IsIso toUnit := by dsimp only [toUnit]; infer_instance
  have hTensorRank : Module.rank T.functionField (V ⊗ V' : ModuleCat T.functionField) = 1 :=
    calc
      _ = Module.rank T.functionField (H.obj (W.obj (A ⊗ B))) :=
        rank_eq_of_module_isIso lhs
      _ = Module.rank T.functionField (H.obj (W.obj (P.obj (L ⊗ N)))) :=
        (rank_eq_of_module_isIso rhs).symm
      _ = Module.rank T.functionField (H.obj (W.obj
          (SheafOfModules.unit (structureSheaf (ofOver p.overObj))))) :=
        rank_eq_of_module_isIso toUnit
      _ = Module.rank T.functionField U := (rank_eq_of_module_isIso fromUnit).symm
      _ = 1 := ((RingedSpace.unitStalkLinearEquiv (X := T.toRingedSpace) x).rank_eq).trans
        (CommSemiring.rank_self T.functionField)
  change Module.rank T.functionField (TensorProduct T.functionField V V') = 1 at hTensorRank
  rw [rank_tensorProduct'] at hTensorRank
  have hV : Module.rank T.functionField V ≠ 0 := by
    intro h
    simp [h] at hTensorRank
  have hV' : Module.rank T.functionField V' ≠ 0 := by
    intro h
    simp [h] at hTensorRank
  have hRank : Module.rank T.functionField V = 1 :=
    ((mul_eq_one_iff_of_one_le (Cardinal.one_le_iff_ne_zero.mpr hV)
      (Cardinal.one_le_iff_ne_zero.mpr hV')).mp hTensorRank).1
  exact (fibreSchemeSectionsEquiv p L).rank_eq.trans ((specSections_rank_eq_stalk (W.obj A)).trans hRank)

section Coordinates
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

/-- Sum the finitely supported coordinates in the usual chosen vector-space basis. -/
def coordinateSum : V →ₗ[k] k :=
  (Finsupp.lsum k fun _ : Module.Free.ChooseBasisIndex k V ↦ (LinearMap.id : k →ₗ[k] k)).comp
    (Module.Free.chooseBasis k V).repr.toLinearMap

/-- Scale the finite sum of the vectors of the chosen basis. -/
def scaleBasisSum (a : k) : V :=
  a • ∑ᶠ i, Module.Free.chooseBasis k V i

/-- With exactly one basis vector, summing coordinates and scaling the basis sum are inverse. -/
theorem coordinateSum_inverse_laws (h : Module.rank k V = 1) :
    Function.LeftInverse (scaleBasisSum (k := k) (V := V)) (coordinateSum (V := V)) ∧
      Function.RightInverse (scaleBasisSum (k := k) (V := V)) (coordinateSum (V := V)) := by
  let b := Module.Free.chooseBasis k V
  obtain ⟨hι⟩ := b.nonempty_unique_index_of_finrank_eq_one (Module.rank_eq_one_iff_finrank_eq_one.mp h)
  letI := hι
  have hmap (v : V) : coordinateSum v = b.repr v default := by
    change Finsupp.lsum k (fun _ ↦ (LinearMap.id : k →ₗ[k] k)) (b.repr v) = b.repr v default
    have hv : b.repr v = Finsupp.single default (b.repr v default) := by
      apply Finsupp.ext
      intro i
      rw [Unique.eq_default i, Finsupp.single_eq_same]
    conv_lhs => rw [hv]
    rw [Finsupp.lsum_single]
    rfl
  have hinv (r : k) : scaleBasisSum r = r • b default := by
    simp [scaleBasisSum, b, finsum_unique]
  constructor
  · intro v
    rw [hmap, hinv]
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    rw [Unique.eq_default i]
    simp
  · intro r
    rw [hinv, hmap]
    simp

end Coordinates

variable (X) [AlgebraicSpace.IsIntegral X] [AlgebraicSpace.IsQuasiSeparated X]
    {η : Points X} (hη : η ∈ genericPoints X)

/-- The explicit equalizer-field point, not a choice from the decency
existence theorem. In the original Chern target quasi-separatedness follows
from the good-space structure map; it is not a new statement assumption. -/
def point : FieldValuedPoint X := ResidualPoint.point X η

include hη in
set_option backward.isDefEq.respectTransparency false in
theorem generic_denominators : PullbacksMeromorphicFunctionsDefined (point X (η := η)).hom := by
  letI : AlgebraicSpace.IsDecent X := ResidualPoint.decent X
  apply pullbacksMeromorphicFunctionsDefined_of_weakAss_mapsTo_codimZero
  intro x hx
  let p := point X (η := η)
  letI : Subsingleton p.overObj.left :=
    inferInstanceAs (Subsingleton (Spec (.of p.K)))
  let q : FieldValuedPoint (ofOver p.overObj) :=
    FieldValuedPoint.of p.K p.structureHom (𝟙 _)
  have heq : x = Points.mk q :=
    (ofOver.pointsEquiv p.overObj).symm.injective (Subsingleton.elim _ _)
  rw [heq, Points.map_mk]
  have hqp : q.map p.hom = p := by
    change FieldValuedPoint.of p.K p.structureHom ((𝟙 _) ≫ p.hom) = p
    rw [Category.id_comp]
    rfl
  change Points.mk (q.map p.hom) ∈ codimZeroPoints X
  rw [hqp]
  exact mem_genericPoints_iff_mem_codimZeroPoints.mp
    ((ResidualPoint.point_class X η).symm ▸ hη)

def restrict (F : X.Modules) (s : meromorphicSections X F) : fibre (point X (η := η)) F := by
  -- Local instance justification (proof-local temporary data): Nonzero denominators stay invertible at the supplied generic point hη, enabling evaluation of the explicit fractions there.
  letI := generic_denominators X hη
  exact alongPoint (point X) F s

/-- Stacks 71.10.8: actual total fractions of a quasi-coherent module
restrict bijectively to its ordinary generic fibre. This is the specific
map defined above, not an arbitrary isomorphism. -/
theorem restrict_bijective (F : X.Modules) [F.IsQuasicoherent] :
    Function.Bijective (restrict X hη F) := by
  sorry

/-- The specified generic restriction as a morphism of types. The lift only
matches the universe of the meromorphic sheaf; its value is the existing `restrict`. -/
def restrictionHom (F : X.Modules) :
    meromorphicSections X F ⟶ ULift.{u + 1} (fibre (point X (η := η)) F) :=
  TypeCat.ofHom fun s ↦ ⟨restrict X hη F s⟩

/-- Invertibility of the specified restriction, with its proof obligation
located at `restrict_bijective`, rather than an existence of an unrelated isomorphism. -/
theorem restrictionHom_isIso (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (restrictionHom X hη F) := by
  apply (isIso_iff_bijective (restrictionHom X hη F)).mpr
  constructor
  · intro s t h
    exact (restrict_bijective X hη F).1 (congrArg ULift.down h)
  · rintro ⟨v⟩
    obtain ⟨s, hs⟩ := (restrict_bijective X hη F).2 v
    exact ⟨s, congrArg ULift.up hs⟩

/-- Invert only the given restriction morphism. Its named invertibility
certificate still carries the local total-fraction comparison proof debt. -/
def restrictionIso (F : X.Modules) [F.IsQuasicoherent] :
    meromorphicSections X F ≅ ULift.{u + 1} (fibre (point X (η := η)) F) := by
  letI := restrictionHom_isIso X hη F
  exact asIso (restrictionHom X hη F)

def restrictionEquiv (F : X.Modules) [F.IsQuasicoherent] :
    meromorphicSections X F ≃ fibre (point X (η := η)) F :=
  (restrictionIso X hη F).toEquiv.trans
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem restrictionEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (s : meromorphicSections X F) :
    restrictionEquiv X hη F s = restrict X hη F s := rfl

/-- The extension is the unique inverse of the actual generic restriction. -/
def restrictionInverse (F : X.Modules) [F.IsQuasicoherent]
    (v : fibre (point X (η := η)) F) : meromorphicSections X F :=
  (restrictionIso X hη F).inv ⟨v⟩

@[simp]
theorem restrictionEquiv_symm_apply (F : X.Modules) [F.IsQuasicoherent]
    (v : fibre (point X (η := η)) F) :
    (restrictionEquiv X hη F).symm v = restrictionInverse X hη F v := rfl

@[simp]
theorem restrict_restrictionInverse (F : X.Modules) [F.IsQuasicoherent]
    (v : fibre (point X (η := η)) F) :
    restrict X hη F (restrictionInverse X hη F v) = v :=
  (restrictionEquiv X hη F).apply_symm_apply v

@[simp]
theorem restrictionInverse_restrict (F : X.Modules) [F.IsQuasicoherent]
    (s : meromorphicSections X F) :
    restrictionInverse X hη F (restrict X hη F s) = s :=
  (restrictionEquiv X hη F).symm_apply_apply s

theorem eq_restrictionInverse_iff (F : X.Modules) [F.IsQuasicoherent]
    (s : meromorphicSections X F) (v : fibre (point X (η := η)) F) :
    s = restrictionInverse X hη F v ↔ restrict X hη F s = v := by
  constructor
  · rintro rfl
    exact restrict_restrictionInverse X hη F v
  · intro h
    rw [← h, restrictionInverse_restrict]

variable (L : X.Modules) [isInvertibleObject L]

theorem line_quasicoherent : L.IsQuasicoherent := by infer_instance

theorem fibre_rank_one : Module.rank (point X (η := η)).K (fibre (point X (η := η)) L) = 1 :=
  rank_fibre_of_isInvertible (point X) L

/-- Sum the coefficients in the chosen basis of the fibre. The reverse map
scales the sum of the basis vectors. Rank one supplies their inverse laws. -/
def coordinates : fibre (point X (η := η)) L ≃ₗ[(point X (η := η)).K] (point X (η := η)).K where
  __ := coordinateSum
  invFun := scaleBasisSum
  left_inv := (coordinateSum_inverse_laws (fibre_rank_one X L)).1
  right_inv := (coordinateSum_inverse_laws (fibre_rank_one X L)).2

def vector : fibre (point X (η := η)) L := (coordinates X L).symm 1

theorem vector_ne_zero : vector X (η := η) L ≠ 0 := by
  intro h
  have hv := congrArg (coordinates X L) h
  simp only [vector, LinearEquiv.apply_symm_apply, map_zero] at hv
  exact one_ne_zero hv

def sectionValue : meromorphicSections X L := by
  -- Local instance justification (proof-local temporary data): Use quasi-coherence of the given invertible module L to apply the genuine generic-fibre restriction equivalence.
  letI := line_quasicoherent X L
  exact restrictionInverse X hη L (vector X L)

theorem restrict_sectionValue : restrict X hη L (sectionValue X hη L) = vector X L := by
  -- Local instance justification (proof-local temporary data): Use quasi-coherence of the given invertible module L to apply the genuine generic-fibre restriction equivalence.
  letI := line_quasicoherent X L
  exact restrict_restrictionInverse X hη L (vector X L)

theorem regular_of_nonzero (s : meromorphicSections X L) (hs : restrict X hη L s ≠ 0) :
    IsRegularMeromorphicSection X L s := by
  sorry

theorem sectionValue_regular : IsRegularMeromorphicSection X L (sectionValue X hη L) := by
  apply regular_of_nonzero X hη L
  rw [restrict_sectionValue]
  exact vector_ne_zero X L

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.GenericSection
