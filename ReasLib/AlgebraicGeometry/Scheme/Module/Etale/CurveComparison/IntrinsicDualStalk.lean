module

import all ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteCoefficientRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsStalkEvaluation

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualIntrinsicDualStalk

open scoped ModuleCat.Algebra
variable {K : Type u} [Field K] [hclosed : IsAlgClosed K]
variable (X : SchemeOverField K) [ConnectedSpace X.left] (xbar : GeometricPoint X.left)
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable [X.left.smallEtaleTopology.HasSheafCompose (ActualFiniteCoefficient.modules Λ)]
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify X.left.smallEtaleTopology
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]

-- Use the supplied sheafification and the pointwise kernel construction directly.
local instance : HasWeakSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  HasSheafify.isRightAdjoint

local instance {A B : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (f : A ⟶ B) : HasKernel f := by
  letI : HasLimitsOfShape WalkingParallelPair AddCommGrpCat.{u + 1} :=
    AddCommGrpCat.hasLimitsOfShape
  letI : HasLimitsOfShape WalkingParallelPair
      (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
      (sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})
  exact HasLimitsOfShape.has_limit (parallelPair f 0)

local instance (n : ℕ) :
    HasLimit (parallelPair (Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n) 0) :=
  ActualRootsStalk.rootsSheaf_hasLimit X.left n

local instance : LocallySmall.{u} X.left.Etale := locallySmall_self _

/-- The ground-field embedding is read from the geometric point's actual
structure morphism, using the affine global-sections counits. -/
def fieldMap : K →+* xbar.K :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    Scheme.Γ.map (xbar.hom ≫ X.hom).op ≫
    (Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom).hom

/-- Actual extension of roots along the field embedding. -/
def rootsMap (n : ℕ) : Additive (rootsOfUnity n K) →+ Additive (rootsOfUnity n xbar.K) :=
  (restrictRootsOfUnity (fieldMap X xbar) n).toAdditive

omit [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
include hclosed in
/-- Over an algebraically closed ground field all roots already belong to K. -/
theorem rootsMap_bijective (n : ℕ) (hpos : 0 < n) : Function.Bijective (rootsMap X xbar n) := by
  let f := fieldMap X xbar
  constructor
  · intro z w h
    apply Additive.toMul.injective
    apply rootsOfUnity.coe_injective
    apply f.injective
    exact congrArg (fun t : Additive (rootsOfUnity n xbar.K) => t.toMul.val.val) h
  · intro z
    letI : NeZero n := ⟨Nat.ne_of_gt hpos⟩
    have hz : z.toMul.val.val ^ n = 1 :=
      (mem_rootsOfUnity' n z.toMul.val).mp z.toMul.property
    have hroot : ((Polynomial.X ^ n - Polynomial.C (1 : K)).map f).IsRoot
        z.toMul.val.val := by
      simpa [Polynomial.IsRoot, hz]
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C (1 : K))).mem_range_of_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hpos (1 : K)) hroot
    have hpow : a ^ n = 1 := f.injective (by simpa only [map_pow, map_one, ha] using hz)
    refine ⟨Additive.ofMul (rootsOfUnity.mkOfPowEq a hpow), ?_⟩
    apply Additive.toMul.injective
    apply rootsOfUnity.coe_injective
    exact ha

/-- Recover a ground-field value by summing the roots of `T^n - 1`
whose image is the specified value. This finite formula does not select
a preimage from an existence or bijectivity theorem. -/
def rootsPreimageValue (n : ℕ) (z : Additive (rootsOfUnity n xbar.K)) : K := by
  classical
  exact ∑ a ∈ Polynomial.nthRootsFinset n (1 : K),
    if fieldMap X xbar a = z.toMul.val.val then a else 0

omit hclosed [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
@[simp]
theorem rootsPreimageValue_rootsMap (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n K)) :
    rootsPreimageValue X xbar n (rootsMap X xbar n z) = z.toMul.val.val := by
  classical
  have hz : z.toMul.val.val ^ n = 1 :=
    (mem_rootsOfUnity' n z.toMul.val).mp z.toMul.property
  unfold rootsPreimageValue
  change (∑ a ∈ Polynomial.nthRootsFinset n (1 : K),
    if fieldMap X xbar a = fieldMap X xbar z.toMul.val.val then a else 0) = _
  simp only [(fieldMap X xbar).injective.eq_iff]
  rw [Finset.sum_eq_single z.toMul.val.val]
  · simp
  · intro b hb hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot ((Polynomial.mem_nthRootsFinset hpos 1).mpr hz))

omit [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
include hclosed in
theorem rootsPreimageValue_pow (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n xbar.K)) :
    rootsPreimageValue X xbar n z ^ n = 1 := by
  obtain ⟨a, rfl⟩ := (rootsMap_bijective X xbar n hpos).surjective z
  rw [rootsPreimageValue_rootsMap X xbar n hpos]
  exact (mem_rootsOfUnity' n a.toMul.val).mp a.toMul.property

/-- The inverse to extension of roots is the finite root-sum formula.
Algebraic closedness is used only to prove that its value is a root. -/
def rootsInverse (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n xbar.K)) : Additive (rootsOfUnity n K) :=
  letI : NeZero n := ⟨Nat.ne_of_gt hpos⟩
  Additive.ofMul (rootsOfUnity.mkOfPowEq (rootsPreimageValue X xbar n z)
    (rootsPreimageValue_pow X xbar n hpos z))

omit [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
@[simp]
theorem rootsInverse_rootsMap (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n K)) :
    rootsInverse X xbar n hpos (rootsMap X xbar n z) = z := by
  apply Additive.toMul.injective
  apply rootsOfUnity.coe_injective
  exact rootsPreimageValue_rootsMap X xbar n hpos z

omit [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
@[simp]
theorem rootsMap_rootsInverse (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n xbar.K)) :
    rootsMap X xbar n (rootsInverse X xbar n hpos z) = z := by
  obtain ⟨a, rfl⟩ := (rootsMap_bijective X xbar n hpos).surjective z
  rw [rootsInverse_rootsMap]

def rootsEquiv (n : ℕ) (hpos : 0 < n) :
    Additive (rootsOfUnity n K) ≃+ Additive (rootsOfUnity n xbar.K) :=
  { rootsMap X xbar n with
    invFun := rootsInverse X xbar n hpos
    left_inv := rootsInverse_rootsMap X xbar n hpos
    right_inv := rootsMap_rootsInverse X xbar n hpos }

omit [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
@[simp]
theorem rootsEquiv_symm_apply (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n xbar.K)) :
    (rootsEquiv X xbar n hpos).symm z = rootsInverse X xbar n hpos z := rfl

omit hclosed [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
/-- Units-sheaf sections have the actual objectwise units carrier. -/
private theorem unitsSectionObject_native (Y : Scheme.{u})
    (𝒪 : Sheaf Y.smallEtaleTopology CommRingCat.{u + 1}) (U : Y.Etaleᵒᵖ) :
    (Sheaf.unitsAddSheaf 𝒪).obj.obj U =
      AddCommGrpCat.of (Additive (𝒪.obj.obj U)ˣ) := rfl

/-- The units-section equality for an arbitrary ring sheaf on the small étale site. -/
theorem unitsSectionObjectForSheaf (Y : Scheme.{u})
    (𝒪 : Sheaf Y.smallEtaleTopology CommRingCat.{u + 1}) (U : Y.Etaleᵒᵖ) :
    (Sheaf.unitsAddSheaf 𝒪).obj.obj U =
      AddCommGrpCat.of (Additive (𝒪.obj.obj U)ˣ) := by
  exact unitsSectionObject_native Y 𝒪 U

omit hclosed [ConnectedSpace X.left]
    [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}] in
/-- The native units representation, read only in this equality's proof. -/
theorem unitsSectionObject (U : X.left.Etaleᵒᵖ) :
    (Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left)).obj.obj U =
      AddCommGrpCat.of (Additive ((smallCommStructureSheaf .etale X.left).obj.obj U)ˣ) := by
  exact unitsSectionObjectForSheaf X.left (smallCommStructureSheaf .etale X.left) U

set_option maxRecDepth 2048 in
/-- A ground-field root gives a global roots section through the actual
kernel of the power map, without choosing a preimage of stalk evaluation. -/
def constantRootsSection (n : ℕ) : Additive (rootsOfUnity n K) →+
    (ActualRootsModule.liftedSheaf X.left n).obj.obj (op (Etale.globalEtale X.left)) := by
  let U := op (Etale.globalEtale X.left)
  let E := sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
    (CategoryTheory.evaluation X.left.Etaleᵒᵖ AddCommGrpCat.{u + 1}).obj U
  let q := Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n
  let f : K →+* (smallCommStructureSheaf .etale X.left).obj.obj U :=
    ULift.ringEquiv.symm.toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Scheme.Γ.map X.hom.op).hom
  let g₀ : AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n K))) ⟶
      AddCommGrpCat.of (Additive ((smallCommStructureSheaf .etale X.left).obj.obj U)ˣ) :=
    AddCommGrpCat.ofHom
      ((((Units.map f.toMonoidHom).comp (rootsOfUnity n K).subtype).toAdditive).comp
        AddEquiv.ulift.toAddMonoidHom)
  let e : E.obj (Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left)) ≅
      AddCommGrpCat.of (Additive ((smallCommStructureSheaf .etale X.left).obj.obj U)ˣ) :=
    eqToIso (unitsSectionObjectForSheaf X.left (smallCommStructureSheaf .etale X.left) U)
  let g := g₀ ≫ e.inv
  have hg₀ : n • g₀ = 0 := by
    ext z
    simp only [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply]
    change n • Additive.ofMul (Units.map f.toMonoidHom z.down.toMul.val) = 0
    apply Additive.toMul.injective
    change (Units.map f.toMonoidHom z.down.toMul.val) ^ n = 1
    rw [← map_pow, (mem_rootsOfUnity n z.down.toMul.val).mp z.down.toMul.property, map_one]
  have hg : g ≫ E.map q = 0 := by
    simp only [q, Sheaf.unitsNsmul]
    change n • (g₀ ≫ e.inv) = 0
    rw [← Preadditive.nsmul_comp, hg₀, zero_comp]
  exact (KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit E q) g hg).val.hom.comp
      AddEquiv.ulift.symm.toAddMonoidHom

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The kernel lift of a constant root has the prescribed underlying unit. -/
theorem constantRootsSection_ι (n : ℕ) (z : Additive (rootsOfUnity n K)) :
    (kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n)).hom.app
      (op (Etale.globalEtale X.left)) (constantRootsSection X n z) =
    Sheaf.unitsAddSheafSection (smallCommStructureSheaf .etale X.left)
      (U := op (Etale.globalEtale X.left))
      (Units.map
        (ULift.ringEquiv.symm.toRingHom.comp
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Scheme.Γ.map X.hom.op).hom).toMonoidHom
        z.toMul.val) := by
  let U := op (Etale.globalEtale X.left)
  let E := sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
    (CategoryTheory.evaluation X.left.Etaleᵒᵖ AddCommGrpCat.{u + 1}).obj U
  let q := Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n
  let f : K →+* (smallCommStructureSheaf .etale X.left).obj.obj U :=
    ULift.ringEquiv.symm.toRingHom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ Scheme.Γ.map X.hom.op).hom
  let g₀ : AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n K))) ⟶
      AddCommGrpCat.of (Additive ((smallCommStructureSheaf .etale X.left).obj.obj U)ˣ) :=
    AddCommGrpCat.ofHom
      ((((Units.map f.toMonoidHom).comp (rootsOfUnity n K).subtype).toAdditive).comp
        AddEquiv.ulift.toAddMonoidHom)
  let e : E.obj (Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left)) ≅
      AddCommGrpCat.of (Additive ((smallCommStructureSheaf .etale X.left).obj.obj U)ˣ) :=
    eqToIso (unitsSectionObjectForSheaf X.left (smallCommStructureSheaf .etale X.left) U)
  let g := g₀ ≫ e.inv
  have hg₀ : n • g₀ = 0 := by
    ext z
    simp only [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply]
    change n • Additive.ofMul (Units.map f.toMonoidHom z.down.toMul.val) = 0
    apply Additive.toMul.injective
    change (Units.map f.toMonoidHom z.down.toMul.val) ^ n = 1
    rw [← map_pow, (mem_rootsOfUnity n z.down.toMul.val).mp z.down.toMul.property, map_one]
  have hg : g ≫ E.map q = 0 := by
    simp only [q, Sheaf.unitsNsmul]
    change n • (g₀ ≫ e.inv) = 0
    rw [← Preadditive.nsmul_comp, hg₀, zero_comp]
  let l := KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit E q) g hg
  have hl := ConcreteCategory.congr_hom l.property (ULift.up z)
  change (E.map (kernel.ι q)).hom (l.val.hom (ULift.up z)) = _
  exact hl.trans (by rfl)

/-- Take the germ of the global section supplied by a ground-field root. -/
def constantRootsGerm (n : ℕ) : Additive (rootsOfUnity n K) →+
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
      (ActualRootsModule.liftedSheaf X.left n) :=
  ((toSmallEtalePoint xbar).toPresheafFiber (Etale.globalEtale X.left)
    (Over.homMk xbar.hom (Category.comp_id _))
    (ActualRootsModule.liftedSheaf X.left n).obj).hom.toAddMonoidHom.comp
      (constantRootsSection X n)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a constant root germ extends that root along the actual field map. -/
theorem map_constantRootsGerm (n : ℕ) (z : Additive (rootsOfUnity n K)) :
    ActualRootsStalk.map xbar n (constantRootsGerm X xbar n z) = rootsMap X xbar n z := by
  change ActualRootsStalk.evaluate xbar n
    (xbar.toSmallEtalePoint.toPresheafFiber (Etale.globalEtale X.left)
      (Over.homMk xbar.hom (Category.comp_id _))
      (ActualRootsModule.liftedSheaf X.left n).obj (constantRootsSection X n z)) = _
  rw [ActualRootsStalk.evaluate_germ]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change ActualRootsStalk.sectionRingMap xbar (Etale.globalEtale X.left)
      (Over.homMk xbar.hom (Category.comp_id _))
      (Sheaf.unitsAddSheafValue (smallCommStructureSheaf .etale X.left)
        ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n)).hom.app
          (op (Etale.globalEtale X.left)) (constantRootsSection X n z))) =
    fieldMap X xbar z.toMul.val.val
  rw [constantRootsSection_ι, Sheaf.unitsAddSheafValue_section]
  dsimp only [ActualRootsStalk.sectionRingMap, fieldMap]
  rw [op_comp, Scheme.Γ.map_comp]
  rfl

instance modules_preservesPointColimits :
    PreservesFilteredColimitsOfSize.{u, u} (ActualFiniteCoefficient.modules Λ :
      ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ))) := by
  letI : (ModuleCat.restrictScalars.{u + 1}
      (ActualFiniteCoefficient.scalarHom Λ)).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1}
      (ActualFiniteCoefficient.scalarHom Λ)).isLeftAdjoint
  infer_instance

/-- Restriction of scalars commutes with the actual filtered stalk colimit. -/
def scalarStalkIso (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      ((ActualFiniteCoefficient.sheaves Λ X.left).obj F) ≅
    (ActualFiniteCoefficient.modules Λ).obj ((StalkRepresentation.stalk Λ xbar).obj F) :=
  ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso (ActualFiniteCoefficient.modules Λ :
    ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))).app F.obj

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate an intrinsic dual germ on a source germ, then evaluate its roots
germ and descend the value along the specified ground-field embedding. -/
def map (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (ActualFiniteCoefficient.dual Λ X.left F) →+
    ((StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) where
  toFun α :=
    { toFun s := (rootsEquiv X xbar (Nat.card Λ)
        (Nat.pos_of_ne_zero (AlgebraicGeometry.Scheme.Etale.natCard_ne_zero_of_finite_ring (Λ := Λ)).out)).symm
        (ActualRootsStalk.map xbar (Nat.card Λ)
          ((ActualLinearHomStalk.map (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar
            ((ActualFiniteCoefficient.sheaves Λ X.left).obj F)
            (ActualRootsModule.liftedSheaf X.left (Nat.card Λ)) α)
              ((scalarStalkIso X xbar Λ F).inv s)))
      map_zero' := by simp only [map_zero]
      map_add' := by intros; simp only [map_add] }
  map_zero' := by
    ext s
    simp only [map_zero, LinearMap.zero_apply, AddMonoidHom.zero_apply]
    rfl
  map_add' := by
    intro α β
    ext s
    simp only [map_add, LinearMap.add_apply, AddMonoidHom.add_apply]
    rfl

variable (hΛ : IsUnit (Nat.card Λ : K))
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))
variable [hF : Sheaf.IsFiniteTypeLocallyConstantModule F]

/-- Realize the given additive dual by constant roots on a finite constant
chart, using the native finite-Hom germ construction. -/
def inverse
    (h : (StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (ActualFiniteCoefficient.dual Λ X.left F) := by
  let a := (constantRootsGerm X xbar (Nat.card Λ)).comp
    (h.comp (scalarStalkIso X xbar Λ F).hom.hom.toAddMonoidHom)
  exact ActualLinearHomStalk.inverse (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar
    ((ActualFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left (Nat.card Λ))
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun c s ↦ ZMod.map_smul a c.down s }

include hΛ in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation recovers the homomorphism realized on the finite chart. -/
theorem map_inverse
    (h : (StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :
    map X xbar Λ F (inverse X xbar Λ F h) = h := by
  apply AddMonoidHom.ext
  intro s
  change (rootsEquiv X xbar (Nat.card Λ)
    (Nat.pos_of_ne_zero (AlgebraicGeometry.Scheme.Etale.natCard_ne_zero_of_finite_ring
      (Λ := Λ)).out)).symm
    (ActualRootsStalk.map xbar (Nat.card Λ)
      ((ActualLinearHomStalk.map (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar
        ((ActualFiniteCoefficient.sheaves Λ X.left).obj F)
        (ActualRootsModule.liftedSheaf X.left (Nat.card Λ)) (inverse X xbar Λ F h))
          ((scalarStalkIso X xbar Λ F).inv s))) = h s
  unfold inverse
  rw [ActualLinearHomStalk.map_inverse]
  change (rootsEquiv X xbar (Nat.card Λ)
    (Nat.pos_of_ne_zero (AlgebraicGeometry.Scheme.Etale.natCard_ne_zero_of_finite_ring
      (Λ := Λ)).out)).symm
    (ActualRootsStalk.map xbar (Nat.card Λ)
      (constantRootsGerm X xbar (Nat.card Λ)
        (h ((scalarStalkIso X xbar Λ F).hom ((scalarStalkIso X xbar Λ F).inv s))))) = h s
  erw [Iso.inv_hom_id_apply, map_constantRootsGerm]
  exact (rootsEquiv X xbar (Nat.card Λ) _).symm_apply_apply _

include hΛ hF in
set_option backward.isDefEq.respectTransparency false in
/-- Finite coefficients, local constancy and invertible order make this exact
germ-evaluation map bijective. Z/n linearity is the same as additivity here. -/
theorem map_bijective : Function.Bijective (map X xbar Λ F) := by
  let n := Nat.card Λ
  have hn : IsUnit (n : xbar.K) := by
    simpa only [map_natCast] using hΛ.map (fieldMap X xbar)
  let e := scalarStalkIso X xbar Λ F
  let r := ActualRootsStalk.equiv xbar n hn
  let t := rootsEquiv X xbar n
    (Nat.pos_of_ne_zero (AlgebraicGeometry.Scheme.Etale.natCard_ne_zero_of_finite_ring
      (Λ := Λ)).out)
  let L := ActualLinearHomStalk.map (ActualRootsModule.Coeff.{u} n) xbar
    ((ActualFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left n)
  have hL := ActualLinearHomStalk.map_bijective (ActualRootsModule.Coeff.{u} n) xbar
    ((ActualFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left n)
  constructor
  · intro α β h
    apply hL.injective
    apply LinearMap.ext
    intro s
    apply r.injective
    apply t.symm.injective
    have hs := congrArg (fun f ↦ f (e.hom s)) h
    change t.symm (r (L α (e.inv (e.hom s)))) =
      t.symm (r (L β (e.inv (e.hom s)))) at hs
    have he := e.hom_inv_id_apply s
    exact (congrArg (fun v ↦ t.symm (r (L α v))) he).symm.trans
      (hs.trans (congrArg (fun v ↦ t.symm (r (L β v))) he))
  · intro h
    let a := r.symm.toAddMonoidHom.comp
      (t.toAddMonoidHom.comp (h.comp e.hom.hom.toAddMonoidHom))
    let aₗ : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
        ((ActualFiniteCoefficient.sheaves Λ X.left).obj F) →ₗ[ActualRootsModule.Coeff.{u} n]
        (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
          (ActualRootsModule.liftedSheaf X.left n) :=
      { toFun := a
        map_add' := a.map_add
        map_smul' := fun c s ↦ ZMod.map_smul a c.down s }
    obtain ⟨α, hα⟩ := hL.surjective aₗ
    refine ⟨α, ?_⟩
    apply AddMonoidHom.ext
    intro s
    change t.symm (r (L α (e.inv s))) = h s
    change L α = aₗ at hα
    rw [hα]
    change t.symm (r (r.symm (t (h (e.hom (e.inv s)))))) = h s
    erw [Iso.inv_hom_id_apply, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

include hΛ in
/-- Finite local constancy identifies a dual germ with its chart realization. -/
theorem inverse_map
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (ActualFiniteCoefficient.dual Λ X.left F)) :
    inverse X xbar Λ F (map X xbar Λ F α) = α := by
  apply (map_bijective X xbar Λ hΛ F).injective
  exact map_inverse X xbar Λ hΛ F (map X xbar Λ F α)

def equiv :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (ActualFiniteCoefficient.dual Λ X.left F) ≃+
    ((StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :=
  { map X xbar Λ F with
    invFun := inverse X xbar Λ F
    left_inv := inverse_map X xbar Λ hΛ F
    right_inv := map_inverse X xbar Λ hΛ F }

/-- The forward map remains the specified germ evaluation. -/
@[simp]
theorem equiv_apply
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (ActualFiniteCoefficient.dual Λ X.left F)) :
    equiv X xbar Λ hΛ F α = map X xbar Λ F α := rfl

/-- The inverse computes by the finite-chart construction with constant roots. -/
@[simp]
theorem equiv_symm_apply
    (h : (StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :
    (equiv X xbar Λ hΛ F).symm h = inverse X xbar Λ F h := rfl

end ActualIntrinsicDualStalk
