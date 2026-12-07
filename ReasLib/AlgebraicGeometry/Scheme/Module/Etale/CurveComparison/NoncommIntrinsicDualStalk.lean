module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsStalkEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.IntrinsicDualStalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommIntrinsicDualStalk

open scoped ModuleCat.Algebra
variable {K : Type u} [Field K] [hclosed : IsAlgClosed K]
variable (X : SchemeOverField K) [ConnectedSpace X.left] (xbar : GeometricPoint X.left)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [X.left.smallEtaleTopology.HasSheafCompose (NoncommFiniteCoefficient.modules Λ)]
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify X.left.smallEtaleTopology
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]

local instance : LocallySmall.{u} X.left.Etale := locallySmall_self _

/-- The ground-field embedding is read from the geometric point's actual
structure morphism, using the affine global-sections counits. -/
def fieldMap : K →+* xbar.K :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    Scheme.Γ.map (xbar.hom ≫ X.hom).op ≫
    (Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom).hom

/-- Actual extension of roots along the field embedding. -/
def rootsMap (n : ℕ) : Additive (rootsOfUnity n K) →+ Additive (rootsOfUnity n xbar.K) :=
  MonoidHom.toAdditive (restrictRootsOfUnity (fieldMap X xbar) n)

include hclosed in
/-- Over an algebraically closed ground field all roots already belong to K. -/
theorem rootsMap_bijective (n : ℕ) (hpos : 0 < n) : Function.Bijective (rootsMap X xbar n) := by
  constructor
  · intro a b h
    change a.toMul = b.toMul
    apply Subtype.ext
    apply Units.ext
    apply (fieldMap X xbar).injective
    exact congrArg (fun z : Additive (rootsOfUnity n xbar.K) ↦
      ((z.toMul : xbar.Kˣ) : xbar.K)) h
  · intro z
    have hz : ((z.toMul : xbar.Kˣ) : xbar.K) ^ n = 1 :=
      (mem_rootsOfUnity' n z.toMul.val).mp z.toMul.property
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C (1 : K))).mem_range_of_isRoot
      (Polynomial.X_pow_sub_C_ne_zero hpos 1) (i := fieldMap X xbar)
      (x := ((z.toMul : xbar.Kˣ) : xbar.K))
      (by simpa only [Polynomial.IsRoot.def, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, map_one, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.map_one,
        Polynomial.eval_one, sub_eq_zero] using hz)
    have han : a ^ n = 1 := (fieldMap X xbar).injective (by
      rw [map_pow, ha, map_one]
      exact hz)
    have ha0 : a ≠ 0 := by
      intro h
      simpa [h, Nat.ne_of_gt hpos] using han
    refine ⟨Additive.ofMul ⟨Units.mk0 a ha0, (mem_rootsOfUnity' n _).mpr han⟩, ?_⟩
    change (restrictRootsOfUnity (fieldMap X xbar) n) _ = z.toMul
    apply Subtype.ext
    apply Units.ext
    exact ha

def rootsEquiv (n : ℕ) (hpos : 0 < n) : Additive (rootsOfUnity n K) ≃+ Additive (rootsOfUnity n xbar.K) :=
  AddEquiv.ofBijective (rootsMap X xbar n) (rootsMap_bijective X xbar n hpos)

@[simp] theorem rootsEquiv_apply (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n K)) :
    rootsEquiv X xbar n hpos z = rootsMap X xbar n z := rfl

@[simp] theorem rootsEquiv_symm_apply_rootsMap (n : ℕ) (hpos : 0 < n)
    (z : Additive (rootsOfUnity n K)) :
    (rootsEquiv X xbar n hpos).symm (rootsMap X xbar n z) = z :=
  (rootsEquiv X xbar n hpos).symm_apply_apply z

instance modules_preservesPointColimits :
    PreservesFilteredColimitsOfSize.{u, u} (NoncommFiniteCoefficient.modules Λ :
      ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ))) := by
  letI : HasColimitsOfSize.{u, u} AddCommGrpCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} AddCommGrpCat.{u + 1}
  constructor
  intro J _ _
  constructor
  intro D
  exact ModuleCat.preservesColimit_restrictScalars _ D

/-- Restriction of scalars commutes with the actual filtered stalk colimit. -/
def scalarStalkIso (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F) ≅
    (NoncommFiniteCoefficient.modules Λ).obj ((StalkRepresentation.stalk Λ xbar).obj F) :=
  ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso (NoncommFiniteCoefficient.modules Λ :
    ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))).app F.obj

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate an intrinsic dual germ on a source germ, then evaluate its roots
germ and descend the value along the specified ground-field embedding. -/
def map (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (NoncommFiniteCoefficient.dual Λ X.left F) →+
    ((StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) where
  toFun α :=
    { toFun s := (rootsEquiv X xbar (Nat.card Λ)
        (NoncommFiniteCoefficient.card_pos Λ)).symm
        (ActualRootsStalk.map xbar (Nat.card Λ)
          ((ActualLinearHomStalk.map (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar
            ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F)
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

/- Restriction along the central coefficient map retains the same finite
constant charts, even when the original coefficient ring is noncommutative. -/
instance restricted_finiteLocallyConstant :
    Sheaf.IsFiniteTypeLocallyConstantModule ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F) := by
  let T : ModuleCat.{u + 1} Λ ⥤
      ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)) :=
    NoncommFiniteCoefficient.modules Λ
  letI : PreservesLimitsOfSize.{u + 1, u + 1} T :=
    { preservesLimitsOfShape := fun {J} _ ↦
        { preservesLimit := fun {D} ↦
            ModuleCat.preservesLimit_restrictScalars (NoncommFiniteCoefficient.scalarHom Λ) D } }
  letI : T.IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1}
      (NoncommFiniteCoefficient.scalarHom Λ)).isLeftAdjoint
  constructor
  intro U
  obtain ⟨I, V, hV, hF⟩ := Sheaf.IsLocallyConstantWith.existsConstantCover
    (P := fun M : ModuleCat.{u + 1} Λ ↦ Module.Finite Λ M) (F := F) U
  refine ⟨I, V, hV, ?_⟩
  intro i
  obtain ⟨M, hM, ⟨e⟩⟩ := hF i
  letI : Module.Finite Λ M := hM
  letI : Finite M := Module.finite_of_finite Λ
  letI : Finite (T.obj M) := inferInstanceAs (Finite M)
  refine ⟨T.obj M, Module.Finite.of_finite, ⟨?_⟩⟩
  exact (sheafCompose (X.left.smallEtaleTopology.over (V i).left) T).mapIso e ≪≫
    (constantCommuteCompose (X.left.smallEtaleTopology.over (V i).left) T).app M

/-- Realize the additive character by global constant roots and the actual
finite-chart inverse for local Hom. No inverse of an admitted map is selected. -/
def inverse
    (h : (StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (NoncommFiniteCoefficient.dual Λ X.left F) := by
  let a := (ActualIntrinsicDualStalk.constantRootsGerm X xbar (Nat.card Λ)).comp
    (h.comp (scalarStalkIso X xbar Λ F).hom.hom.toAddMonoidHom)
  exact ActualLinearHomStalk.inverse (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar
    ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left (Nat.card Λ))
    { toFun := a
      map_add' := a.map_add
      map_smul' := fun c s ↦ ZMod.map_smul a c.down s }

include hΛ hF in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-chart realization and germ evaluation are mutually inverse. -/
theorem inverse_laws :
    Function.LeftInverse (inverse X xbar Λ F) (map X xbar Λ F) ∧
    Function.RightInverse (inverse X xbar Λ F) (map X xbar Λ F) := by
  let n := Nat.card Λ
  let e := scalarStalkIso X xbar Λ F
  let t := rootsEquiv X xbar n (NoncommFiniteCoefficient.card_pos Λ)
  let L := ActualLinearHomStalk.map (ActualRootsModule.Coeff.{u} n) xbar
    ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left n)
  have hL := ActualLinearHomStalk.map_bijective (ActualRootsModule.Coeff.{u} n) xbar
    ((NoncommFiniteCoefficient.sheaves Λ X.left).obj F)
    (ActualRootsModule.liftedSheaf X.left n)
  have hn : IsUnit (n : xbar.K) := by
    simpa only [map_natCast] using hΛ.map (fieldMap X xbar)
  have hi : Function.Injective (map X xbar Λ F) := by
    intro α β h
    apply hL.injective
    apply LinearMap.ext
    intro s
    apply (ActualRootsStalk.map_bijective xbar n hn).injective
    apply t.symm.injective
    have hs := congrArg (fun f ↦ f (e.hom s)) h
    change t.symm (ActualRootsStalk.map xbar n (L α (e.inv (e.hom s)))) =
      t.symm (ActualRootsStalk.map xbar n (L β (e.inv (e.hom s)))) at hs
    have he := e.hom_inv_id_apply s
    exact (congrArg (fun v ↦ t.symm (ActualRootsStalk.map xbar n (L α v))) he).symm.trans
      (hs.trans (congrArg (fun v ↦ t.symm (ActualRootsStalk.map xbar n (L β v))) he))
  have hr : Function.RightInverse (inverse X xbar Λ F) (map X xbar Λ F) := by
    intro h
    apply AddMonoidHom.ext
    intro s
    change t.symm (ActualRootsStalk.map xbar n
      (L (inverse X xbar Λ F h) (e.inv s))) = h s
    unfold inverse
    dsimp only [L]
    rw [ActualLinearHomStalk.map_inverse]
    change t.symm (ActualRootsStalk.map xbar n
      (ActualIntrinsicDualStalk.constantRootsGerm X xbar n
        (h (e.hom (e.inv s))))) = h s
    erw [Iso.inv_hom_id_apply, ActualIntrinsicDualStalk.map_constantRootsGerm]
    exact t.symm_apply_apply _
  exact ⟨fun α ↦ hi (hr (map X xbar Λ F α)), hr⟩

include hΛ hF in
/-- Finite coefficients, local constancy and invertible order make this exact
germ-evaluation map bijective. Z/n linearity is the same as additivity here. -/
theorem map_bijective : Function.Bijective (map X xbar Λ F) :=
  ⟨(inverse_laws X xbar Λ hΛ F).1.injective,
    (inverse_laws X xbar Λ hΛ F).2.surjective⟩

def equiv :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (NoncommFiniteCoefficient.dual Λ X.left F) ≃+
    ((StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :=
  { map X xbar Λ F with
    invFun := inverse X xbar Λ F
    left_inv := (inverse_laws X xbar Λ hΛ F).1
    right_inv := (inverse_laws X xbar Λ hΛ F).2 }

@[simp] theorem equiv_apply
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) xbar).obj
      (NoncommFiniteCoefficient.dual Λ X.left F)) :
    equiv X xbar Λ hΛ F α = map X xbar Λ F α := rfl

@[simp] theorem equiv_symm_apply
    (h : (StalkRepresentation.stalk Λ xbar).obj F →+ Additive (rootsOfUnity (Nat.card Λ) K)) :
    (equiv X xbar Λ hΛ F).symm h = inverse X xbar Λ F h := rfl

end NoncommIntrinsicDualStalk
