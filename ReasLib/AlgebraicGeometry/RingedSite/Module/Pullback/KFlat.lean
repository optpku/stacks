module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.RelativeKFlat
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of K-flat complexes on ringed sites

For commutative ringed-site presentations, degreewise module pullback preserves termwise
flatness and K-flatness, with no local additive or monoidal instance reconstruction.  The
underlying complex functor is owned independently by `Pullback.Complex`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

/-! Coefficient transport for the right-left tensor used by the fixed good model.
The comparisons retain all sections and pure tensors. Their compatibility with the
actual bicomplex, and hence its totalization, transports the cell certificates. -/
section CoefficientTensor

namespace RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor

open CategoryTheory.Limits SheafOfModules.RingedSite.Noncommutative

set_option backward.isDefEq.respectTransparency false

universe u v w z

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})

/-- Lift right-module scalars via the opposite of `ULift.ringEquiv`, retaining all sections. -/
def rightForwardPresheaf (M : RightModule.{u, v, w, max w z} R) :
    RightPresheaf.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj where
  obj U := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj U) ≃+* R.obj.obj U).op.toRingHom).obj
      (M.val.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj U) ≃+* R.obj.obj U).op.toRingHom).obj (M.val.obj U))
    (Y := (ModuleCat.restrictScalars
      ((oppositeSheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).op.toRingHom).obj (M.val.obj V)))
    { toFun := M.val.map f
      map_add' := (M.val.map f).hom.map_add
      map_smul' := fun a m ↦ M.val.map_smul f (MulOpposite.op a.unop.down) m }
  map_id U := by ext m; exact ConcreteCategory.congr_hom (M.val.presheaf.map_id U) m
  map_comp f g := by ext m; exact M.val.map_comp_apply f g m

/-- The explicit coefficient lift on right-module sheaves. -/
def rightForward : RightModule.{u, v, w, max w z} R ⥤
    RightModule.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) where
  obj M := ⟨rightForwardPresheaf R M, M.isSheaf⟩
  map {M N} f := { val :=
    { app U := ModuleCat.ofHom
        (X := (rightForwardPresheaf R M).obj U) (Y := (rightForwardPresheaf R N).obj U)
        { toFun := f.val.app U
          map_add' := (f.val.app U).hom.map_add
          map_smul' := fun a m ↦ (f.val.app U).hom.map_smul (MulOpposite.op a.unop.down) m }
      naturality := fun g ↦ by ext m; exact PresheafOfModules.naturality_apply f.val g m } }
  map_id M := by ext U m; rfl
  map_comp f g := by ext U m; rfl

/-- Lower right-module scalars via `ULift.up`, retaining all restriction functions. -/
def rightInversePresheaf (M : RightModule.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) :
    RightPresheaf.{u, v, w, max w z} R.obj where
  obj U := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj U) ≃+* R.obj.obj U).symm.op.toRingHom).obj
      (M.val.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj U) ≃+* R.obj.obj U).symm.op.toRingHom).obj (M.val.obj U))
    (Y := (ModuleCat.restrictScalars ((oppositeSheaf R).obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).symm.op.toRingHom).obj (M.val.obj V)))
    { toFun := M.val.map f
      map_add' := (M.val.map f).hom.map_add
      map_smul' := fun a m ↦ M.val.map_smul f (MulOpposite.op (ULift.up a.unop)) m }
  map_id U := by ext m; exact ConcreteCategory.congr_hom (M.val.presheaf.map_id U) m
  map_comp f g := by ext m; exact M.val.map_comp_apply f g m

/-- The explicit coefficient lowering on right-module sheaves. -/
def rightInverse : RightModule.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) ⥤
    RightModule.{u, v, w, max w z} R where
  obj M := ⟨rightInversePresheaf R M, M.isSheaf⟩
  map {M N} f := { val :=
    { app U := ModuleCat.ofHom
        (X := (rightInversePresheaf R M).obj U) (Y := (rightInversePresheaf R N).obj U)
        { toFun := f.val.app U
          map_add' := (f.val.app U).hom.map_add
          map_smul' := fun a m ↦ (f.val.app U).hom.map_smul (MulOpposite.op (ULift.up a.unop)) m }
      naturality := fun g ↦ by ext m; exact PresheafOfModules.naturality_apply f.val g m } }
  map_id M := by ext U m; rfl
  map_comp f g := by ext U m; rfl

/-- The right-module coefficient equivalence, with identity functions as unit and counit. -/
def rightEquivalence : RightModule.{u, v, w, max w z} R ≌
    RightModule.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) where
  functor := rightForward R
  inverse := rightInverse R
  unitIso := NatIso.ofComponents (fun M ↦
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun U ↦
        { hom := ModuleCat.ofHom (X := M.val.obj U)
            (Y := (rightInversePresheaf R ((rightForward R).obj M)).obj U)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (Y := M.val.obj U)
            (X := (rightInversePresheaf R ((rightForward R).obj M)).obj U)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext U m; rfl)
  counitIso := NatIso.ofComponents (fun M ↦
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun U ↦
        { hom := ModuleCat.ofHom (Y := M.val.obj U)
            (X := (rightForwardPresheaf R ((rightInverse R).obj M)).obj U)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun a m ↦ by cases a; rfl }
          inv := ModuleCat.ofHom (X := M.val.obj U)
            (Y := (rightForwardPresheaf R ((rightInverse R).obj M)).obj U)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun a m ↦ by cases a; rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext U m; rfl)
  functor_unitIso_comp M := by ext U m; rfl

instance : (rightEquivalence R).functor.Additive where
  map_add := by intros; ext U m; rfl

open SheafOfModules.RingedSite.Tensor.Relative

/-- Send each small-coefficient pure tensor to the same pair with lifted coefficients. -/
def tensorForward (M : RightModule.{u, v, w, max w z} R)
    (N : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) (U : Cᵒᵖ) :
    Product (R.obj.obj U) (M.val.obj U) (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val.obj U) →+
      Product ((SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U) (((rightForward R).obj M).val.obj U) (N.val.obj U) :=
  (lift (A := R.obj.obj U)
    (mapPair (B := (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
      (M := M.val.obj U) (N := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val.obj U)
      (M' := ((rightForward R).obj M).val.obj U) (N' := N.val.obj U)
      (AddMonoidHom.id _) (AddMonoidHom.id _))
    (fun a m n ↦ balance (A := (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
      (M := ((rightForward R).obj M).val.obj U) (N := N.val.obj U) (ULift.up a) m n)).toAddMonoidHom

/-- Lower a pure tensor without changing its factors; balancing uses `ULift.down`. -/
def tensorInverse (M : RightModule.{u, v, w, max w z} R)
    (N : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) (U : Cᵒᵖ) :
    Product ((SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U) (((rightForward R).obj M).val.obj U) (N.val.obj U) →+
      Product (R.obj.obj U) (M.val.obj U) (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val.obj U) :=
  (lift (A := (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
    (mapPair (B := R.obj.obj U)
      (M := ((rightForward R).obj M).val.obj U) (N := N.val.obj U)
      (M' := M.val.obj U) (N' := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val.obj U)
      (AddMonoidHom.id _) (AddMonoidHom.id _))
    (fun a m n ↦ by
      rcases a with ⟨a⟩
      exact balance (A := R.obj.obj U) (M := M.val.obj U)
        (N := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val.obj U) a m n)).toAddMonoidHom

/-- The balanced-quotient comparison before sheafification, with both maps specified. -/
def presheafTensorIso (M : RightModule.{u, v, w, max w z} R)
    (N : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) :
    presheaf R.obj M.val ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N).val ≅
      presheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj ((rightForward R).obj M).val N.val :=
  NatIso.ofComponents (fun U ↦
    { hom := AddCommGrpCat.ofHom (tensorForward R M N U)
      inv := AddCommGrpCat.ofHom (tensorInverse R M N U)
      hom_inv_id := by
        apply AddCommGrpCat.hom_ext
        apply hom_ext
        intro m n
        rfl
      inv_hom_id := by
        apply AddCommGrpCat.hom_ext
        apply hom_ext
        intro m n
        rfl }) (by
    intro U V i
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro m n
    rfl)

/-- The tensor comparison commutes with the actual maps of both factors. -/
theorem presheafTensorIso_naturality
    {M M' : RightModule.{u, v, w, max w z} R}
    {N N' : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)} (f : M ⟶ M') (g : N ⟶ N') :
    presheafMap R.obj f.val ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.map g).val ≫ (presheafTensorIso R M' N').hom =
      (presheafTensorIso R M N).hom ≫
        presheafMap (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj ((rightForward R).map f).val g.val := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro m n
  rfl

variable [HasSheafify J AddCommGrpCat.{max w z}]

/-- Sheafification of the explicit balanced-quotient coefficient comparison. -/
def tensorIso (M : RightModule.{u, v, w, max w z} R)
    (N : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) :
    sheaf R M ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N) ≅ sheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) ((rightForward R).obj M) N :=
  (presheafToSheaf J AddCommGrpCat.{max w z}).mapIso (presheafTensorIso R M N)

set_option maxHeartbeats 800000 in
/-- Naturality of the specified sheaf tensor comparison in both module factors. -/
theorem tensorIso_naturality
    {M M' : RightModule.{u, v, w, max w z} R}
    {N N' : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)} (f : M ⟶ M') (g : N ⟶ N') :
    (bifunctor R).map (X := (M, (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N)) (Y := (M', (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N')) (f, (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.map g) ≫ (tensorIso R M' N').hom =
      (tensorIso R M N).hom ≫ (bifunctor (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).map (X := ((rightForward R).obj M, N)) (Y := ((rightForward R).obj M', N')) ((rightForward R).map f, g) := by
  change (presheafToSheaf J AddCommGrpCat.{max w z}).map _ ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map _ =
    (presheafToSheaf J AddCommGrpCat.{max w z}).map _ ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map _
  simp only [← Functor.map_comp]
  exact congrArg (presheafToSheaf J AddCommGrpCat.{max w z}).map
    (presheafTensorIso_naturality R f g)



/-- Coefficient lowering preserves relative flatness, testing monomorphisms of right modules. -/
theorem isRelativelyFlat_inverse (N : SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R))
    (hN : IsRelativelyFlat (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) N) : IsRelativelyFlat R ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.obj N) := by
  intro M M' f hf
  letI := hf
  letI : Mono ((rightForward R).map f) :=
    inferInstanceAs (Mono ((rightEquivalence R).functor.map f))
  letI := hN ((rightForward R).map f)
  have h := tensorIso_naturality R f (𝟙 N)
  exact mono_of_mono_fac h

set_option maxHeartbeats 1000000 in
/-- The tensor comparison respects both differentials of the actual tensor bicomplex. -/
def tensorBicomplexIso
    (M : CochainComplex (RightModule.{u, v, w, max w z} R) ℤ)
    (N : CochainComplex (SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) ℤ) :
    (((curried.{u, v, w, max w z} R).mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M).obj
        (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≅
      (((curried.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
        (((rightEquivalence.{u, v, w, z} R).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).obj N := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ tensorIso.{u, v, w, z} R (M.X i) (N.X j)) ?_) ?_
  · rename_i i
    intro j j' hjj'
    have h := tensorIso_naturality R (𝟙 (M.X i)) (N.d j j')
    rw [(rightForward R).map_id] at h
    exact h.symm
  · intro i i' hii'
    ext j : 1
    have h := tensorIso_naturality R (M.d i i') (𝟙 (N.X j))
    rw [(SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.map_id] at h
    exact h.symm


/-- Transport relative K-flatness using the right-module equivalence and tensor totalization. -/
theorem isKFlatFor_inverse
    (N : CochainComplex (SheafOfModules.{max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) ℤ)
    (hN : N.IsKFlatFor (curried.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R))) :
    CochainComplex.IsKFlatFor
      (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) (curried.{u, v, w, max w z} R) := by
  intro M inst hM
  let M' := ((rightEquivalence.{u, v, w, z} R).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  have hM' : M'.Acyclic := by
    intro n
    exact (hM n).map (rightEquivalence.{u, v, w, z} R).functor
  letI : HomologicalComplex.HasMapBifunctor M' N (curried.{u, v, max w z, max w z} (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)) (ComplexShape.up ℤ) := by
    intro n
    letI : HasColimitsOfShape
        (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
        (Sheaf J AddCommGrpCat.{max w z}) :=
      hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{max w z})
    exact HasColimitsOfShape.has_colimit _
  have ht := hN hM'
  let e := HomologicalComplex₂.total.mapIso (tensorBicomplexIso R M N) (ComplexShape.up ℤ)
  exact fun n ↦ (ht n).of_iso e.symm


variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The fixed cell model is good after lowering coefficients; each assertion uses its own cell certificate. -/
theorem modelCertificate (K : CochainComplex (SheafOfModules.{max w z} R) ℤ) :
    let E := SheafOfModules.CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
    let N := SheafOfModules.CellReplacement.model (E.functor.obj K)
    CochainComplex.IsKFlatFor (E.inverse.obj N) (curried R) ∧
      ∀ n, IsRelativelyFlat R ((E.inverse.obj N).X n) := by
  let E := SheafOfModules.CoefficientLift.complexEquivalence.{u, v, w, z} R (ComplexShape.up ℤ)
  let N := SheafOfModules.CellReplacement.model (E.functor.obj K)
  exact ⟨isKFlatFor_inverse R N (SheafOfModules.CellReplacement.model_isKFlatFor _),
    fun n ↦ isRelativelyFlat_inverse R (N.X n)
      (SheafOfModules.CellReplacement.model_isRelativelyFlat _ n)⟩



end RingedSite.Hom.GeneralCoefficientResolution.CoefficientTensor

end CoefficientTensor

universe uX vX uY vY w

namespace RingedSite.Hom

/-! General coefficients and an independent section universe. -/
section GeneralRing

universe z

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- Good left-module complexes over an arbitrary ring sheaf. Relative K-flatness
uses right modules as tests; degreewise relative flatness is a separate condition. -/
def relativeGood (X : RingedSite.{uX, vX, w})
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    (K : CochainComplex (ModuleCat.{z} X) ℤ) : Prop :=
  K.IsKFlatFor (SheafOfModules.RingedSite.Tensor.Relative.curried X.structureSheaf) ∧
    ∀ n, SheafOfModules.RingedSite.Tensor.Relative.IsRelativelyFlat
      X.structureSheaf (K.X n)

/-- Pullback preserves quasi-isomorphisms between relatively K-flat complexes
with relatively flat terms. No commutative presentation is required. -/
theorem modulePullbackComplex.map_relativeGood_quasiIso
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [UnivLE.{w, z}]
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    {K L : CochainComplex (ModuleCat.{z} Y) ℤ}
    (hK : relativeGood Y K) (hL : relativeGood Y L)
    (a : K ⟶ L) (ha : QuasiIso a) :
    QuasiIso ((modulePullbackComplex.{z} f).map a) := by
  sorry

/-- The same preservation law on the actual homotopy quotient. -/
theorem modulePullbackHomotopy.map_relativeGood_quasiIso
    [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
    [UnivLE.{w, z}]
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (f : Hom X Y) [(f.modulePushforward.{z}).IsRightAdjoint]
    {K L : HomotopyCategory (ModuleCat.{z} Y) (ComplexShape.up ℤ)}
    (hK : relativeGood Y K.as) (hL : relativeGood Y L.as)
    (a : K ⟶ L)
    (ha : HomotopyCategory.quasiIso _ _ a) :
    HomotopyCategory.quasiIso _ _ ((modulePullbackHomotopy.{z} f).map a) := by
  rcases K with ⟨K⟩
  rcases L with ⟨L⟩
  have ha' : QuasiIso a.out := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff a.out).mp
    rw [HomotopyCategory.quotient_map_out a]
    exact ha
  have hm := modulePullbackComplex.map_relativeGood_quasiIso f hK hL a.out ha'
  rw [← HomotopyCategory.quotient_map_out a]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr hm

namespace GeneralCoefficientResolution

variable (X : RingedSite.{uX, vX, w})
variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{max w z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The fixed coefficient-lift cell replacement, including its specified maps. -/
def replacement :
    CochainComplex (ModuleCat.{max w z} X) ℤ ⥤
      CochainComplex (ModuleCat.{max w z} X) ℤ :=
  let E := SheafOfModules.CoefficientLift.complexEquivalence.{uX, vX, w, z}
    X.structureSheaf (ComplexShape.up ℤ)
  E.functor ⋙ SheafOfModules.CellReplacement.functor ⋙ E.inverse

/-- The fixed augmentation, lowered through the unchanged-carrier equivalence. -/
def augmentation : replacement.{uX, vX, w, z} X ⟶ 𝟭 (CochainComplex (ModuleCat.{max w z} X) ℤ) :=
  let E := SheafOfModules.CoefficientLift.complexEquivalence.{uX, vX, w, z}
    X.structureSheaf (ComplexShape.up ℤ)
  Functor.whiskerLeft E.functor
    (Functor.whiskerRight SheafOfModules.CellReplacement.augmentationNatTrans E.inverse) ≫
      E.unitIso.inv

@[simp]
theorem replacement_obj (K : CochainComplex (ModuleCat.{max w z} X) ℤ) :
    (replacement.{uX, vX, w, z} X).obj K =
      SheafOfModules.RingedSite.KFlat.generalCoefficientLiftModel K := rfl

@[simp]
theorem replacement_map {K L : CochainComplex (ModuleCat.{max w z} X) ℤ} (a : K ⟶ L) :
    (replacement.{uX, vX, w, z} X).map a =
      SheafOfModules.RingedSite.KFlat.generalCoefficientLiftModelMap a := rfl

@[simp]
theorem augmentation_app (K : CochainComplex (ModuleCat.{max w z} X) ℤ) :
    (augmentation.{uX, vX, w, z} X).app K =
      SheafOfModules.RingedSite.KFlat.generalCoefficientLiftAugmentation K := rfl

variable [coefficientLiftSize : UnivLE.{max uX vX, max w z}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{max w z}]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed augmentation remains a quasi-isomorphism under coefficient lowering. -/
theorem augmentation_quasiIso (K : CochainComplex (ModuleCat.{max w z} X) ℤ) :
    QuasiIso ((augmentation.{uX, vX, w, z} X).app K) := by
  let E := SheafOfModules.CoefficientLift.complexEquivalence.{uX, vX, w, z}
    X.structureSheaf (ComplexShape.up ℤ)
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso (E.functor.obj K)
  letI hm : QuasiIso (E.inverse.map
      (SheafOfModules.CellReplacement.augmentation (E.functor.obj K))) := by
    change QuasiIso (((SheafOfModules.CoefficientLift.equivalence.{uX, vX, w, z}
      X.structureSheaf).inverse.mapHomologicalComplex (ComplexShape.up ℤ)).map _)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _
      (SheafOfModules.CoefficientLift.equivalence.{uX, vX, w, z} X.structureSheaf).inverse
  letI : IsIso (E.unitIso.inv.app K) := (E.unitIso.symm.app K).isIso_hom
  letI hu : QuasiIso (E.unitIso.inv.app K) := quasiIso_of_isIso _
  change QuasiIso (E.inverse.map
    (SheafOfModules.CellReplacement.augmentation (E.functor.obj K)) ≫ E.unitIso.inv.app K)
  exact quasiIso_comp _ _ (hφ := hm) (hφ' := hu)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality uses the fixed maps, rather than choosing a resolution map. -/
theorem map_quasiIso {K L : CochainComplex (ModuleCat.{max w z} X) ℤ}
    (a : K ⟶ L) (ha : QuasiIso a) :
    QuasiIso ((replacement.{uX, vX, w, z} X).map a) := by
  letI : QuasiIso a := ha
  letI := augmentation_quasiIso.{uX, vX, w, z} X K
  letI := augmentation_quasiIso.{uX, vX, w, z} X L
  apply (quasiIso_iff_comp_right ((replacement.{uX, vX, w, z} X).map a) ((augmentation.{uX, vX, w, z} X).app L)).mp
  rw [(augmentation.{uX, vX, w, z} X).naturality a]
  change QuasiIso ((augmentation.{uX, vX, w, z} X).app K ≫ a)
  exact quasiIso_comp _ _ (hφ := augmentation_quasiIso.{uX, vX, w, z} X K) (hφ' := ha)

include coefficientLiftSize in
/-- The transported fixed model is relatively K-flat and degreewise relatively flat.
The two assertions require coefficient-transport compatibility of right-left tensor;
neither follows just from the augmentation being a quasi-isomorphism. -/
theorem replacement_good (K : CochainComplex (ModuleCat.{max w z} X) ℤ) :
    relativeGood X ((replacement.{uX, vX, w, z} X).obj K) := by
  exact CoefficientTensor.modelCertificate X.structureSheaf K

section ScalarCompatibility

variable {Y : RingedSite.{uY, vY, w}}
variable [HasWeakSheafify Y.siteTopology AddCommGrpCat.{max w z}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable (f : Hom X Y) [(f.modulePushforward.{max w z}).IsRightAdjoint]

/-- Scalar extension of the fixed larger-universe replacement. -/
def scalarExtension :
    CochainComplex (ModuleCat.{max w z} Y) ℤ ⥤
      CochainComplex (ModuleCat.{max w z} X) ℤ :=
  replacement.{uY, vY, w, z} Y ⋙ modulePullbackComplex.{max w z} f

/-- The comparison to ordinary scalar extension is the image of the fixed
augmentation; it is not asserted to be a quasi-isomorphism on arbitrary inputs. -/
def scalarExtensionAugmentation :
    scalarExtension.{uX, vX, uY, vY, w, z} X f ⟶ modulePullbackComplex.{max w z} f :=
  Functor.whiskerRight (augmentation.{uY, vY, w, z} Y)
    (modulePullbackComplex.{max w z} f) ≫
      (Functor.leftUnitor _).hom

/-- Restriction of scalars applied to the fixed larger-universe replacement. -/
def scalarRestriction :
    CochainComplex (ModuleCat.{max w z} X) ℤ ⥤
      CochainComplex (ModuleCat.{max w z} Y) ℤ :=
  replacement.{uX, vX, w, z} X ⋙
    (f.modulePushforward.{max w z}).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Restriction of the augmentation is its actual functorial image. -/
def scalarRestrictionAugmentation :
    scalarRestriction.{uX, vX, uY, vY, w, z} X f ⟶
      (f.modulePushforward.{max w z}).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.whiskerRight (augmentation.{uX, vX, w, z} X)
    ((f.modulePushforward.{max w z}).mapHomologicalComplex (ComplexShape.up ℤ)) ≫
      (Functor.leftUnitor _).hom

omit [HasWeakSheafify X.siteTopology AddCommGrpCat.{max w z}]
  [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
  coefficientLiftSize [HasSheafify X.siteTopology AddCommGrpCat.{max w z}] in
@[simp]
theorem scalarExtensionAugmentation_app (K : CochainComplex (ModuleCat.{max w z} Y) ℤ) :
    (scalarExtensionAugmentation.{uX, vX, uY, vY, w, z} X f).app K =
      (modulePullbackComplex.{max w z} f).map
        (SheafOfModules.RingedSite.KFlat.generalCoefficientLiftAugmentation K) := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

omit coefficientLiftSize [HasSheafify X.siteTopology AddCommGrpCat.{max w z}]
  [HasWeakSheafify Y.siteTopology AddCommGrpCat.{max w z}]
  [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
  [(f.modulePushforward.{max w z}).IsRightAdjoint] in
@[simp]
theorem scalarRestrictionAugmentation_app (K : CochainComplex (ModuleCat.{max w z} X) ℤ) :
    (scalarRestrictionAugmentation.{uX, vX, uY, vY, w, z} X f).app K =
      ((f.modulePushforward.{max w z}).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SheafOfModules.RingedSite.KFlat.generalCoefficientLiftAugmentation K) := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

end ScalarCompatibility

end GeneralCoefficientResolution
end GeneralRing

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JX OX)
  (RingedSite.ofCommRingSheaf JY OY))
variable [(f.modulePushforward.{w}).IsRightAdjoint]

/-! Concrete replacement data used by the derived pullback model.  These
definitions are deliberately independent of any existence proposition: the
replacement and its augmentation are the canonical free-cell constructions,
and scalar extension is the actual module-pullback functor. -/

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- Apply the canonical cell replacement before the actual module pullback. -/
def cellReplacementScalarExtension
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint] :
    CochainComplex (ModuleCat.{w} Y) ℤ ⥤ CochainComplex (ModuleCat.{w} X) ℤ :=
  SheafOfModules.CellReplacement.functor (R := Y.structureSheaf) ⋙
    modulePullbackComplex f

/-- The actual cell augmentation after scalar extension. -/
def cellReplacementScalarExtensionAugmentation
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    (G : CochainComplex (ModuleCat.{w} Y) ℤ) :
    (cellReplacementScalarExtension f).obj G ⟶ (modulePullbackComplex f).obj G :=
  (modulePullbackComplex f).map
    (SheafOfModules.CellReplacement.augmentation G)

/-- Apply the canonical restriction-of-scalars (direct image) to a cell
replacement on the target.  This is the companion concrete map to
`cellReplacementScalarExtensionAugmentation`; it contains no selected model
or existence witness. -/
def cellReplacementScalarRestriction
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint] :
    CochainComplex (ModuleCat.{w} X) ℤ ⥤ CochainComplex (ModuleCat.{w} Y) ℤ :=
  (f.modulePushforward.{w}).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Restriction of scalars acts on the displayed augmentation by its actual
functorial image. -/
def cellReplacementScalarRestrictionAugmentation
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    (G : CochainComplex (ModuleCat.{w} X) ℤ) :
    (cellReplacementScalarRestriction f).obj
        (SheafOfModules.CellReplacement.model G) ⟶
      (cellReplacementScalarRestriction f).obj G :=
  (cellReplacementScalarRestriction f).map
    (SheafOfModules.CellReplacement.augmentation G)

@[simp]
theorem cellReplacementScalarRestrictionAugmentation_eq
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    (G : CochainComplex (ModuleCat.{w} X) ℤ) :
    cellReplacementScalarRestrictionAugmentation f G =
      (cellReplacementScalarRestriction f).map
        (SheafOfModules.CellReplacement.augmentation G) := rfl

/-- The augmentation is natural before passing to the derived category. -/
def cellReplacementScalarExtensionAugmentationNatTrans
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint] :
    cellReplacementScalarExtension f ⟶ modulePullbackComplex f :=
  Functor.whiskerRight (SheafOfModules.CellReplacement.augmentationNatTrans
    (R := Y.structureSheaf)) (modulePullbackComplex f) ≫
      (Functor.leftUnitor (modulePullbackComplex f)).hom

@[simp]
theorem cellReplacementScalarExtensionAugmentationNatTrans_app
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    (G : CochainComplex (ModuleCat.{w} Y) ℤ) :
    (cellReplacementScalarExtensionAugmentationNatTrans f).app G =
      cellReplacementScalarExtensionAugmentation f G := by
  change (modulePullbackComplex f).map
    (SheafOfModules.CellReplacement.augmentation G) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- On objects scalar extension is pullback of the specified cell model. -/
@[simp]
theorem cellReplacementScalarExtension_obj
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    (K : CochainComplex (ModuleCat.{w} Y) ℤ) :
    (cellReplacementScalarExtension f).obj K =
      (modulePullbackComplex f).obj (SheafOfModules.CellReplacement.model K) := rfl

/-- On maps the scalar extension applies pullback to the specified cell map. -/
@[simp]
theorem cellReplacementScalarExtension_map
    (f : RingedSite.Hom X Y)
    [HasWeakSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    {K L : CochainComplex (ModuleCat.{w} Y) ℤ} (a : K ⟶ L) :
    (cellReplacementScalarExtension f).map a =
      (modulePullbackComplex f).map (SheafOfModules.CellReplacement.modelMap a) := rfl

/-- General-ring acyclicity law for the actual cell models. This uses right-left
relative tensor, rather than a nonexistent self-tensor of left modules over a
noncommutative ring. No model data is selected by this proposition. -/
theorem cellReplacementScalarExtension_map_quasiIso
    (f : RingedSite.Hom X Y)
    [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(f.modulePushforward.{w}).IsRightAdjoint]
    {K L : CochainComplex (ModuleCat.{w} Y) ℤ}
    (a : SheafOfModules.CellReplacement.model K ⟶
      SheafOfModules.CellReplacement.model L) (ha : QuasiIso a) :
    QuasiIso ((modulePullbackComplex f).map a) := by
  apply modulePullbackComplex.map_relativeGood_quasiIso f _ _ a ha
  · exact ⟨SheafOfModules.CellReplacement.model_isKFlatFor K,
      SheafOfModules.CellReplacement.model_isRelativelyFlat K⟩
  · exact ⟨SheafOfModules.CellReplacement.model_isKFlatFor L,
      SheafOfModules.CellReplacement.model_isRelativelyFlat L⟩

namespace modulePullbackComplex

/-- Module pullback preserves termwise flatness of cochain complexes. -/
@[stacks 0G7E "termwise flatness"]
theorem isTermwiseFlat
    (K : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ)
    (hK : HomologicalComplex.IsTermwiseFlat K) :
    HomologicalComplex.IsTermwiseFlat ((modulePullbackComplex f).obj K) := by
  intro n
  letI := hK n
  exact SheafOfModules.RingedSite.IsFlat.modulePullback f (K.X n)

/-- Module pullback preserves K-flatness for a K-flat complex with flat terms. -/
@[stacks 0G7E "K-flatness"]
theorem isKFlat_of_isTermwiseFlat
    (K : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ)
    (hKFlat : K.IsKFlat) (hK : HomologicalComplex.IsTermwiseFlat K) :
    ((modulePullbackComplex f).obj K).IsKFlat := sorry

/-- Module pullback preserves K-flat complexes with flat terms. -/
@[stacks 0G7E]
theorem isKFlat_and_isTermwiseFlat
    (K : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ)
    (hKFlat : K.IsKFlat) (hK : HomologicalComplex.IsTermwiseFlat K) :
    ((modulePullbackComplex f).obj K).IsKFlat ∧
      HomologicalComplex.IsTermwiseFlat ((modulePullbackComplex f).obj K) :=
  ⟨isKFlat_of_isTermwiseFlat f K hKFlat hK, isTermwiseFlat f K hK⟩

/-- Module pullback preserves the canonical object property of K-flat cochain complexes with
flat terms. This is the reusable universal-pullback interface for underlying complexes; it does
not assert relative flatness over a differential graded algebra. -/
@[stacks 0G7E "K-flat termwise-flat object property"]
theorem termwiseFlat
    (K : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ)
    (hK : HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ) K) :
    HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ)
      ((modulePullbackComplex f).obj K) :=
  isKFlat_and_isTermwiseFlat f K hK.1 hK.2

variable [CategoryWithHomology (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))]
variable [CategoryWithHomology (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))]

/-- Pullback preserves a quasi-isomorphism between K-flat complexes with flat terms.  Both
endpoint hypotheses are essential on a general ringed site. -/
@[stacks 06YY "good quasi-isomorphisms"]
theorem map_quasiIso
    {K L : CochainComplex (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ℤ}
    (hK : K.IsKFlat) (hK' : HomologicalComplex.IsTermwiseFlat K)
    (hL : L.IsKFlat) (hL' : HomologicalComplex.IsTermwiseFlat L)
    (α : K ⟶ L) (hα : QuasiIso α) :
    QuasiIso ((modulePullbackComplex f).map α) := sorry

end modulePullbackComplex

namespace modulePullbackHomotopy

/-- Pullback carries a K-flat homotopy complex with flat terms to another such good model. -/
@[stacks 0G7E "pullback preserves good models"]
theorem termwiseFlat
    {K : HomotopyCategory
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) (ComplexShape.up ℤ)}
    (hK : HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) K) :
    HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))
      ((modulePullbackHomotopy f).obj K) :=
  modulePullbackComplex.termwiseFlat f K.as hK

/-- Module pullback restricted to the reusable full subcategories of K-flat homotopy objects
with flat terms. Its underlying objects and morphisms are ordinary homotopy-level pullback. -/
@[stacks 0G7E "pullback on good flat models"]
def goodModels :
    HomotopyCategory.KFlat.TermwiseFlat
        (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)) ⥤
      HomotopyCategory.KFlat.TermwiseFlat
        (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX)) :=
  ObjectProperty.FullSubcategory.restrict (modulePullbackHomotopy f)
    (fun _ hK ↦ termwiseFlat f hK)

namespace goodModels

/-- Forgetting the restricted pullback on good flat models recovers ordinary homotopy-level
pullback after the source inclusion. -/
@[stacks 0G7E "good-model pullback inclusion comparison"]
def compιIso :
    goodModels f ⋙
        (HomotopyCategory.KFlat.termwiseFlat
          (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))).ι ≅
      (HomotopyCategory.KFlat.termwiseFlat
          (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).ι ⋙
        modulePullbackHomotopy f :=
  ObjectProperty.FullSubcategory.restrict.compιIso
    (P := HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY)))
    (Q := HomotopyCategory.KFlat.termwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX)))
    (modulePullbackHomotopy f) (fun _ hK ↦ termwiseFlat f hK)

/-- The underlying object of good-model pullback is ordinary homotopy-level pullback. -/
@[simp]
theorem obj_obj
    (K : HomotopyCategory.KFlat.TermwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))) :
    ((goodModels f).obj K).obj = (modulePullbackHomotopy f).obj K.obj := rfl

/-- The underlying morphism of good-model pullback is ordinary homotopy-level pullback. -/
@[simp]
theorem map_hom
    {K L : HomotopyCategory.KFlat.TermwiseFlat
      (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))} (α : K ⟶ L) :
    ((goodModels f).map α).hom = (modulePullbackHomotopy f).map α.hom := rfl

variable [CategoryWithHomology
  (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))]
variable [CategoryWithHomology
  (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))]

/-- Good-model pullback maps restricted quasi-isomorphisms to restricted
quasi-isomorphisms. -/
@[stacks 06YY "pullback preserves good quasi-isomorphisms"]
theorem map_quasiIso :
    (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
        (ModuleCat.{w} (RingedSite.ofCommRingSheaf JY OY))).IsMappedBy
      (goodModels f)
      (HomotopyCategory.KFlat.TermwiseFlat.quasiIso
        (ModuleCat.{w} (RingedSite.ofCommRingSheaf JX OX))) := by
  constructor
  rintro ⟨⟨K⟩, hK⟩ ⟨⟨L⟩, hL⟩ α hα
  change HomotopyCategory.quasiIso _ _ α.hom at hα
  change HomotopyCategory.quasiIso _ _ ((modulePullbackHomotopy f).map α.hom)
  have hα' : QuasiIso α.hom.out := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff α.hom.out).mp
    rw [HomotopyCategory.quotient_map_out α.hom]
    exact hα
  have hmap : QuasiIso ((modulePullbackComplex f).map α.hom.out) :=
    modulePullbackComplex.map_quasiIso f hK.1 hK.2 hL.1 hL.2 _ hα'
  rw [← HomotopyCategory.quotient_map_out α.hom]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr hmap

end goodModels

end modulePullbackHomotopy
end RingedSite.Hom
