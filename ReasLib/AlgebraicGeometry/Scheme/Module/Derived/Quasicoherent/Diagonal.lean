module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor.Right
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Identity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor.Instances
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k) [Variety X] [Scheme.Regular X.left]

/-- The pullback comparison in 0B0T is induced by the canonical bifunctorial
pullback--tensor comparison, the two pullback-composition comparisons, and pullback along the
identity. The equation is imposed on the underlying derived modules, using the existing
fixed-right/bifunctor comparison to account for the tensor model used by `DerivedQCoh`.

This is a proposition about a supplied isomorphism. In particular it does not select comparison
data from `existsTensorIso`. -/
def IsPullbackDiagonalTensorComparison
    [RingedSpace.ModuleDerived.Tensor.Has X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.Tensor.Has
      (Limits.pullback X.hom X.hom).toRingedSpace]
    (K M : Scheme.DerivedQCoh X.left)
    (e : (Scheme.DerivedQCoh.pullback (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)) ≅
      Scheme.DerivedQCoh.tensorObj K M) : Prop :=
  let d := (pullback.diagonal X.hom).toShHom
  let p := (pullback.fst X.hom X.hom).toShHom
  let q := (pullback.snd X.hom X.hom).toShHom
  let A := (Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K
  let B := (Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M
  ∃ τ : RingedSpace.ModuleDerived.Tensor.functor
        (Limits.pullback X.hom X.hom).toRingedSpace ⋙
        RingedSpace.modulePullbackDerived d ≅
      (RingedSpace.modulePullbackDerived d).prod
          (RingedSpace.modulePullbackDerived d) ⋙
        RingedSpace.ModuleDerived.Tensor.functor X.left.toRingedSpace,
    RingedSpace.ModuleDerived.Pullback.IsTensorComparison d τ ∧
    let c₁ := (RingedSpace.modulePullbackDerived.canonicalCompIso d p).app K.obj ≪≫
      eqToIso (congrArg (fun f ↦ (RingedSpace.modulePullbackDerived f).obj K.obj)
        (show d ≫ p = 𝟙 X.left.toRingedSpace from
          congrArg (fun f : X.left ⟶ X.left ↦ f.toShHom)
            (pullback.diagonal_fst X.hom))) ≪≫
      (RingedSpace.modulePullbackDerived.idIso X.left.toRingedSpace).app K.obj
    let c₂ := (RingedSpace.modulePullbackDerived.canonicalCompIso d q).app M.obj ≪≫
      eqToIso (congrArg (fun f ↦ (RingedSpace.modulePullbackDerived f).obj M.obj)
        (show d ≫ q = 𝟙 X.left.toRingedSpace from
          congrArg (fun f : X.left ⟶ X.left ↦ f.toShHom)
            (pullback.diagonal_snd X.hom))) ≪≫
      (RingedSpace.modulePullbackDerived.idIso X.left.toRingedSpace).app M.obj
    e.hom.hom ≫ (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).hom =
      ((Scheme.DerivedQCoh.pullback.inclusionIso (pullback.diagonal X.hom)).app
        (Scheme.DerivedQCoh.tensorObj A B)).hom ≫
      (RingedSpace.modulePullbackDerived d).map
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp B.obj A.obj).hom ≫
      τ.hom.app (A.obj, B.obj) ≫
      RingedSpace.ModuleDerived.Tensor.map
        ((RingedSpace.modulePullbackDerived d).map
            ((Scheme.DerivedQCoh.pullback.inclusionIso
              (pullback.fst X.hom X.hom)).app K).hom ≫ c₁.hom)
        ((RingedSpace.modulePullbackDerived d).map
            ((Scheme.DerivedQCoh.pullback.inclusionIso
              (pullback.snd X.hom X.hom)).app M).hom ≫ c₂.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical version of the first derived comparison in 0B0T. Its normalization is the
ordinary pullback tensorator and its tensor/pullback counit diagram (`IsTensorComparison`),
followed by the projection identities. Existence stays in `Prop`; no isomorphism data are
extracted from this proof. -/
theorem pullbackDiagonalTensor_exists_canonical (K M : Scheme.DerivedQCoh X.left) :
    letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor X.left
    letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor
      (Limits.pullback X.hom X.hom)
    ∃ e : (Scheme.DerivedQCoh.pullback (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)) ≅
      Scheme.DerivedQCoh.tensorObj K M,
      IsPullbackDiagonalTensorComparison X K M e := by
  letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor X.left
  letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor
    (Limits.pullback X.hom X.hom)
  let d := (pullback.diagonal X.hom).toShHom
  let p := (pullback.fst X.hom X.hom).toShHom
  let q := (pullback.snd X.hom X.hom).toShHom
  let A := (Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K
  let B := (Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M
  obtain ⟨τ, hτ, _⟩ := RingedSpace.ModuleDerived.Pullback.existsTensorIso d
  let c₁ := (RingedSpace.modulePullbackDerived.canonicalCompIso d p).app K.obj ≪≫
    eqToIso (congrArg (fun f ↦ (RingedSpace.modulePullbackDerived f).obj K.obj)
      (show d ≫ p = 𝟙 X.left.toRingedSpace from
        congrArg (fun f : X.left ⟶ X.left ↦ f.toShHom)
          (pullback.diagonal_fst X.hom))) ≪≫
    (RingedSpace.modulePullbackDerived.idIso X.left.toRingedSpace).app K.obj
  let c₂ := (RingedSpace.modulePullbackDerived.canonicalCompIso d q).app M.obj ≪≫
    eqToIso (congrArg (fun f ↦ (RingedSpace.modulePullbackDerived f).obj M.obj)
      (show d ≫ q = 𝟙 X.left.toRingedSpace from
        congrArg (fun f : X.left ⟶ X.left ↦ f.toShHom)
          (pullback.diagonal_snd X.hom))) ≪≫
    (RingedSpace.modulePullbackDerived.idIso X.left.toRingedSpace).app M.obj
  let t₁ := (RingedSpace.modulePullbackDerived d).mapIso
    ((Scheme.DerivedQCoh.pullback.inclusionIso
      (pullback.fst X.hom X.hom)).app K) ≪≫ c₁
  let t₂ := (RingedSpace.modulePullbackDerived d).mapIso
    ((Scheme.DerivedQCoh.pullback.inclusionIso
      (pullback.snd X.hom X.hom)).app M) ≪≫ c₂
  let w := ((Scheme.DerivedQCoh.pullback.inclusionIso (pullback.diagonal X.hom)).app
      (Scheme.DerivedQCoh.tensorObj A B)) ≪≫
    (RingedSpace.modulePullbackDerived d).mapIso
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp B.obj A.obj) ≪≫
    τ.app (A.obj, B.obj) ≪≫
    (RingedSpace.ModuleDerived.Tensor.functor X.left.toRingedSpace).mapIso (t₁.prod t₂)
  let v := w ≪≫ (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).symm
  let e : (Scheme.DerivedQCoh.pullback (pullback.diagonal X.hom)).obj
      (Scheme.DerivedQCoh.tensorObj A B) ≅ Scheme.DerivedQCoh.tensorObj K M :=
    (Scheme.ModuleDerived.quasicoherentProperty X.left).fullyFaithfulι.preimageIso v
  refine ⟨e, τ, hτ, ?_⟩
  change v.hom ≫ (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).hom = _
  change (w.hom ≫ (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).inv) ≫
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).hom = _
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [w, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom,
    t₁, t₂, c₁, c₂, d, p, q, A, B, RingedSpace.ModuleDerived.Tensor.map, Category.assoc]
  rfl


/-- Derived pullback along the diagonal identifies an exterior tensor with the tensor on the
   diagonal. -/
theorem pullbackDiagonalTensor_isomorphic (K M : Scheme.DerivedQCoh X.left) :
    IsIsomorphic
      ((Scheme.DerivedQCoh.pullback (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)))
      (Scheme.DerivedQCoh.tensorObj K M) := by
  obtain ⟨e, _⟩ := pullbackDiagonalTensor_exists_canonical X K M
  exact ⟨e⟩

/-- The second derived comparison in 0B0T is the adjoint of the canonical tensor
comparison followed by the counit on the diagonal structure sheaf, the first derived diagonal
comparison, and the left unitor. This characterizes the projection-formula comparison using
forward maps only. -/
def IsDiagonalStructureSheafTensorComparison
    [RingedSpace.ModuleDerived.Tensor.Has X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.Tensor.Has
      (Limits.pullback X.hom X.hom).toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X.left.toRingedSpace]
    (K M : Scheme.DerivedQCoh X.left)
    (e : Scheme.DerivedQCoh.tensorObj
        (Scheme.DerivedQCoh.pushforwardStructureSheaf (pullback.diagonal X.hom))
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)) ≅
      (Scheme.DerivedQCoh.pushforwardCohomologyIn (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj K M)) : Prop :=
  let d := (pullback.diagonal X.hom).toShHom
  let U := Scheme.DerivedQCoh.structureSheaf X.left
  let S := Scheme.DerivedQCoh.pushforwardStructureSheaf (pullback.diagonal X.hom)
  let E := Scheme.DerivedQCoh.tensorObj
    ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
    ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)
  let T := Scheme.DerivedQCoh.tensorObj K M
  let a := RingedSpace.moduleDerivedAdjunction d
  let s : S.obj ⟶ (RingedSpace.moduleDerivedPushforward d).obj U.obj :=
    RingedSpace.moduleDerivedPushforward.comparison d
      ((RingedSpace.Hom.pushforward d).obj (SheafOfModules.unit X.left.ringCatSheaf))
      (SheafOfModules.unit X.left.ringCatSheaf) (𝟙 _)
  let r := (RingedSpace.modulePullbackDerived d).map s ≫ a.counit.app U.obj
  ∃ e₁ : (Scheme.DerivedQCoh.pullback (pullback.diagonal X.hom)).obj E ≅ T,
    IsPullbackDiagonalTensorComparison X K M e₁ ∧
    ∃ τ : RingedSpace.ModuleDerived.Tensor.functor
          (Limits.pullback X.hom X.hom).toRingedSpace ⋙
          RingedSpace.modulePullbackDerived d ≅
        (RingedSpace.modulePullbackDerived d).prod
            (RingedSpace.modulePullbackDerived d) ⋙
          RingedSpace.ModuleDerived.Tensor.functor X.left.toRingedSpace,
      RingedSpace.ModuleDerived.Pullback.IsTensorComparison d τ ∧
      (a.homEquiv (Scheme.DerivedQCoh.tensorObj S E).obj T.obj).symm
          (e.hom.hom ≫
            ((Scheme.DerivedQCoh.pushforwardCohomologyIn.inclusionIso
              (pullback.diagonal X.hom)).app T).hom) =
        ((Scheme.DerivedQCoh.pullback.inclusionIso (pullback.diagonal X.hom)).app
          (Scheme.DerivedQCoh.tensorObj S E)).hom ≫
        (RingedSpace.modulePullbackDerived d).map
          (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E.obj S.obj).hom ≫
        τ.hom.app (S.obj, E.obj) ≫
        RingedSpace.ModuleDerived.Tensor.map r
          (((Scheme.DerivedQCoh.pullback.inclusionIso
            (pullback.diagonal X.hom)).app E).inv ≫ e₁.hom.hom) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp T.obj U.obj).inv ≫
        (Scheme.DerivedQCoh.tensorObjIsoTensor U T).hom ≫
        ((Scheme.DerivedQCoh.structureSheafUnitIso X.left).hom ⊗ₘ 𝟙 T.obj) ≫
        (λ_ T.obj).hom

/-- The canonical projection-formula comparison of 0B0T. The K-flat tensor laws are
asserted to exist, rather than added as hypotheses on the source-facing statement. All witnesses
remain inside `Prop`; no inverse or monoidal structure is selected from an admitted proof. -/
theorem diagonalStructureSheafTensor_exists_canonical (K M : Scheme.DerivedQCoh X.left) :
    letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor X.left
    letI := Scheme.ModuleDerived.ProjectionFormula.hasDerivedTensorBifunctor
      (Limits.pullback X.hom X.hom)
    ∃ (hTensor : RingedSpace.ModuleDerived.KFlat.TensorDescends X.left.toRingedSpace)
      (hLocalization : RingedSpace.ModuleDerived.KFlat.IsLocalization X.left.toRingedSpace),
    letI := hTensor
    letI := hLocalization
    ∃ e : Scheme.DerivedQCoh.tensorObj
        (Scheme.DerivedQCoh.pushforwardStructureSheaf (pullback.diagonal X.hom))
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)) ≅
      (Scheme.DerivedQCoh.pushforwardCohomologyIn (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj K M),
      IsDiagonalStructureSheafTensorComparison X K M e := sorry

/-- Tensoring the diagonal structure sheaf with an exterior tensor is the diagonal pushforward
   of the tensor on the diagonal. -/
theorem diagonalStructureSheafTensor_isomorphic (K M : Scheme.DerivedQCoh X.left) :
    IsIsomorphic
      (Scheme.DerivedQCoh.tensorObj
        (Scheme.DerivedQCoh.pushforwardStructureSheaf (pullback.diagonal X.hom))
        (Scheme.DerivedQCoh.tensorObj
          ((Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K)
          ((Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M)))
      ((Scheme.DerivedQCoh.pushforwardCohomologyIn (pullback.diagonal X.hom)).obj
        (Scheme.DerivedQCoh.tensorObj K M)) := by
  obtain ⟨_, _, e, _⟩ := diagonalStructureSheafTensor_exists_canonical X K M
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Tor comparison is induced on degree `-i` cohomology by the canonical derived
comparison. The right vertical comparison is normalized by the cochain pushforward unit and the
ordinary homology comparison. The left vertical comparison uses the existing, explicit
`tensorComparisonOf` on every pair of K-flat resolutions, so no resolution is selected from an
admitted existence theorem. -/
def IsTorDiagonalComparison
    [RingedSpace.ModuleDerived.Tensor.Has X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.Tensor.Has
      (Limits.pullback X.hom X.hom).toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends
      (Limits.pullback X.hom X.hom).toRingedSpace]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization
      (Limits.pullback X.hom X.hom).toRingedSpace]
    [hExact : (RingedSpace.Hom.pushforward
      (pullback.diagonal X.hom).toShHom).PreservesHomology]
    [HomotopyCategory.KFlat.HasResolutions (Limits.pullback X.hom X.hom).Modules]
    (F G : X.left.Modules) (i : ℕ)
    (e : RingedSpace.ModuleDerived.tor i
        ((Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
          (SheafOfModules.unit X.left.ringCatSheaf))
        (Scheme.Modules.externalTensorProduct X.hom X.hom F G) ≅
      (Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
        (RingedSpace.ModuleDerived.tor i F G)) : Prop :=
  let P := Limits.pullback X.hom X.hom
  let d := (pullback.diagonal X.hom).toShHom
  let H := DerivedCategory.homologyFunctor X.left.Modules (-(i : ℤ))
  let H₂ := DerivedCategory.homologyFunctor P.Modules (-(i : ℤ))
  let f : X.left.Modules ⥤ P.Modules := RingedSpace.Hom.pushforward d
  letI : f.PreservesZeroMorphisms := inferInstanceAs
    ((RingedSpace.Hom.pushforward (pullback.diagonal X.hom).toShHom).PreservesZeroMorphisms)
  letI : f.PreservesHomology := hExact
  ∃ (hF : Scheme.ModuleDerived.quasicoherentProperty X.left
        ((DerivedCategory.singleFunctor X.left.Modules 0).obj F))
    (hG : Scheme.ModuleDerived.quasicoherentProperty X.left
        ((DerivedCategory.singleFunctor X.left.Modules 0).obj G)),
  let K : Scheme.DerivedQCoh X.left := ⟨_, hF⟩
  let M : Scheme.DerivedQCoh X.left := ⟨_, hG⟩
  let A := (Scheme.DerivedQCoh.pullback (pullback.fst X.hom X.hom)).obj K
  let B := (Scheme.DerivedQCoh.pullback (pullback.snd X.hom X.hom)).obj M
  let E := Scheme.DerivedQCoh.tensorObj A B
  let S := Scheme.DerivedQCoh.pushforwardStructureSheaf (pullback.diagonal X.hom)
  let T := Scheme.DerivedQCoh.tensorObj K M
  ∃ e₃ : Scheme.DerivedQCoh.tensorObj S E ≅
        (Scheme.DerivedQCoh.pushforwardCohomologyIn (pullback.diagonal X.hom)).obj T,
    IsDiagonalStructureSheafTensorComparison X K M e₃ ∧
    ∃ b : RingedSpace.moduleDerivedPushforward d ⋙ H₂ ≅ H ⋙ f,
      (∀ C : CochainComplex X.left.Modules ℤ,
        IsIso ((RingedSpace.moduleDerivedPushforward.unit d).app C)) ∧
      (∀ C : CochainComplex X.left.Modules ℤ,
        H₂.map ((RingedSpace.moduleDerivedPushforward.unit d).app C) ≫
            b.hom.app (DerivedCategory.Q.obj C) =
          (DerivedCategory.homologyFunctorFactors P.Modules (-(i : ℤ))).hom.app
              ((Functor.mapHomologicalComplex
                (RingedSpace.Hom.pushforward (pullback.diagonal X.hom).toShHom)
                (ComplexShape.up ℤ)).obj C) ≫
            ((C.sc (-(i : ℤ))).mapHomologyIso f).hom ≫
            f.map ((DerivedCategory.homologyFunctorFactors X.left.Modules
              (-(i : ℤ))).inv.app C)) ∧
      ∀ (R₁ R₂ : HomotopyCategory.KFlat P.Modules)
        (r₁ : R₁.obj ⟶ (HomotopyCategory.quotient P.Modules (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor P.Modules 0).obj
            ((Scheme.Modules.pullback (pullback.fst X.hom X.hom)).obj F)))
        (r₂ : R₂.obj ⟶ (HomotopyCategory.quotient P.Modules (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor P.Modules 0).obj
            ((Scheme.Modules.pullback (pullback.snd X.hom X.hom)).obj G)))
        (hr₁ : HomotopyCategory.quasiIso P.Modules (ComplexShape.up ℤ) r₁)
        (hr₂ : HomotopyCategory.quasiIso P.Modules (ComplexShape.up ℤ) r₂),
      let c := (Scheme.DerivedQCoh.tensorObjIsoTensor A B).hom ≫
        (((Scheme.DerivedQCoh.pullback.inclusionIso
              (pullback.fst X.hom X.hom)).app K).hom ⊗ₘ
          ((Scheme.DerivedQCoh.pullback.inclusionIso
              (pullback.snd X.hom X.hom)).app M).hom) ≫
        (Scheme.Modules.Kunneth.SingleSheaf.pullbackComparison
            (pullback.fst X.hom X.hom) F ⊗ₘ
          Scheme.Modules.Kunneth.SingleSheaf.pullbackComparison
            (pullback.snd X.hom X.hom) G) ≫
        Scheme.Modules.Kunneth.SingleSheaf.tensorComparisonOf
          ((Scheme.Modules.pullback (pullback.fst X.hom X.hom)).obj F)
          ((Scheme.Modules.pullback (pullback.snd X.hom X.hom)).obj G)
          R₁ R₂ r₁ r₂ hr₁ hr₂
      IsIso c ∧
      H₂.map (RingedSpace.ModuleDerived.Tensor.map (𝟙 S.obj) c) ≫ e.hom =
        H₂.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E.obj S.obj).inv ≫
        H₂.map (e₃.hom.hom ≫
          ((Scheme.DerivedQCoh.pushforwardCohomologyIn.inclusionIso
            (pullback.diagonal X.hom)).app T).hom) ≫
        b.hom.app T.obj ≫
        f.map (H.map (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp M.obj K.obj).hom)

/-- The canonical Tor comparison in 0B0T is the cohomology of its derived comparison,
with the usual derived-to-underived external tensor and exact-pushforward identifications.
The K-flat and exactness laws occur in the conclusion, so no additional hypothesis is imposed
on coherent sheaves on a regular variety. No data are extracted from this existence statement. -/
theorem torDiagonal_exists_canonical (F G : X.left.Modules)
    [F.IsCoherent] [G.IsCoherent]
    [RingedSpace.ModuleDerived.Tensor.Has X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.Tensor.Has
      (Limits.pullback X.hom X.hom).toRingedSpace] (i : ℕ) :
    ∃ (hTensor : RingedSpace.ModuleDerived.KFlat.TensorDescends X.left.toRingedSpace)
      (hLocalization : RingedSpace.ModuleDerived.KFlat.IsLocalization X.left.toRingedSpace)
      (hTensor₂ : RingedSpace.ModuleDerived.KFlat.TensorDescends
        (Limits.pullback X.hom X.hom).toRingedSpace)
      (hLocalization₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization
        (Limits.pullback X.hom X.hom).toRingedSpace)
      (hResolutions : HomotopyCategory.KFlat.HasResolutions
        (Limits.pullback X.hom X.hom).Modules)
      (hHomology : (RingedSpace.Hom.pushforward
        (pullback.diagonal X.hom).toShHom).PreservesHomology),
    letI := hTensor
    letI := hLocalization
    letI := hTensor₂
    letI := hLocalization₂
    letI := hHomology
    letI := hResolutions
    ∃ e : RingedSpace.ModuleDerived.tor i
        ((Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
          (SheafOfModules.unit X.left.ringCatSheaf))
        (Scheme.Modules.externalTensorProduct X.hom X.hom F G) ≅
      (Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
        (RingedSpace.ModuleDerived.tor i F G),
      IsTorDiagonalComparison X F G i e := sorry

/-- The diagonal Tor comparison for coherent modules on a regular variety. -/
theorem torDiagonal_isomorphic (F G : X.left.Modules)
    [F.IsCoherent] [G.IsCoherent]
    [RingedSpace.ModuleDerived.Tensor.Has X.left.toRingedSpace]
    [RingedSpace.ModuleDerived.Tensor.Has
      (Limits.pullback X.hom X.hom).toRingedSpace] (i : ℕ) :
    IsIsomorphic
      (RingedSpace.ModuleDerived.tor i
        ((Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
          (SheafOfModules.unit X.left.ringCatSheaf))
        (Scheme.Modules.externalTensorProduct X.hom X.hom F G))
      ((Scheme.Modules.pushforward (pullback.diagonal X.hom)).obj
        (RingedSpace.ModuleDerived.tor i F G)) := by
  obtain ⟨_, _, _, _, _, _, e, _⟩ := torDiagonal_exists_canonical X F G i
  exact ⟨e⟩

end AlgebraicGeometry.SchemeOverField
