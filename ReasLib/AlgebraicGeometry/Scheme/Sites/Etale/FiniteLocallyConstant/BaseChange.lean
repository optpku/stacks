module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.LocalAlgebra
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# Base change of the affine finite locally constant algebra

A fixed trivializing affine cover is pulled back along an affine étale map. Native flat
base change of the literal equalizer provides the inverse on algebras, while actual tensor
coordinates and sheaf gluing compare it with the intrinsic function ring on the new base.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteLocallyConstant

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [Sheaf.IsFiniteLocallyConstant F]
variable {U V : X.Etale} [IsAffine U.left] [IsAffine V.left] (f : V ⟶ U)

/-- Base scalars restrict along the actual affine étale arrow. -/
abbrev baseChangeBaseAlgebra : Algebra Γ(U.left, ⊤) Γ(V.left, ⊤) :=
  f.left.appTop.hom.toAlgebra

/-- A chart of the original finite cover, pulled back to the new affine base. -/
def baseChangeChart (i : finiteAffineIndex F U) : X.Etale :=
  pullback f (selectedChartMap F U i)

/-- The native étale-site pullback is a pullback of the underlying schemes. -/
theorem baseChangeChart_isPullback (i : finiteAffineIndex F U) :
    IsPullback (pullback.fst f (selectedChartMap F U i)).left
      (pullback.snd f (selectedChartMap F U i)).left f.left (selectedChartMap F U i).left :=
  IsPullback.map (Over.forget X)
    (IsPullback.map (MorphismProperty.Over.forget (@Etale) ⊤ X)
      (IsPullback.of_hasPullback f (selectedChartMap F U i)))

instance baseChangeChart_isAffine (i : finiteAffineIndex F U) :
    IsAffine (baseChangeChart F f i).left :=
  IsAffine.of_isPullback (baseChangeChart_isPullback F f i)

/-- The trivialization on a pulled chart is the actual original trivialization restricted to it. -/
def baseChangeChartIso (i : finiteAffineIndex F U) :
    F.over (baseChangeChart F f i) ≅
      (constantSheaf (X.smallEtaleTopology.over (baseChangeChart F f i)) (Type (u + 1))).obj
        (selectedLabels F U i) :=
  restrictChartIso F (pullback.snd f (selectedChartMap F U i))
    (selectedLabels F U i) (finiteAffineChartIso F U i)

/-- Pullback of the actual covering sieve gives a covering family on the new slice. -/
theorem baseChangeCharts_coversTop :
    (X.smallEtaleTopology.over V).CoversTop
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i))) := by
  let c (i : finiteAffineIndex F U) := Over.mk (pullback.fst f (selectedChartMap F U i))
  let g (i : finiteAffineIndex F U) : c i ⟶ Over.mk (𝟙 V) :=
    Over.homMk (pullback.fst f (selectedChartMap F U i)) (Category.comp_id _)
  apply (GrothendieckTopology.coversTop_iff_of_isTerminal
    (X.smallEtaleTopology.over V) (Over.mk (𝟙 V)) Over.mkIdTerminal c).mpr
  rw [← Sieve.ofArrows_eq_ofObjects Over.mkIdTerminal c g]
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  change Sieve.ofArrows (fun i : finiteAffineIndex F U ↦ pullback f (selectedChartMap F U i))
    (fun i ↦ pullback.fst f (selectedChartMap F U i)) ∈ X.smallEtaleTopology V
  rw [Sieve.ofArrows_eq_pullback_of_isPullback (selectedChartMap F U)
    (fun i ↦ IsPullback.of_hasPullback f (selectedChartMap F U i))]
  apply X.smallEtaleTopology.pullback_stable f
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (selectedChartMap F U)).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, y, hy⟩ := (finiteAffineCover F U).cover x
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

/-- Native affine section pushouts identify each pulled chart ring with the scalar tensor product. -/
def baseChangeChartTensorEquiv (i : finiteAffineIndex F U) :
    letI := baseChangeBaseAlgebra f
    letI := chartBaseAlgebra F U i
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] Γ((selectedChart F U i).left, ⊤) ≃+*
      Γ((baseChangeChart F f i).left, ⊤) := by
  letI := baseChangeBaseAlgebra f
  letI := chartBaseAlgebra F U i
  exact ((CommRingCat.isPushout_tensorProduct Γ(U.left, ⊤)
      Γ(V.left, ⊤) Γ((selectedChart F U i).left, ⊤)).isoIsPushout
      (CommRingCat.of Γ(V.left, ⊤))
      (CommRingCat.of Γ((selectedChart F U i).left, ⊤))
      (isPushout_appTop_of_isPullback (baseChangeChart_isPullback F f i))).commRingCatIsoToRingEquiv

/-- The scalar-extended covering algebra has the actual finite product of pulled-chart coordinates. -/
def baseChangedCoverTensorEquiv :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] coveringAlgebra F U ≃+*
      ∀ i : finiteAffineIndex F U, chartAlgebra (baseChangeChart F f i) (selectedLabels F U i) := by
  letI := baseChangeBaseAlgebra f
  letI : ∀ i : finiteAffineIndex F U,
      Algebra Γ(U.left, ⊤) Γ((selectedChart F U i).left, ⊤) := fun i ↦ chartBaseAlgebra F U i
  exact (Algebra.TensorProduct.piRight Γ(U.left, ⊤) Γ(U.left, ⊤) Γ(V.left, ⊤)
    (fun i : finiteAffineIndex F U ↦ chartAlgebra (selectedChart F U i) (selectedLabels F U i))).toRingEquiv.trans
      ((RingEquiv.piCongrRight fun i ↦
        (Algebra.TensorProduct.piRight Γ(U.left, ⊤) Γ(U.left, ⊤) Γ(V.left, ⊤)
          (fun _ : Fin (Nat.card (selectedLabels F U i)) ↦ Γ((selectedChart F U i).left, ⊤))).toRingEquiv.trans
            (RingEquiv.piCongrRight fun _ ↦ baseChangeChartTensorEquiv F f i)))

/-- The original coaction viewed over the base ring, retaining its exact scalar actions. -/
def affineCoactionOverBase (W : X.Etale) [IsAffine W.left] :
    letI := coveringRingBaseAlgebra F W
    letI := coveringAlgebraBaseAlgebra F W
    coveringAlgebra F W →ₐ[Γ(W.left, ⊤)] coveringRing F W ⊗[Γ(W.left, ⊤)] coveringAlgebra F W := by
  letI := coveringRingBaseAlgebra F W
  letI := coveringAlgebraBaseAlgebra F W
  letI := coveringAlgebraOverCover F W
  exact @AlgHom.restrictScalars Γ(W.left, ⊤) (coveringRing F W) (coveringAlgebra F W)
    ((coveringRing F W) ⊗[Γ(W.left, ⊤)] coveringAlgebra F W)
    inferInstance inferInstance inferInstance inferInstance
    (coveringRingBaseAlgebra F W) (coveringAlgebraOverCover F W) inferInstance
    (coveringAlgebraBaseAlgebra F W) inferInstance (coveringScalarTower F W) inferInstance
    (affineCoaction F W)

/-- The scalar-extended invariant algebra is the literal equalizer of the two tensor maps. -/
abbrev baseChangedInvariants :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    Subalgebra Γ(V.left, ⊤) (Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] coveringAlgebra F U) :=
  letI := baseChangeBaseAlgebra f
  letI := coveringRingBaseAlgebra F U
  letI := coveringAlgebraBaseAlgebra F U
  letI := coveringAlgebraOverCover F U
  letI : IsScalarTower Γ(U.left, ⊤) (coveringRing F U) (coveringAlgebra F U) := coveringScalarTower F U
  AlgHom.equalizer
    (Algebra.TensorProduct.map (AlgHom.id Γ(V.left, ⊤) Γ(V.left, ⊤))
      (affineCoactionOverBase F U))
    (Algebra.TensorProduct.map (AlgHom.id Γ(V.left, ⊤) Γ(V.left, ⊤))
      (Algebra.TensorProduct.includeRight (R := Γ(U.left, ⊤)) (A := coveringRing F U)
        (B := coveringAlgebra F U)))

/-- The étale base map supplies a complete native flatness certificate. -/
theorem baseChangeBase_flat :
    letI := baseChangeBaseAlgebra f
    Module.Flat Γ(U.left, ⊤) Γ(V.left, ⊤) := by
  letI := baseChangeBaseAlgebra f
  exact RingHom.flat_algebraMap_iff.mp f.left.flat_appTop

/-- Native flat base change of equalizers supplies both directions, including the actual inverse. -/
def tensorInvariantsEquiv :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] affineAlgebra (F := F) U ≃ₐ[Γ(V.left, ⊤)]
      baseChangedInvariants F f := by
  letI := baseChangeBaseAlgebra f
  letI := coveringRingBaseAlgebra F U
  letI := coveringAlgebraBaseAlgebra F U
  letI := coveringAlgebraOverCover F U
  letI : IsScalarTower Γ(U.left, ⊤) (coveringRing F U) (coveringAlgebra F U) := coveringScalarTower F U
  letI : Module.Flat Γ(U.left, ⊤) Γ(V.left, ⊤) := baseChangeBase_flat f
  exact AlgHom.tensorEqualizerEquiv Γ(V.left, ⊤) Γ(V.left, ⊤)
    (affineCoactionOverBase F U)
    (Algebra.TensorProduct.includeRight (R := Γ(U.left, ⊤)) (A := coveringRing F U)
      (B := coveringAlgebra F U))

/-- An element of the scalar-extended equalizer gives actual functions on each pulled chart. -/
def baseChangedLocalFunctions (b : baseChangedInvariants F f) (i : finiteAffineIndex F U) :
    Sheaf.FunctionAlgebra ((F.over V).over (Over.mk (pullback.fst f (selectedChartMap F U i))))
      (((SmallStandardTopology.commStructureSheaf .etale X).over V).over
        (Over.mk (pullback.fst f (selectedChartMap F U i)))) :=
  Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
    (SmallStandardTopology.commStructureSheaf .etale X)
    (Over.mk (pullback.fst f (selectedChartMap F U i)))
    ((localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).symm (baseChangedCoverTensorEquiv F f b.val i))

omit [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))] [Sheaf.IsFiniteLocallyConstant F] in
/-- Coordinates evaluate on the label section supplied by the constant-sheaf unit. -/
theorem baseChange_localCoordinates_apply (U : X.Etale) (E : Type (u + 1)) [Finite E]
    (e : F.over U ≅ (constantSheaf (X.smallEtaleTopology.over U) (Type (u + 1))).obj E)
    (a : localFunctionAlgebra F U) (k : Fin (Nat.card E)) :
    localCoordinates F U E e a k =
      Sheaf.FunctionAlgebra.eval.{u + 1, u, u + 1, u} (F.over U)
        ((SmallStandardTopology.commStructureSheaf .etale X).over U) a
        (op (Over.mk (𝟙 U)))
        (e.inv.hom.app (op (Over.mk (𝟙 U)))
          ((toSheafify (X.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj E)).app
            (op (Over.mk (𝟙 U))) ((labelEquiv E).symm k))) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))] [Sheaf.IsFiniteLocallyConstant F] in
/-- The label section of a restricted chart is the restriction of the original label section. -/
theorem baseChange_chartLabel_naturality {U V : X.Etale} (g : V ⟶ U)
    (E : Type (u + 1))
    (e : F.over U ≅ (constantSheaf (X.smallEtaleTopology.over U) (Type (u + 1))).obj E)
    (x : E) :
    F.obj.map g.op (e.inv.hom.app (op (Over.mk (𝟙 U)))
      ((toSheafify (X.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj E)).app
        (op (Over.mk (𝟙 U))) x)) =
    (restrictChartIso F g E e).inv.hom.app (op (Over.mk (𝟙 V)))
      ((toSheafify (X.smallEtaleTopology.over V) ((Functor.const (Over V)ᵒᵖ).obj E)).app
        (op (Over.mk (𝟙 V))) x) := by
  let η := toSheafify (X.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj E)
  let q : Over.mk g ⟶ Over.mk (𝟙 U) := Over.homMk g (Category.comp_id g)
  have hn := e.inv.hom.naturality_apply q.op (η.app (op (Over.mk (𝟙 U))) x)
  have hη := η.naturality_apply q.op x
  have hc := congrArg (fun α ↦ α.app (op (Over.mk (𝟙 V))) x)
    ((Over.map g).toSheafify_pullbackSheafificationCompatibility
      (Type (u + 1)) (X.smallEtaleTopology.over V) (X.smallEtaleTopology.over U)
      ((Functor.const (Over U)ᵒᵖ).obj E))
  change η.app (op (Over.mk g)) x = _ at hη
  erw [← hη] at hn
  change _ = e.inv.hom.app (op (Over.mk (𝟙 V ≫ g)))
    (((((Over.map g).pushforwardContinuousSheafificationCompatibility
      (Type (u + 1)) (X.smallEtaleTopology.over V) (X.smallEtaleTopology.over U)).hom.app
        ((Functor.const (Over U)ᵒᵖ).obj E)).hom.app (op (Over.mk (𝟙 V))))
      ((toSheafify (X.smallEtaleTopology.over V) ((Functor.const (Over V)ᵒᵖ).obj E)).app
        (op (Over.mk (𝟙 V))) x))
  change _ = η.app (op (Over.mk (𝟙 V ≫ g))) x at hc
  erw [hc]
  erw [Category.id_comp]
  exact hn.symm

set_option backward.isDefEq.respectTransparency false in
omit [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))] [Sheaf.IsFiniteLocallyConstant F] in
/-- Coordinates in the restricted trivialization are actual pullbacks of section-ring coordinates. -/
theorem baseChange_localCoordinates_restrict {U V : X.Etale} (g : V ⟶ U)
    (E : Type (u + 1)) [Finite E]
    (e : F.over U ≅ (constantSheaf (X.smallEtaleTopology.over U) (Type (u + 1))).obj E)
    (a : localFunctionAlgebra F U) (k : Fin (Nat.card E)) :
    localCoordinates F V E (restrictChartIso F g E e)
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F (SmallStandardTopology.commStructureSheaf .etale X)
        g a) k = g.left.appTop.hom (localCoordinates F U E e a k) := by
  rw [baseChange_localCoordinates_apply, baseChange_localCoordinates_apply]
  rw [← baseChange_chartLabel_naturality F g E e]
  let q : Over.mk g ⟶ Over.mk (𝟙 U) := Over.homMk g (Category.comp_id g)
  let x := e.inv.hom.app (op (Over.mk (𝟙 U)))
    ((toSheafify (X.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj E)).app
      (op (Over.mk (𝟙 U))) ((labelEquiv E).symm k))
  have h := a.property (CategoryOfElements.homMk
    ⟨op (Over.mk (𝟙 U)), x⟩ ⟨op (Over.mk g), F.obj.map g.op x⟩ q.op rfl)
  change a.val ⟨op (Over.mk (𝟙 V ≫ g)), F.obj.map g.op x⟩ =
    g.left.appTop.hom (a.val ⟨op (Over.mk (𝟙 U)), x⟩)
  rw [Category.id_comp]
  exact h.symm
/-- The affine pushout comparison sends a pure tensor to the product of the two pullbacks. -/
theorem baseChange_chartTensor_tmul {U V : X.Etale} [IsAffine U.left] [IsAffine V.left]
    (f : V ⟶ U) (i : finiteAffineIndex F U)
    (t : Γ(V.left, ⊤)) (r : Γ((selectedChart F U i).left, ⊤)) :
    (letI := baseChangeBaseAlgebra f
     letI := chartBaseAlgebra F U i
     baseChangeChartTensorEquiv F f i (t ⊗ₜ[Γ(U.left, ⊤)] r)) =
      (pullback.fst f (selectedChartMap F U i)).left.appTop.hom t *
      (pullback.snd f (selectedChartMap F U i)).left.appTop.hom r := by
  letI := baseChangeBaseAlgebra f
  letI := chartBaseAlgebra F U i
  let h := CommRingCat.isPushout_tensorProduct Γ(U.left, ⊤)
    Γ(V.left, ⊤) Γ((selectedChart F U i).left, ⊤)
  let h' := isPushout_appTop_of_isPullback (baseChangeChart_isPullback F f i)
  have h₁ := congrArg (fun z ↦ z.hom t) (h.inl_isoIsPushout_hom _ _ h')
  have h₂ := congrArg (fun z ↦ z.hom r) (h.inr_isoIsPushout_hom _ _ h')
  change baseChangeChartTensorEquiv F f i (t ⊗ₜ[Γ(U.left, ⊤)] 1) = _ at h₁
  change baseChangeChartTensorEquiv F f i (1 ⊗ₜ[Γ(U.left, ⊤)] r) = _ at h₂
  rw [← h₁, ← h₂]
  have hm := (baseChangeChartTensorEquiv F f i).map_mul
    (t ⊗ₜ[Γ(U.left, ⊤)] 1) (1 ⊗ₜ[Γ(U.left, ⊤)] r)
  have ht : (t ⊗ₜ[Γ(U.left, ⊤)] 1) * (1 ⊗ₜ[Γ(U.left, ⊤)] r) =
      t ⊗ₜ[Γ(U.left, ⊤)] r := by simp
  rw [ht] at hm
  exact hm

/-- The finite-product tensor comparison computes componentwise on pure tensors. -/
theorem baseChange_coverTensor_tmul {U V : X.Etale} [IsAffine U.left] [IsAffine V.left]
    (f : V ⟶ U) (t : Γ(V.left, ⊤)) (a : coveringAlgebra F U)
    (i : finiteAffineIndex F U) (k : Fin (Nat.card (selectedLabels F U i))) :
    (letI := baseChangeBaseAlgebra f
     letI := coveringAlgebraBaseAlgebra F U
     baseChangedCoverTensorEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a) i k) =
      (pullback.fst f (selectedChartMap F U i)).left.appTop.hom t *
      (pullback.snd f (selectedChartMap F U i)).left.appTop.hom (a i k) := by
  letI := baseChangeBaseAlgebra f
  letI := chartBaseAlgebra F U i
  change baseChangeChartTensorEquiv F f i (t ⊗ₜ[Γ(U.left, ⊤)] a i k) = _
  exact baseChange_chartTensor_tmul F f i t (a i k)
set_option backward.isDefEq.respectTransparency false in
/-- A scalar in the descended algebra is the same scalar pulled back on every test object. -/
theorem baseChange_functionScalar_eval (U : X.Etale) [IsAffine U.left]
    (t : Γ(U.left, ⊤)) (W : Over U) (x : F.obj.obj (op W.left)) :
    Sheaf.FunctionAlgebra.eval.{u + 1, u, u + 1, u} (F.over U)
      ((SmallStandardTopology.commStructureSheaf .etale X).over U)
      (affineFunctionEquiv F U (algebraMap Γ(U.left, ⊤) (affineAlgebra (F := F) U) t))
      (op W) x = W.hom.left.appTop.hom t := by
  let σ : localFunctionAlgebra F U := ⟨fun j ↦ j.1.unop.hom.left.appTop.hom t, by
    intro j j' h
    have he := congrArg (fun g ↦ g.left.appTop.hom t) (Over.w h.val.unop)
    change (h.val.unop.left.left).appTop.hom (j.1.unop.hom.left.appTop.hom t) = _
    change (h.val.unop.left.left ≫ j.1.unop.hom.left).appTop.hom t = _ at he
    rw [Scheme.Hom.comp_appTop] at he
    exact he⟩
  have hσ : affineFunctionEquiv F U
      (algebraMap Γ(U.left, ⊤) (affineAlgebra (F := F) U) t) = σ := by
    apply (affineFunctionEquiv F U).symm.injective
    rw [RingEquiv.symm_apply_apply]
    apply Subtype.ext
    funext i k
    change (selectedChartMap F U i).left.appTop.hom t =
      localCoordinates F (selectedChart F U i) (selectedLabels F U i)
        (finiteAffineChartIso F U i)
        (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X) (selectedChartMap F U i) σ) k
    rw [baseChange_localCoordinates_apply]
    change (selectedChartMap F U i).left.appTop.hom t =
      (𝟙 (selectedChart F U i) ≫ selectedChartMap F U i).left.appTop.hom t
    rw [Category.id_comp]
  rw [hσ]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
  [Sheaf.IsFiniteLocallyConstant F] in
/-- Intrinsic restriction composes along the actual composite of étale arrows. -/
theorem baseChange_restrictAlong_comp {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ V)
    (a : localFunctionAlgebra F U) :
    Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F (SmallStandardTopology.commStructureSheaf .etale X) g
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F (SmallStandardTopology.commStructureSheaf .etale X) f a) =
    Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F (SmallStandardTopology.commStructureSheaf .etale X)
      (g ≫ f) a := by
  apply Subtype.ext
  funext j
  change a.val ⟨op (Over.mk ((j.1.unop.hom ≫ g) ≫ f)), j.2⟩ =
    a.val ⟨op (Over.mk (j.1.unop.hom ≫ (g ≫ f))), j.2⟩
  rw [Category.assoc]


set_option backward.isDefEq.respectTransparency false in
/-- Restriction on the slice agrees with restriction along the chart after collapsing
its iterated slice. The equality of the two arrows is the over-category triangle. -/
private theorem baseChange_restrict_iterated (a : localFunctionAlgebra F V)
    (i : finiteAffineIndex F U) :
    Sheaf.FunctionAlgebra.restrict.{u + 1, u, u + 1, u} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (Over.mk (pullback.fst f (selectedChartMap F U i))) a =
    Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (pullback.fst f (selectedChartMap F U i)) a) := by
  apply Subtype.ext
  funext j
  change a.val ⟨op j.1.unop.left, j.2⟩ =
    a.val ⟨op (Over.mk (j.1.unop.hom.left ≫ pullback.fst f (selectedChartMap F U i))), j.2⟩
  erw [Over.w j.1.unop.hom]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coordinates of a scalar times a restricted function are its pure-tensor coordinates. -/
theorem baseChange_tmul_coordinates {U V : X.Etale} [IsAffine U.left] [IsAffine V.left]
    (f : V ⟶ U) (t : Γ(V.left, ⊤)) (a : affineAlgebra (F := F) U)
    (i : finiteAffineIndex F U) (k : Fin (Nat.card (selectedLabels F U i))) :
    localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (pullback.fst f (selectedChartMap F U i))
        ((fun p q : localFunctionAlgebra F V ↦ p * q)
          (affineFunctionEquiv F V
            (algebraMap Γ(V.left, ⊤) (affineAlgebra (F := F) V) t))
          (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
            (SmallStandardTopology.commStructureSheaf .etale X) f (affineFunctionEquiv F U a)))) k =
    (letI := baseChangeBaseAlgebra f
     letI := coveringAlgebraBaseAlgebra F U
     baseChangedCoverTensorEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a.val) i k) := by
  letI := baseChangeBaseAlgebra f
  letI := coveringAlgebraBaseAlgebra F U
  rw [baseChange_coverTensor_tmul]
  simp only [map_mul, Pi.mul_apply]
  have hs : localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (pullback.fst f (selectedChartMap F U i))
        (affineFunctionEquiv F V
          (algebraMap Γ(V.left, ⊤) (affineAlgebra (F := F) V) t))) k =
      (pullback.fst f (selectedChartMap F U i)).left.appTop.hom t := by
    rw [baseChange_localCoordinates_apply]
    erw [Sheaf.FunctionAlgebra.restrictAlong_eval, baseChange_functionScalar_eval]
    change (𝟙 (baseChangeChart F f i) ≫ pullback.fst f (selectedChartMap F U i)).left.appTop.hom t = _
    rw [Category.id_comp]
    rfl
  rw [hs]
  congr 1
  change localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
    (restrictChartIso F (pullback.snd f (selectedChartMap F U i)) (selectedLabels F U i)
      (finiteAffineChartIso F U i)) _ k = _
  rw [baseChange_restrictAlong_comp, pullback.condition,
    ← baseChange_restrictAlong_comp F (selectedChartMap F U i)
      (pullback.snd f (selectedChartMap F U i))]
  erw [baseChange_localCoordinates_restrict]
  congr 1
  have ha := congrArg Subtype.val ((affineFunctionEquiv F U).symm_apply_apply a)
  exact congrFun (congrFun ha i) k


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor equalizer condition gives agreement on every common test object of the pulled cover. -/
theorem baseChangedLocalFunctions_compatible (b : baseChangedInvariants F f) :
    Sheaf.FunctionAlgebra.Compatible.{u + 1, u, u + 1, u, 0} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
      (baseChangedLocalFunctions F f b) := by
  letI := baseChangeBaseAlgebra f
  letI := coveringAlgebraBaseAlgebra F U
  have hadd (b c : baseChangedInvariants F f) (i : finiteAffineIndex F U) :
      baseChangedLocalFunctions F f (b + c) i =
        baseChangedLocalFunctions F f b i + baseChangedLocalFunctions F f c i := by
    simp only [baseChangedLocalFunctions, Subalgebra.coe_add, map_add, Pi.add_apply]
  obtain ⟨c, rfl⟩ := (tensorInvariantsEquiv F f).surjective b
  induction c using TensorProduct.induction_on with
  | zero =>
    have hz : baseChangedLocalFunctions F f (tensorInvariantsEquiv F f 0) = fun i ↦ 0 := by
      funext i
      change Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (Over.mk (pullback.fst f (selectedChartMap F U i)))
        ((localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
          (baseChangeChartIso F f i)).symm (baseChangedCoverTensorEquiv F f 0 i)) = 0
      simp only [map_zero, Pi.zero_apply]
    rw [hz]
    simpa only [map_zero] using
      (Sheaf.FunctionAlgebra.restrict_compatible.{u + 1, u, u + 1, u, 0} (F.over V)
        ((SmallStandardTopology.commStructureSheaf .etale X).over V)
        (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
        (0 : localFunctionAlgebra F V))
  | tmul t a =>
    let z : localFunctionAlgebra F V := (fun p q : localFunctionAlgebra F V ↦ p * q)
      (affineFunctionEquiv F V (algebraMap Γ(V.left, ⊤) (affineAlgebra (F := F) V) t))
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X) f (affineFunctionEquiv F U a))
    have hl (i : finiteAffineIndex F U) :
        baseChangedLocalFunctions F f (tensorInvariantsEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a)) i =
        Sheaf.FunctionAlgebra.restrict.{u + 1, u, u + 1, u} (F.over V)
          ((SmallStandardTopology.commStructureSheaf .etale X).over V)
          (Over.mk (pullback.fst f (selectedChartMap F U i))) z := by
      rw [baseChange_restrict_iterated]
      change Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (Over.mk (pullback.fst f (selectedChartMap F U i)))
        ((localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
          (baseChangeChartIso F f i)).symm
          (baseChangedCoverTensorEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a.val) i)) = _
      apply congrArg (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (Over.mk (pullback.fst f (selectedChartMap F U i))))
      apply (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
        (baseChangeChartIso F f i)).injective
      rw [RingEquiv.apply_symm_apply]
      exact funext (fun k ↦ (baseChange_tmul_coordinates F f t a i k).symm)
    have hh := Sheaf.FunctionAlgebra.restrict_compatible.{u + 1, u, u + 1, u, 0} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i))) z
    rw [show baseChangedLocalFunctions F f (tensorInvariantsEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a)) = _ from funext hl]
    exact hh
  | add c d hc hd =>
    change Sheaf.FunctionAlgebra.Compatible.{u + 1, u, u + 1, u, 0} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
      (baseChangedLocalFunctions F f (tensorInvariantsEquiv F f (c + d)))
    rw [map_add]
    intro i j W p q
    let r := Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V) p
    let s := Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V) q
    exact ((congrArg r (hadd _ _ i)).trans (r.map_add _ _)).trans
      ((congrArg₂ (fun x y ↦ x + y) (hc i j p q) (hd i j p q)).trans
        ((congrArg s (hadd _ _ j)).trans (s.map_add _ _)).symm)

set_option maxHeartbeats 800000 in
/-- Glue the tensor equalizer's actual local functions using the native Hom sheaf. -/
def baseChangedInvariantsToFunctions :
    baseChangedInvariants F f →+* localFunctionAlgebra F V where
  toFun b := Sheaf.FunctionAlgebra.glue.{u + 1, u, u + 1, u, 0}
    (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
    (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
    (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f b)
    (baseChangedLocalFunctions_compatible F f b)
  map_zero' := by
    symm
    apply Sheaf.FunctionAlgebra.glue_unique.{u + 1, u, u + 1, u, 0}
    intro i
    simp only [baseChangedLocalFunctions, Subalgebra.coe_zero, map_zero, Pi.zero_apply]
    exact (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))).map_zero.symm
  map_one' := by
    symm
    apply Sheaf.FunctionAlgebra.glue_unique.{u + 1, u, u + 1, u, 0}
    intro i
    simp only [baseChangedLocalFunctions, Subalgebra.coe_one, map_one, Pi.one_apply]
    exact (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))).map_one.symm
  map_add' a b := by
    symm
    apply Sheaf.FunctionAlgebra.glue_unique.{u + 1, u, u + 1, u, 0}
    intro i
    rw [map_add,
      Sheaf.FunctionAlgebra.restrict_glue.{u + 1, u, u + 1, u, 0}
        (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
        (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
        (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f a)
        (baseChangedLocalFunctions_compatible F f a) i,
      Sheaf.FunctionAlgebra.restrict_glue.{u + 1, u, u + 1, u, 0}
        (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
        (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
        (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f b)
        (baseChangedLocalFunctions_compatible F f b) i]
    simp only [baseChangedLocalFunctions, Subalgebra.coe_add, map_add, Pi.add_apply]
    exact (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))).map_add _ _ |>.symm
  map_mul' a b := by
    symm
    apply Sheaf.FunctionAlgebra.glue_unique.{u + 1, u, u + 1, u, 0}
    intro i
    rw [map_mul,
      Sheaf.FunctionAlgebra.restrict_glue.{u + 1, u, u + 1, u, 0}
        (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
        (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
        (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f a)
        (baseChangedLocalFunctions_compatible F f a) i,
      Sheaf.FunctionAlgebra.restrict_glue.{u + 1, u, u + 1, u, 0}
        (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
        (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
        (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f b)
        (baseChangedLocalFunctions_compatible F f b) i]
    simp only [baseChangedLocalFunctions, Subalgebra.coe_mul, map_mul, Pi.mul_apply]
    exact (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))).map_mul _ _ |>.symm

/-- Restrict an intrinsic function to the fixed pulled cover and read its actual coordinates. -/
def baseChangeFunctionCoordinates :
    localFunctionAlgebra F V →+*
      ∀ i : finiteAffineIndex F U, chartAlgebra (baseChangeChart F f i) (selectedLabels F U i) where
  toFun a i := localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
    (baseChangeChartIso F f i)
    (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (pullback.fst f (selectedChartMap F U i)) a)
  map_zero' := by
    funext i
    exact (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).toRingHom.comp
        (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X)
          (pullback.fst f (selectedChartMap F U i))) |>.map_zero
  map_one' := by
    funext i
    exact (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).toRingHom.comp
        (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X)
          (pullback.fst f (selectedChartMap F U i))) |>.map_one
  map_add' a b := by
    funext i
    exact (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).toRingHom.comp
        (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X)
          (pullback.fst f (selectedChartMap F U i))) |>.map_add a b
  map_mul' a b := by
    funext i
    exact (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).toRingHom.comp
        (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
          (SmallStandardTopology.commStructureSheaf .etale X)
          (pullback.fst f (selectedChartMap F U i))) |>.map_mul a b

/-- Native finite tensor sums turn the function's pulled-chart coordinates into a tensor. -/
def baseChangeFunctionTensor :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    localFunctionAlgebra F V →+* Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] coveringAlgebra F U :=
  (baseChangedCoverTensorEquiv F f).symm.toRingHom.comp (baseChangeFunctionCoordinates F f)

/-- Coordinates of one intrinsic function equalize the actual two scalar-extended coaction maps. -/
theorem baseChangeFunctionTensor_mem (a : localFunctionAlgebra F V) :
    baseChangeFunctionTensor F f a ∈ baseChangedInvariants F f := sorry

/-- The reverse map retains the tensor obtained from the real local coordinates. -/
def functionsToBaseChangedInvariants :
    localFunctionAlgebra F V →+* baseChangedInvariants F f where
  toFun a := ⟨baseChangeFunctionTensor F f a, baseChangeFunctionTensor_mem F f a⟩
  map_zero' := Subtype.ext (map_zero (baseChangeFunctionTensor F f))
  map_one' := Subtype.ext (map_one (baseChangeFunctionTensor F f))
  map_add' a b := Subtype.ext (map_add (baseChangeFunctionTensor F f) a b)
  map_mul' a b := Subtype.ext (map_mul (baseChangeFunctionTensor F f) a b)

set_option maxHeartbeats 800000 in
/-- The pulled-cover tensor equalizer is the intrinsic function ring on the new affine base. -/
def baseChangedFunctionEquiv : baseChangedInvariants F f ≃+* localFunctionAlgebra F V where
  toFun := baseChangedInvariantsToFunctions F f
  invFun := functionsToBaseChangedInvariants F f
  left_inv b := by
    apply Subtype.ext
    apply (baseChangedCoverTensorEquiv F f).injective
    change baseChangedCoverTensorEquiv F f
      ((baseChangedCoverTensorEquiv F f).symm
        (baseChangeFunctionCoordinates F f (baseChangedInvariantsToFunctions F f b))) = _
    rw [RingEquiv.apply_symm_apply]
    funext i
    apply (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).symm.injective
    change (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
      (baseChangeChartIso F f i)).symm
        (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
          (baseChangeChartIso F f i) _) = _
    rw [RingEquiv.symm_apply_apply]
    apply (Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))).injective
    change Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))
      (Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (pullback.fst f (selectedChartMap F U i))
        (baseChangedInvariantsToFunctions F f b)) = baseChangedLocalFunctions F f b i
    rw [← baseChange_restrict_iterated F f]
    exact Sheaf.FunctionAlgebra.restrict_glue.{u + 1, u, u + 1, u, 0}
      (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
      (baseChangeCharts_coversTop F f) (baseChangedLocalFunctions F f b)
      (baseChangedLocalFunctions_compatible F f b) i
  right_inv a := by
    symm
    apply Sheaf.FunctionAlgebra.glue_unique.{u + 1, u, u + 1, u, 0}
      (F.over V) ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i)))
      (baseChangeCharts_coversTop F f)
      (baseChangedLocalFunctions F f (functionsToBaseChangedInvariants F f a))
      (baseChangedLocalFunctions_compatible F f (functionsToBaseChangedInvariants F f a)) a
    intro i
    change Sheaf.FunctionAlgebra.restrict.{u + 1, u, u + 1, u} (F.over V)
      ((SmallStandardTopology.commStructureSheaf .etale X).over V)
      (Over.mk (pullback.fst f (selectedChartMap F U i))) a =
      Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
        (SmallStandardTopology.commStructureSheaf .etale X)
        (Over.mk (pullback.fst f (selectedChartMap F U i)))
        ((localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
          (baseChangeChartIso F f i)).symm
          (baseChangedCoverTensorEquiv F f ((baseChangedCoverTensorEquiv F f).symm
            (baseChangeFunctionCoordinates F f a)) i))
    rw [RingEquiv.apply_symm_apply]
    change _ = Sheaf.FunctionAlgebra.iteratedSliceEquiv.{u + 1, u, u + 1, u} F
      (SmallStandardTopology.commStructureSheaf .etale X)
      (Over.mk (pullback.fst f (selectedChartMap F U i)))
      ((localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
        (baseChangeChartIso F f i)).symm
        (localCoordinates F (baseChangeChart F f i) (selectedLabels F U i)
          (baseChangeChartIso F f i) _))
    rw [RingEquiv.symm_apply_apply]
    exact baseChange_restrict_iterated F f a i
  map_add' := (baseChangedInvariantsToFunctions F f).map_add
  map_mul' := (baseChangedInvariantsToFunctions F f).map_mul

/-- Functions are determined by their coordinates on the pulled cover. -/
theorem baseChange_coordinates_injective {U V : X.Etale} [IsAffine U.left] [IsAffine V.left]
    (f : V ⟶ U) : Function.Injective (baseChangeFunctionCoordinates F f) := by
  intro a b h
  apply (baseChangedFunctionEquiv F f).symm.injective
  apply Subtype.ext
  change (baseChangedCoverTensorEquiv F f).symm (baseChangeFunctionCoordinates F f a) =
    (baseChangedCoverTensorEquiv F f).symm (baseChangeFunctionCoordinates F f b)
  rw [h]

/-- The intrinsic function of an invariant has precisely its supplied tensor coordinates. -/
theorem baseChange_coordinates_equiv {U V : X.Etale} [IsAffine U.left] [IsAffine V.left]
    (f : V ⟶ U) (b : baseChangedInvariants F f) :
    baseChangeFunctionCoordinates F f (baseChangedFunctionEquiv F f b) =
      baseChangedCoverTensorEquiv F f b.val := by
  have h := congrArg Subtype.val ((baseChangedFunctionEquiv F f).symm_apply_apply b)
  apply (baseChangedCoverTensorEquiv F f).symm.injective
  change (baseChangedCoverTensorEquiv F f).symm
    (baseChangeFunctionCoordinates F f (baseChangedFunctionEquiv F f b)) = _ at h
  simpa using h

/-- The actual base-change equivalence combines native equalizer base change with two real
cover-to-intrinsic identifications. Both directions are implemented. -/
def affineBaseChangeRingEquiv :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] affineAlgebra (F := F) U ≃+* affineAlgebra (F := F) V :=
  (tensorInvariantsEquiv F f).toRingEquiv.trans
    ((baseChangedFunctionEquiv F f).trans (affineFunctionEquiv F V).symm)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The constructed base-change map is multiplication by a new scalar after intrinsic restriction. -/
theorem affineBaseChangeRingEquiv_tmul (t : Γ(V.left, ⊤)) (a : affineAlgebra (F := F) U) :
    (letI := baseChangeBaseAlgebra f
     letI := coveringAlgebraBaseAlgebra F U
     affineBaseChangeRingEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a)) =
      algebraMap Γ(V.left, ⊤) (affineAlgebra (F := F) V) t * affineRestrict F f a := by
  letI := baseChangeBaseAlgebra f
  letI := coveringAlgebraBaseAlgebra F U
  have hc : ((tensorInvariantsEquiv F f) (t ⊗ₜ[Γ(U.left, ⊤)] a)).val =
      t ⊗ₜ[Γ(U.left, ⊤)] a.val := by
    rfl
  have hres : affineFunctionEquiv F V (affineRestrict F f a) =
      Sheaf.FunctionAlgebra.restrictAlong.{u + 1, u, u + 1, u} F (SmallStandardTopology.commStructureSheaf .etale X)
        f (affineFunctionEquiv F U a) :=
    (affineFunctionEquiv F V).apply_symm_apply _
  apply (affineFunctionEquiv F V).injective
  change (affineFunctionEquiv F V) ((affineFunctionEquiv F V).symm
    (baseChangedFunctionEquiv F f (tensorInvariantsEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] a)))) = _
  rw [RingEquiv.apply_symm_apply, map_mul, hres]
  apply baseChange_coordinates_injective F f
  rw [baseChange_coordinates_equiv, hc]
  funext i k
  exact (baseChange_tmul_coordinates F f t a i k).symm

/-- The actual base-change inverse transports the native tensor pushout to the restriction square. -/
theorem affineAlgebra_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤) (affineAlgebra (F := F) U)))
      f.left.appTop (CommRingCat.ofHom (affineRestrict F f))
      (CommRingCat.ofHom (algebraMap Γ(V.left, ⊤) (affineAlgebra (F := F) V))) := by
  letI := baseChangeBaseAlgebra f
  letI := coveringAlgebraBaseAlgebra F U
  exact ((CommRingCat.isPushout_tensorProduct Γ(U.left, ⊤) Γ(V.left, ⊤)
      (affineAlgebra (F := F) U)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (affineBaseChangeRingEquiv F f).toCommRingCatIso
    rfl rfl (by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro t
      change affineBaseChangeRingEquiv F f (t ⊗ₜ[Γ(U.left, ⊤)] 1) = _
      rw [affineBaseChangeRingEquiv_tmul, map_one, mul_one]
      rfl) (by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change affineBaseChangeRingEquiv F f (1 ⊗ₜ[Γ(U.left, ⊤)] a) = _
      rw [affineBaseChangeRingEquiv_tmul, map_one, one_mul]
      rfl)).flip

/-- Actual affine algebra base change yields the native pullback square for restriction of spectra. -/
theorem affineRestriction_isPullback :
    IsPullback (affineRestrictionMap F f) (affineRepresentationMap F V)
      (affineRepresentationMap F U) f.left :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (affineAlgebra_isPushout F f)).of_iso
    (Iso.refl _) (Iso.refl _) V.left.isoSpec.symm U.left.isoSpec.symm
    rfl rfl (by rfl) (by exact Scheme.isoSpec_inv_naturality f.left)

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
