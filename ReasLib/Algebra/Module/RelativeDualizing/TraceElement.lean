module

public import ReasLib.Algebra.Module.RelativeDualizing.Presentation
public import ReasLib.LinearAlgebra.Trace.Projective
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.Product
public import ReasLib.Algebra.Module.RelativeDualizing.Localization
public import ReasLib.RingTheory.QuasiFinite.BaseChange

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Algebra.FiniteType.QuasiFinite Localization.Away.Relative
open scoped Algebra.DualModule Algebra.Product TensorProduct TensorProduct.Right

universe u

namespace Algebra.RelativeDualizingModule.TraceElement

/-- The specified trace datum attached to a finite model `C` and a flat target
`B`: pull the structure map `C → B` back through the canonical Hom--tensor
comparison and then pass to the natural `C`-balanced tensor quotient. -/
noncomputable def traceFromComparison
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B]
    [Module.Finite A C] [Module.Flat A B] :
    Module.Dual A C ⊗[C] B := by
  letI : IsIso (Algebra.RelativeDualizingModule.homTensorComparisonHom A C B) :=
    Algebra.RelativeDualizingModule.homTensorComparison_isIso A C B
  exact Algebra.RelativeDualizingModule.dualTensorQuotient A C B
    ((asIso (Algebra.RelativeDualizingModule.homTensorComparisonHom A C B)).inv.hom
      ((IsScalarTower.toAlgHom A C B).toLinearMap))

/-- The defining inverse/comparison formula for the specified trace datum. -/
theorem traceFromComparison_spec
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B]
    [Module.Finite A C] [Module.Flat A B] :
    traceFromComparison A C B =
      Algebra.RelativeDualizingModule.dualTensorQuotient A C B
        ((asIso (Algebra.RelativeDualizingModule.homTensorComparisonHom A C B)).inv.hom
          ((IsScalarTower.toAlgHom A C B).toLinearMap)) := by
  rfl

/-- Any tensor representing the structure map under the specified Hom--tensor
comparison computes the trace after passing to the balanced quotient. This allows
base-change computations to use a concrete representative without unfolding the inverse. -/
theorem traceFromComparison_eq_quotient
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B]
    [Module.Finite A C] [Module.Flat A B]
    (t : Module.Dual A C ⊗[A] B)
    (ht : Algebra.RelativeDualizingModule.homTensorComparison A C B t =
      (IsScalarTower.toAlgHom A C B).toLinearMap) :
    traceFromComparison A C B =
      Algebra.RelativeDualizingModule.dualTensorQuotient A C B t := by
  let e := (asIso (Algebra.RelativeDualizingModule.homTensorComparisonHom A C B)).toLinearEquiv
  have h : e.symm (IsScalarTower.toAlgHom A C B).toLinearMap = t := by
    apply e.injective
    exact (e.apply_symm_apply _).trans ht.symm
  change Algebra.RelativeDualizingModule.dualTensorQuotient A C B
    (e.symm (IsScalarTower.toAlgHom A C B).toLinearMap) = _
  rw [h]

/-- Presentation comparison specification for the chosen trace datum.  It
states that changing a finite open model through the canonical comparison
identification transports the datum.  This follows from naturality of the
Hom--tensor comparison under restriction of functionals. -/
theorem traceFromComparison_presentation_compare
    (A C D B : Type u)
    [CommRing A] [CommRing C] [CommRing D] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A C] [Algebra A D] [Algebra C B] [Algebra D B]
    [Algebra A B] [IsScalarTower A C B] [IsScalarTower A D B]
    [Module.Finite A C] [Module.Finite A D] [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (hC : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C B))))
    (hD : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D B))))
    (h_injD : Function.Injective (algebraMap D B))
    (i : C →ₐ[A] D)
    (h_triangle : (algebraMap D B).comp i.toRingHom = algebraMap C B) :
    Algebra.RelativeDualizingModule.comparison A C D B h_quasiFinite hC hD h_injD i h_triangle
        (traceFromComparison A D B) = traceFromComparison A C B := by
  let r : Module.Dual A D →ₗ[A] Module.Dual A C :=
    { toFun := fun l => l.comp i.toLinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let t := _root_.TensorProduct.map r (LinearMap.id : B →ₗ[A] B)
  let eC := (asIso (homTensorComparisonHom A C B)).toLinearEquiv
  let eD := (asIso (homTensorComparisonHom A D B)).toLinearEquiv
  have naturality (z : Module.Dual A D ⊗[A] B) :
      homTensorComparison A C B (t z) =
        (homTensorComparison A D B z).comp i.toLinearMap := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => ext x; simp
    | tmul l b => rfl
    | add x y hx hy =>
        ext c
        simpa only [map_add, LinearMap.comp_apply, LinearMap.add_apply] using
          congrArg (fun f : C →ₗ[A] B => f c) (congrArg₂ (· + ·) hx hy)
  have quotient (z : Module.Dual A D ⊗[A] B) :
      comparison A C D B h_quasiFinite hC hD h_injD i h_triangle
          (dualTensorQuotient A D B z) = dualTensorQuotient A C B (t z) := by
    change (comparison A C D B h_quasiFinite hC hD h_injD i h_triangle).hom
      (dualTensorQuotient A D B z) = dualTensorQuotient A C B (t z)
    dsimp +instances only [RelativeDualizingModule.of, Algebra.DualModule.of, ModuleCat.of]
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul l b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have preimage :
      t (eD.symm (IsScalarTower.toAlgHom A D B).toLinearMap) =
        eC.symm (IsScalarTower.toAlgHom A C B).toLinearMap := by
    apply eC.injective
    change homTensorComparison A C B
        (t (eD.symm (IsScalarTower.toAlgHom A D B).toLinearMap)) = _
    rw [naturality]
    change (eD (eD.symm (IsScalarTower.toAlgHom A D B).toLinearMap)).comp
        i.toLinearMap = eC (eC.symm (IsScalarTower.toAlgHom A C B).toLinearMap)
    rw [eD.apply_symm_apply, eC.apply_symm_apply]
    ext x
    exact congrArg (fun f : C →+* B => f x) h_triangle
  change comparison A C D B h_quasiFinite hC hD h_injD i h_triangle
      (dualTensorQuotient A D B
        (eD.symm (IsScalarTower.toAlgHom A D B).toLinearMap)) =
    dualTensorQuotient A C B (eC.symm (IsScalarTower.toAlgHom A C B).toLinearMap)
  rw [quotient, preimage]

/-- The spectrum map induced by the canonical self-algebra structure is an open
immersion. -/
instance instIsOpenImmersionSpecMapIdentity (R : Type u) [CommRing R] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  change IsOpenImmersion (Spec.map (𝟙 (CommRingCat.of R)))
  rw [AlgebraicGeometry.Spec.map_id]
  infer_instance

/-- A finite factor of a product presentation of a flat base change is
projective. -/
theorem leftFactorProjectiveOfBaseChange
    (A B A₁ C D : Type u)
    [CommRing A] [CommRing B] [CommRing A₁] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A A₁] [Algebra A₁ C] [Algebra A₁ D]
    [Algebra B (C × D)] [Algebra A (C × D)]
    [IsScalarTower A B (C × D)] [IsScalarTower A A₁ (C × D)]
    [Module.Flat A B] [IsNoetherianRing A₁] [Module.Finite A₁ C]
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B (C × D)).toLinearMap) :
    Module.Projective A₁ C := by
  letI : Module.Flat A₁ (C × D) :=
    Module.Flat.isBaseChange A A₁ B (C × D) h_baseChange
  letI : Module.Flat A₁ C := Module.Flat.of_retract
    (LinearMap.inl A₁ C D) (LinearMap.fst A₁ C D) (by ext; rfl)
  exact Module.projectiveOfFiniteFlat A₁ C

/-- The right factor of a product presentation of a quasi-finite base change is
quasi-finite. -/
theorem rightFactorQuasiFiniteOfBaseChange
    (A B A₁ C D : Type u)
    [CommRing A] [CommRing B] [CommRing A₁] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A A₁] [Algebra A₁ C] [Algebra A₁ D]
    [Algebra B (C × D)] [Algebra A (C × D)]
    [IsScalarTower A B (C × D)] [IsScalarTower A A₁ (C × D)]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B (C × D)).toLinearMap) :
    Algebra.FiniteType.QuasiFinite A₁ D := by
  letI : Algebra.FiniteType A B := h_quasiFinite.1
  letI : Algebra.QuasiFinite A B := h_quasiFinite.2
  letI : Algebra.IsPushout A A₁ B (C × D) := ⟨h_baseChange⟩
  let e := Algebra.IsPushout.equiv A A₁ B (C × D)
  letI : Algebra.FiniteType A₁ (C × D) :=
    Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  letI : Algebra.QuasiFinite A₁ (C × D) :=
    Algebra.QuasiFinite.of_surjective_algHom e.toAlgHom e.surjective
  have hs : Function.Surjective (AlgHom.snd A₁ C D) := fun d ↦ ⟨(0, d), rfl⟩
  exact ⟨Algebra.FiniteType.of_surjective (AlgHom.snd A₁ C D) hs,
    Algebra.QuasiFinite.of_surjective_algHom (AlgHom.snd A₁ C D) hs⟩

/-- An element of a chosen presentation of a relative dualizing module is
universal when every admissible Noetherian base change and product presentation
sends its first component to the finite-projective trace tensor. -/
def IsUniversal
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B] (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (τ : Algebra.RelativeDualizingModule.of A B' B h_quasiFinite h_open) : Prop :=
  ∀ (A₁ C D D' : Type u)
    [CommRing A₁] [CommRing C] [CommRing D] [CommRing D']
    [IsNoetherianRing A₁] [IsNoetherianRing C] [IsNoetherianRing D]
    [Algebra A A₁] [Algebra A₁ C] [Algebra A₁ D'] [Algebra D' D]
    [Algebra A₁ D] [IsScalarTower A₁ D' D]
    [Algebra B' (C × D')] [Algebra B (C × D)]
    [Algebra A (C × D')] [IsScalarTower A B' (C × D')]
    [IsScalarTower A A₁ (C × D')]
    [Algebra A (C × D)] [IsScalarTower A B (C × D)]
    [IsScalarTower A A₁ (C × D)]
    [Algebra B' (C × D)] [IsScalarTower B' B (C × D)]
    [IsScalarTower B' (C × D') (C × D)]
    [Module.Finite A₁ C] [Module.Finite A₁ D']
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D' D)))]
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B (C × D)).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' (C × D')).toLinearMap),
    let hC : Algebra.FiniteType.QuasiFinite A₁ C :=
      Algebra.FiniteType.QuasiFinite.of_moduleFinite
    let hD : Algebra.FiniteType.QuasiFinite A₁ D :=
      rightFactorQuasiFiniteOfBaseChange A B A₁ C D h_quasiFinite h_baseChange
    let hCD := Algebra.FiniteType.QuasiFinite.prod hC hD
    (Algebra.RelativeDualizingModule.prodComparisonOf A₁ C C D' D hC hD
      (Algebra.RelativeDualizingModule.baseChangeOf A A₁ B' B (C × D') (C × D)
        h_quasiFinite hCD h_open inferInstance h_baseChange h_finiteModel τ)).1 =
      (@Algebra.FiniteProjective.trace A₁ C _ _ _ _
        (leftFactorProjectiveOfBaseChange A B A₁ C D h_baseChange)) ⊗ₜ[C] (1 : C)

/-- A universal trace element supplies its defining first-component equality
after every admissible base change and product presentation. -/
theorem IsUniversal.baseChange_fst
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B] (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (τ : Algebra.RelativeDualizingModule.of A B' B h_quasiFinite h_open)
    (hτ : IsUniversal A B' B h_quasiFinite h_open τ)
    (A₁ C D D' : Type u)
    [CommRing A₁] [CommRing C] [CommRing D] [CommRing D']
    [IsNoetherianRing A₁] [IsNoetherianRing C] [IsNoetherianRing D]
    [Algebra A A₁] [Algebra A₁ C] [Algebra A₁ D'] [Algebra D' D]
    [Algebra A₁ D] [IsScalarTower A₁ D' D]
    [Algebra B' (C × D')] [Algebra B (C × D)]
    [Algebra A (C × D')] [IsScalarTower A B' (C × D')]
    [IsScalarTower A A₁ (C × D')]
    [Algebra A (C × D)] [IsScalarTower A B (C × D)]
    [IsScalarTower A A₁ (C × D)]
    [Algebra B' (C × D)] [IsScalarTower B' B (C × D)]
    [IsScalarTower B' (C × D') (C × D)]
    [Module.Finite A₁ C] [Module.Finite A₁ D']
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D' D)))]
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B (C × D)).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' (C × D')).toLinearMap) :
    let hC : Algebra.FiniteType.QuasiFinite A₁ C :=
      Algebra.FiniteType.QuasiFinite.of_moduleFinite
    let hD : Algebra.FiniteType.QuasiFinite A₁ D :=
      rightFactorQuasiFiniteOfBaseChange A B A₁ C D h_quasiFinite h_baseChange
    let hCD := Algebra.FiniteType.QuasiFinite.prod hC hD
    (Algebra.RelativeDualizingModule.prodComparisonOf A₁ C C D' D hC hD
      (Algebra.RelativeDualizingModule.baseChangeOf A A₁ B' B (C × D') (C × D)
        h_quasiFinite hCD h_open inferInstance h_baseChange h_finiteModel τ)).1 =
      (@Algebra.FiniteProjective.trace A₁ C _ _ _ _
        (leftFactorProjectiveOfBaseChange A B A₁ C D h_baseChange)) ⊗ₜ[C] (1 : C) := by
  exact hτ A₁ C D D' h_baseChange h_finiteModel


/-- Finite-type quasi-finiteness is preserved by a base change presented through
`IsBaseChange`, rather than by the canonical tensor-product model. -/
theorem quasiFiniteOfBaseChange
    (A A₁ B B₁ : Type u)
    [CommRing A] [CommRing A₁] [CommRing B] [CommRing B₁]
    [Algebra A B] [Algebra A A₁] [Algebra A₁ B₁] [Algebra B B₁]
    [Algebra A B₁] [IsScalarTower A B B₁] [IsScalarTower A A₁ B₁]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B B₁).toLinearMap) :
    Algebra.FiniteType.QuasiFinite A₁ B₁ := by
  letI : Algebra.FiniteType A B := h_quasiFinite.1
  letI : Algebra.QuasiFinite A B := h_quasiFinite.2
  letI : Algebra.IsPushout A A₁ B B₁ := ⟨h_baseChange⟩
  let e := Algebra.IsPushout.equiv A A₁ B B₁
  exact ⟨Algebra.FiniteType.of_surjective e.toAlgHom e.surjective,
    Algebra.QuasiFinite.of_surjective_algHom e.toAlgHom e.surjective⟩

/-- A universal trace element remains universal after a Noetherian
base change presented by an `IsBaseChange` model. -/
theorem baseChange
    (A A₁ B' B B₁' B₁ : Type u)
    [CommRing A] [CommRing A₁] [CommRing B'] [CommRing B]
    [CommRing B₁'] [CommRing B₁]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing A₁] [IsNoetherianRing B₁]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A₁ B₁'] [Algebra B₁' B₁] [Algebra A₁ B₁]
    [IsScalarTower A₁ B₁' B₁]
    [Algebra A A₁] [Algebra B' B₁'] [Algebra B B₁]
    [Algebra A B₁'] [IsScalarTower A B' B₁'] [IsScalarTower A A₁ B₁']
    [Algebra A B₁] [IsScalarTower A B B₁] [IsScalarTower A A₁ B₁]
    [Algebra B' B₁] [IsScalarTower B' B B₁] [IsScalarTower B' B₁' B₁]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B'] [Module.Finite A₁ B₁']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁))))
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B B₁).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' B₁').toLinearMap)
    (τ : RelativeDualizingModule.of A B' B h_quasiFinite h_open)
    (hτ : IsUniversal A B' B h_quasiFinite h_open τ) :
    let h_flat₁ : Module.Flat A₁ B₁ :=
      Module.Flat.isBaseChange A A₁ B B₁ h_baseChange
    let h_quasiFinite₁ :=
      quasiFiniteOfBaseChange A A₁ B B₁ h_quasiFinite h_baseChange
    @IsUniversal A₁ B₁' B₁
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance h_flat₁
      h_quasiFinite₁ inferInstance h_open₁
      (baseChangeOf A A₁ B' B B₁' B₁ h_quasiFinite h_quasiFinite₁
        h_open h_open₁ h_baseChange h_finiteModel τ) := sorry

/-- A universal trace element over `Localization.Away f` remains
universal when viewed over the original Noetherian base ring. -/
theorem awayBase
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (f : A) [Algebra (Localization.Away f) B]
    [IsScalarTower A (Localization.Away f) B]
    [Module.Flat (Localization.Away f) B] :
    ∀ τ,
      @IsUniversal (Localization.Away f)
        (Localization.Away (algebraMap A B' f)) B
        inferInstance inferInstance inferInstance inferInstance inferInstance
        (mapAlgebra (algebraMap A B') f)
        (awayFactorMap A B' B f).toAlgebra inferInstance
        (awayFactorMap_isScalarTower A B' B f) inferInstance
        (quasiFiniteAwayBase A B h_quasiFinite f)
        (finiteAwayBase A B' f)
        (openAwayBase A B' B h_open f) τ →
      IsUniversal A B' B h_quasiFinite h_open
        ((awayBaseIso A B' B h_quasiFinite h_open f).inv τ) := sorry

/-- Localizing the target at `g` sends a universal trace element
to a universal trace element. -/
theorem awayTarget
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (g : B) (τ : RelativeDualizingModule.of A B' B h_quasiFinite h_open)
    (hτ : IsUniversal A B' B h_quasiFinite h_open τ) :
    IsUniversal A B' (Localization.Away g)
      (quasiFiniteAwayTarget A B h_quasiFinite g)
      (openAwayTarget B' B h_open g)
      ((awayTargetIso A B' B h_quasiFinite h_open g).hom
        (LocalizedModule.mk τ 1)) := sorry

/-- A section of the relative dualizing module is a universal trace
element if its image after localizing the target at each member of a
finite family generating the unit ideal is a universal trace element. -/
theorem of_localizationAway_unitIdeal
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (m : ℕ) (g : Fin m → B) (hunit : Ideal.span (Set.range g) = ⊤)
    (τ : RelativeDualizingModule.of A B' B h_quasiFinite h_open)
    (hτ : ∀ i, IsUniversal A B' (Localization.Away (g i))
      (quasiFiniteAwayTarget A B h_quasiFinite (g i))
      (openAwayTarget B' B h_open (g i))
      ((awayTargetIso A B' B h_quasiFinite h_open (g i)).hom
        (LocalizedModule.mk τ 1))) :
    IsUniversal A B' B h_quasiFinite h_open τ := sorry

/-- The first component of a universal trace element for a product
target is a universal trace element. -/
theorem prodFst
    (A B₁' B₁ B₂' B₂ : Type u)
    [CommRing A] [CommRing B₁'] [CommRing B₁] [CommRing B₂'] [CommRing B₂]
    [IsNoetherianRing A] [IsNoetherianRing B₁] [IsNoetherianRing B₂]
    [Algebra A B₁'] [Algebra B₁' B₁] [Algebra A B₁] [IsScalarTower A B₁' B₁]
    [Algebra A B₂'] [Algebra B₂' B₂] [Algebra A B₂] [IsScalarTower A B₂' B₂]
    [Module.Flat A (B₁ × B₂)] [Module.Flat A B₁] [Module.Flat A B₂]
    (h_quasiFinite₁ : Algebra.FiniteType.QuasiFinite A B₁)
    (h_quasiFinite₂ : Algebra.FiniteType.QuasiFinite A B₂)
    [Module.Finite A B₁'] [Module.Finite A B₂']
    [h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁)))]
    [h_open₂ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₂' B₂)))]
    (τ : RelativeDualizingModule.of A (B₁' × B₂') (B₁ × B₂)
      (prod h_quasiFinite₁ h_quasiFinite₂) inferInstance)
    (hτ : IsUniversal A (B₁' × B₂') (B₁ × B₂)
      (prod h_quasiFinite₁ h_quasiFinite₂)
      inferInstance τ) :
    IsUniversal A B₁' B₁ h_quasiFinite₁ h_open₁
      (prodComparisonOf A B₁' B₁ B₂' B₂ h_quasiFinite₁ h_quasiFinite₂ τ).1 := sorry

/-- The second component of a universal trace element for a product
target is a universal trace element. -/
theorem prodSnd
    (A B₁' B₁ B₂' B₂ : Type u)
    [CommRing A] [CommRing B₁'] [CommRing B₁] [CommRing B₂'] [CommRing B₂]
    [IsNoetherianRing A] [IsNoetherianRing B₁] [IsNoetherianRing B₂]
    [Algebra A B₁'] [Algebra B₁' B₁] [Algebra A B₁] [IsScalarTower A B₁' B₁]
    [Algebra A B₂'] [Algebra B₂' B₂] [Algebra A B₂] [IsScalarTower A B₂' B₂]
    [Module.Flat A (B₁ × B₂)] [Module.Flat A B₁] [Module.Flat A B₂]
    (h_quasiFinite₁ : Algebra.FiniteType.QuasiFinite A B₁)
    (h_quasiFinite₂ : Algebra.FiniteType.QuasiFinite A B₂)
    [Module.Finite A B₁'] [Module.Finite A B₂']
    [h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁)))]
    [h_open₂ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₂' B₂)))]
    (τ : RelativeDualizingModule.of A (B₁' × B₂') (B₁ × B₂)
      (prod h_quasiFinite₁ h_quasiFinite₂) inferInstance)
    (hτ : IsUniversal A (B₁' × B₂') (B₁ × B₂)
      (prod h_quasiFinite₁ h_quasiFinite₂)
      inferInstance τ) :
    IsUniversal A B₂' B₂ h_quasiFinite₂ h_open₂
      (prodComparisonOf A B₁' B₁ B₂' B₂ h_quasiFinite₁ h_quasiFinite₂ τ).2 := sorry


/-- Base change transports the canonical inverse Hom--tensor representative. -/
theorem traceFromComparison_baseChange
    (A A₁ : Type u) (B' B B₁' B₁ : Type u)
    [CommRing A] [CommRing A₁] [CommRing B'] [CommRing B]
    [CommRing B₁'] [CommRing B₁]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing A₁] [IsNoetherianRing B₁]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A₁ B₁'] [Algebra B₁' B₁] [Algebra A₁ B₁]
    [IsScalarTower A₁ B₁' B₁]
    [Algebra A A₁] [Algebra B' B₁'] [Algebra B B₁]
    [Algebra A B₁'] [IsScalarTower A B' B₁'] [IsScalarTower A A₁ B₁']
    [Algebra A B₁] [IsScalarTower A B B₁] [IsScalarTower A A₁ B₁]
    [Algebra B' B₁] [IsScalarTower B' B B₁] [IsScalarTower B' B₁' B₁]
    [Module.Flat A B] [Module.Flat A₁ B₁]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    (h_quasiFinite₁ : Algebra.FiniteType.QuasiFinite A₁ B₁)
    [Module.Finite A B'] [Module.Finite A₁ B₁']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁' B₁))))
    (h_baseChange : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B B₁).toLinearMap)
    (h_finiteModel : IsBaseChange A₁
      (IsScalarTower.toAlgHom A B' B₁').toLinearMap) :
    Algebra.RelativeDualizingModule.baseChangeOf A A₁ B' B B₁' B₁
      h_quasiFinite h_quasiFinite₁ h_open h_open₁ h_baseChange h_finiteModel
      (traceFromComparison A B' B) = traceFromComparison A₁ B₁' B₁ := by
  rw [traceFromComparison_spec, traceFromComparison_spec]
  let e := (asIso (homTensorComparisonHom A B' B)).toLinearEquiv
  let e₁ := (asIso (homTensorComparisonHom A₁ B₁' B₁)).toLinearEquiv
  let F : Module.Dual A B' →ₛₗ[algebraMap A A₁] Module.Dual A₁ B₁' :=
    { toFun := h_finiteModel.toDual
      map_add' := h_finiteModel.toDual.map_add
      map_smul' := by
        intro r l
        change h_finiteModel.toDual (r • l) = algebraMap A A₁ r • h_finiteModel.toDual l
        rw [map_smul]
        simp [Algebra.smul_def] }
  let G : B →ₛₗ[algebraMap A A₁] B₁ :=
    { toFun := algebraMap B B₁
      map_add' := map_add (algebraMap B B₁)
      map_smul' := by
        intro r b
        simp only [Algebra.smul_def, map_mul]
        rw [← IsScalarTower.algebraMap_apply A B B₁]
        rw [IsScalarTower.algebraMap_apply A A₁ B₁] }
  let T := _root_.TensorProduct.map F G
  let j_f : B' →ₗ[A] B₁' := (IsScalarTower.toAlgHom A B' B₁').toLinearMap
  have naturality (z : Module.Dual A B' ⊗[A] B) (b' : B') :
      homTensorComparison A₁ B₁' B₁ (T z) (j_f b') =
        algebraMap B B₁ (homTensorComparison A B' B z b') := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul l b =>
        change h_finiteModel.toDual l (j_f b') • algebraMap B B₁ b =
          algebraMap B B₁ (l b' • b)
        change h_finiteModel.toDual l
            ((IsScalarTower.toAlgHom A B' B₁').toLinearMap b') • algebraMap B B₁ b = _
        rw [h_finiteModel.toDual_comp_apply]
        simp only [map_smul, Algebra.smul_def]
        rw [map_mul]
        rw [← IsScalarTower.algebraMap_apply A A₁ B₁]
        rw [← IsScalarTower.algebraMap_apply A B B₁]
    | add x y hx hy =>
        simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hx hy
  have preimage :
      T (e.symm (IsScalarTower.toAlgHom A B' B).toLinearMap) =
        e₁.symm (IsScalarTower.toAlgHom A₁ B₁' B₁).toLinearMap := by
    apply e₁.injective
    rw [e₁.apply_symm_apply]
    change homTensorComparison A₁ B₁' B₁ (T
      (e.symm (IsScalarTower.toAlgHom A B' B).toLinearMap)) =
      (IsScalarTower.toAlgHom A₁ B₁' B₁).toLinearMap
    apply h_finiteModel.algHom_ext _ _
    intro b'
    rw [naturality]
    change algebraMap B B₁
      (e (e.symm (IsScalarTower.toAlgHom A B' B).toLinearMap) b') =
      (IsScalarTower.toAlgHom A₁ B₁' B₁).toLinearMap (j_f b')
    rw [e.apply_symm_apply]
    change algebraMap B B₁ ((IsScalarTower.toAlgHom A B' B) b') =
      (algebraMap B₁' B₁) (j_f b')
    calc
      algebraMap B B₁ ((IsScalarTower.toAlgHom A B' B) b') =
          algebraMap B' B₁ b' := by
            exact (congrArg (fun f : B' →+* B₁ => f b')
              (IsScalarTower.algebraMap_eq B' B B₁)).symm
      _ = algebraMap B₁' B₁ (j_f b') := by
        exact congrArg (fun f : B' →+* B₁ => f b')
          (IsScalarTower.algebraMap_eq B' B₁' B₁)
  have quotient (z : Module.Dual A B' ⊗[A] B) :
      Algebra.RelativeDualizingModule.baseChangeOf A A₁ B' B B₁' B₁
          h_quasiFinite h_quasiFinite₁ h_open h_open₁ h_baseChange h_finiteModel
          (Algebra.RelativeDualizingModule.dualTensorQuotient A B' B z) =
        Algebra.RelativeDualizingModule.dualTensorQuotient A₁ B₁' B₁ (T z) := by
    dsimp +instances only [Algebra.RelativeDualizingModule.of,
      Algebra.DualModule.of, ModuleCat.of]
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul f b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  change Algebra.RelativeDualizingModule.baseChangeOf A A₁ B' B B₁' B₁
      h_quasiFinite h_quasiFinite₁ h_open h_open₁ h_baseChange h_finiteModel
      (Algebra.RelativeDualizingModule.dualTensorQuotient A B' B
        (e.symm (IsScalarTower.toAlgHom A B' B).toLinearMap)) =
    Algebra.RelativeDualizingModule.dualTensorQuotient A₁ B₁' B₁
      (e₁.symm (IsScalarTower.toAlgHom A₁ B₁' B₁).toLinearMap)
  rw [quotient, preimage]

/-- The finite-projective algebra trace in a split finite-free presentation is
computed by the corresponding coordinate functionals. -/
theorem finiteProjectiveTrace_splitPresentation
    (A C : Type u)
    [CommRing A] [CommRing C] [IsNoetherianRing A] [Algebra A C]
    [Module.Finite A C] [Module.Projective A C]
    (p : LinearMap.SplitFreePresentation A C) :
    (∑ i : Fin p.rank,
      p.pi (Pi.single i (1 : A)) • ((LinearMap.proj (R := A) i).comp p.iota)) =
      (@Algebra.FiniteProjective.trace A C _ _ _ _
        (inferInstance : Module.Projective A C)) := by
  apply LinearMap.ext
  intro c
  rw [Algebra.FiniteProjective.trace_apply,
    LinearMap.FiniteProjective.trace_apply p]
  rw [LinearMap.trace_eq_matrix_trace A (Pi.basisFun A (Fin p.rank))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Pi.basisFun_apply, Pi.basisFun_repr, LinearMap.comp_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
  change (∑ i : Fin p.rank,
      (p.pi (Pi.single i (1 : A)) •
        ((LinearMap.proj (R := A) i).comp p.iota)) c) = _
  apply Finset.sum_congr rfl
  intro i hi
  change (p.pi (Pi.single i (1 : A)) •
      ((LinearMap.proj (R := A) i).comp p.iota)) c =
    p.iota (c * p.pi (Pi.single i (1 : A))) i
  rw [Algebra.DualModule.smul_apply]
  change p.iota (p.pi (Pi.single i (1 : A)) * c) i =
    p.iota (c * p.pi (Pi.single i (1 : A))) i
  rw [mul_comm]

/-- On the identity finite-projective presentation, the comparison trace is the
finite-projective algebra trace tensored with the unit. -/
theorem traceFromComparison_identity
    (A C : Type u)
    [CommRing A] [CommRing C] [IsNoetherianRing A]
    [Algebra A C] [Module.Finite A C] [Module.Projective A C]
    [Module.Flat A C] :
    traceFromComparison A C C =
      (@Algebra.FiniteProjective.trace A C _ _ _ _
        (inferInstance : Module.Projective A C)) ⊗ₜ[C] (1 : C) := by
  let p := LinearMap.splitFreePresentation A C
  let t : Module.Dual A C ⊗[A] C :=
    ∑ i : Fin p.rank,
      ((LinearMap.proj (R := A) i).comp p.iota) ⊗ₜ[A]
        p.pi (Pi.single i (1 : A))
  have ht : homTensorComparison A C C t = LinearMap.id := by
    ext c
    dsimp [t]
    simp only [map_sum, homTensorComparison_tmul, LinearMap.comp_apply,
      LinearMap.proj_apply]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_smulRight,
      LinearMap.comp_apply, LinearMap.proj_apply]
    change (∑ x : Fin p.rank, (p.iota c x) • p.pi (Pi.single x (1 : A))) = c
    have hsum : (∑ x : Fin p.rank, (p.iota c x) • (Pi.single x (1 : A))) =
        p.iota c := by
      ext i
      simp [Pi.single_apply, Finset.sum_eq_single]
    have hmap : (∑ x : Fin p.rank, (p.iota c x) • p.pi (Pi.single x (1 : A))) =
        p.pi (∑ x : Fin p.rank, (p.iota c x) • (Pi.single x (1 : A))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [p.pi.map_smul]
    rw [hmap, hsum]
    exact congrArg (fun f : C →ₗ[A] C => f c)
      p.pi_comp_iota
  have htracefunc := finiteProjectiveTrace_splitPresentation A C p
  rw [traceFromComparison_eq_quotient A C C t ht]
  change Algebra.RelativeDualizingModule.dualTensorQuotient A C C t = _
  dsimp [t]
  rw [map_sum]
  simp only [Algebra.RelativeDualizingModule.dualTensorQuotient_tmul]
  calc
    (∑ x : Fin p.rank,
        (LinearMap.proj (R := A) x).comp p.iota ⊗ₜ[C] p.pi (Pi.single x (1 : A))) =
      ∑ x : Fin p.rank,
        (p.pi (Pi.single x (1 : A)) • ((LinearMap.proj (R := A) x).comp p.iota)) ⊗ₜ[C] (1 : C) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx : p.pi (Pi.single x (1 : A)) =
              p.pi (Pi.single x (1 : A)) • (1 : C) := by
            simp [Algebra.smul_def]
          rw [hx, ← TensorProduct.smul_tmul]
          simp
    _ = (∑ x : Fin p.rank,
        p.pi (Pi.single x (1 : A)) • ((LinearMap.proj (R := A) x).comp p.iota)) ⊗ₜ[C] (1 : C) := by
          rw [TensorProduct.sum_tmul]
    _ = (@Algebra.FiniteProjective.trace A C _ _ _ _
        (inferInstance : Module.Projective A C)) ⊗ₜ[C] (1 : C) := by rw [htracefunc]

/-- The first component of the product comparison carries the explicit trace to
that of the finite factor. -/
theorem traceFromComparison_prod_fst
    (A C D' D : Type u)
    [CommRing A] [CommRing C] [CommRing D'] [CommRing D]
    [IsNoetherianRing A] [IsNoetherianRing C] [IsNoetherianRing D]
    [Algebra A C] [Algebra A D'] [Algebra D' D]
    [Algebra A D] [IsScalarTower A D' D]
    [Module.Finite A C] [Module.Finite A D']
    [Module.Flat A C] [Module.Flat A D] [Module.Flat A (C × D)]
    (hC : Algebra.FiniteType.QuasiFinite A C)
    (hD : Algebra.FiniteType.QuasiFinite A D)
    [h_openC : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C C)))]
    [h_openD : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D' D)))] :
    (Algebra.RelativeDualizingModule.prodComparisonOf A C C D' D hC hD
      (traceFromComparison A (C × D') (C × D))).1 =
      traceFromComparison A C C := by
  rw [traceFromComparison_spec, traceFromComparison_spec]
  let e := (asIso (homTensorComparisonHom A (C × D') (C × D))).toLinearEquiv
  let eC := (asIso (homTensorComparisonHom A C C)).toLinearEquiv
  let q : Module.Dual A (C × D') →ₗ[A] Module.Dual A C :=
    (LinearMap.fst A (Module.Dual A C) (Module.Dual A D')).comp
      (Module.dualProdDualEquivDual A C D').symm.toLinearMap
  let p : (C × D) →ₗ[A] C := LinearMap.fst A C D
  let T := _root_.TensorProduct.map q p
  have naturality (z : Module.Dual A (C × D') ⊗[A] (C × D)) (c : C) :
      homTensorComparison A C C (T z) c =
        (homTensorComparison A (C × D') (C × D) z (c, 0)).1 := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul l bc => rfl
    | add x y hx hy =>
        simpa only [map_add, LinearMap.add_apply, Prod.fst_add] using
          congrArg₂ (· + ·) hx hy
  have preimage :
      T (e.symm (IsScalarTower.toAlgHom A (C × D') (C × D)).toLinearMap) =
        eC.symm (IsScalarTower.toAlgHom A C C).toLinearMap := by
    apply eC.injective
    rw [eC.apply_symm_apply]
    change homTensorComparison A C C (T
      (e.symm (IsScalarTower.toAlgHom A (C × D') (C × D)).toLinearMap)) =
      (IsScalarTower.toAlgHom A C C).toLinearMap
    apply LinearMap.ext
    intro c
    rw [naturality]
    change (e (e.symm (IsScalarTower.toAlgHom A (C × D') (C × D)).toLinearMap)
      (c, 0)).1 = (IsScalarTower.toAlgHom A C C).toLinearMap c
    rw [e.apply_symm_apply]
    rfl
  have quotient (z : Module.Dual A (C × D') ⊗[A] (C × D)) :
      (Algebra.RelativeDualizingModule.prodComparisonOf A C C D' D hC hD
        (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) z)).1 =
      Algebra.RelativeDualizingModule.dualTensorQuotient A C C (T z) := by
    let P := Algebra.RelativeDualizingModule.prodComparisonOf A C C D' D hC hD
    change (P.hom
        (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) z)).1 =
      Algebra.RelativeDualizingModule.dualTensorQuotient A C C (T z)
    dsimp +instances only [Algebra.RelativeDualizingModule.of,
      Algebra.DualModule.of, ModuleCat.of]
    induction z using _root_.TensorProduct.induction_on with
    | zero =>
        rw [map_zero, map_zero]
        rfl
    | tmul l bc => rfl
    | add x y hx hy =>
        rw [T.map_add]
        rw [(Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D)).map_add]
        have hmap := P.hom.map_add
          (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) x)
          (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) y)
        exact (congrArg Prod.fst hmap).trans (by
          calc
            ((P.hom
              (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) x)) +
              (P.hom
                (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) y))).1 =
                ((P.hom
                  (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) x)).1 +
                 (P.hom
                  (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D) y)).1) := rfl
            _ = Algebra.RelativeDualizingModule.dualTensorQuotient A C C (T x) +
                Algebra.RelativeDualizingModule.dualTensorQuotient A C C (T y) :=
              congrArg₂ (· + ·) hx hy
            _ = Algebra.RelativeDualizingModule.dualTensorQuotient A C C (T x + T y) :=
              (Algebra.RelativeDualizingModule.dualTensorQuotient A C C).map_add _ _ |>.symm)
  change (Algebra.RelativeDualizingModule.prodComparisonOf A C C D' D hC hD
      (Algebra.RelativeDualizingModule.dualTensorQuotient A (C × D') (C × D)
        (e.symm (IsScalarTower.toAlgHom A (C × D') (C × D)).toLinearMap))).1 =
    Algebra.RelativeDualizingModule.dualTensorQuotient A C C
      (eC.symm (IsScalarTower.toAlgHom A C C).toLinearMap)
  rw [quotient, preimage]

/-- The explicit inverse/comparison trace satisfies the universal trace property.
This is the named ring-level construction obligation, not an existence choice. -/
theorem traceFromComparison_isUniversal
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    IsUniversal A B' B h_quasiFinite h_open
      (traceFromComparison A B' B) := by
  unfold IsUniversal
  intro A₁ C D D'
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_baseChange h_finiteModel
  letI : Module.Flat A₁ (C × D) :=
    Module.Flat.isBaseChange A A₁ B (C × D) h_baseChange
  letI : Module.Projective A₁ C :=
    leftFactorProjectiveOfBaseChange A B A₁ C D h_baseChange
  letI : Module.Flat A₁ D := Module.Flat.of_retract
    (LinearMap.inr A₁ C D) (LinearMap.snd A₁ C D) (by ext; rfl)
  let hC : Algebra.FiniteType.QuasiFinite A₁ C :=
    Algebra.FiniteType.QuasiFinite.of_moduleFinite
  let hD : Algebra.FiniteType.QuasiFinite A₁ D :=
    rightFactorQuasiFiniteOfBaseChange A B A₁ C D h_quasiFinite h_baseChange
  let hCD := Algebra.FiniteType.QuasiFinite.prod hC hD
  dsimp
  have hb := traceFromComparison_baseChange A A₁ B' B (C × D') (C × D)
    h_quasiFinite hCD h_open inferInstance h_baseChange h_finiteModel
  have hp := traceFromComparison_prod_fst A₁ C D' D hC hD
  have hi := traceFromComparison_identity A₁ C
  rw [hb, hp, hi]

/-- A flat quasi-finite algebra of Noetherian rings, presented by a finite
factorization whose spectrum map is an open immersion, admits a universal
trace element in the corresponding relative dualizing module. -/
theorem exists_of_flat_quasiFinite
    (A B' B : Type u)
    [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    ∃ τ : Algebra.RelativeDualizingModule.of A B' B h_quasiFinite h_open,
      IsUniversal A B' B h_quasiFinite h_open τ :=
  ⟨traceFromComparison A B' B,
    traceFromComparison_isUniversal A B' B h_quasiFinite h_open⟩

end Algebra.RelativeDualizingModule.TraceElement

/-- Any two universal trace elements in the same relative dualizing module are
equal. -/
theorem Algebra.RelativeDualizingModule.TraceElement.IsUniversal.eq
    {A B' B : Type u} [CommRing A] [CommRing B'] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Flat A B] {h_quasiFinite : Algebra.FiniteType.QuasiFinite A B}
    [Module.Finite A B']
    {h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))}
    {τ₁ τ₂ : Algebra.RelativeDualizingModule.of A B' B h_quasiFinite h_open}
    (hτ₁ : Algebra.RelativeDualizingModule.TraceElement.IsUniversal
      A B' B h_quasiFinite h_open τ₁)
    (hτ₂ : Algebra.RelativeDualizingModule.TraceElement.IsUniversal
      A B' B h_quasiFinite h_open τ₂) :
    τ₁ = τ₂ := sorry

namespace Algebra.RelativeDualizingModule

/-- The finite-projective trace functional, regarded as an element of the
identity presentation of the relative dualizing module. -/
noncomputable def finiteFlatTraceElement
    (A B : Type u) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] :
    RelativeDualizingModule.of A B B (.of_moduleFinite) inferInstance :=
  (@Algebra.FiniteProjective.trace A B _ _ _ _
    (Module.projectiveOfFiniteFlat A B)) ⊗ₜ[B] (1 : B)

/-- The canonical finite-flat trace element satisfies the universal base-change
and product characterization of a trace element. -/
theorem finiteFlatTraceElement_isTraceElement
    (A B : Type u) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] :
    TraceElement.IsUniversal A B B (.of_moduleFinite) inferInstance
      (finiteFlatTraceElement A B) := sorry

end Algebra.RelativeDualizingModule


namespace Algebra.RelativeDualizingModule.Presentation

/-- The Hom--tensor inverse and balanced quotient trace in a bundled presentation. -/
def traceElement {A B : CommRingCat.{u}} {phi : A ⟶ B} (P : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hflat : @Module.Flat A B _ _ phi.hom.toAlgebra.toModule) : P.module hA hB h :=
  @TraceElement.traceFromComparison A P.finiteModel B _ _ _ hA
    P.toFinite.hom.toAlgebra phi.hom.toAlgebra P.toTarget.hom.toAlgebra
    P.isScalarTower P.finite hflat

/-- The specified common-refinement isomorphism preserves the explicit trace. -/
theorem traceElement_canonicalIso
    {A B : CommRingCat.{u}} {phi : A ⟶ B} (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hflat : @Module.Flat A B _ _ phi.hom.toAlgebra.toModule) :
    (P.canonicalIso Q hA hB h).hom (P.traceElement hA hB h hflat) =
      Q.traceElement hA hB h hflat := by
  let R := P.tensor Q
  have hp : P.comparison R hA hB h (P.tensorLeft Q) (P.tensorLeft_triangle Q)
      (R.traceElement hA hB h hflat) = P.traceElement hA hB h hflat := by
    rw [comparison_eq_raw P R hA hB h (P.tensorTarget_range_subtype_injective Q)]
    exact @TraceElement.traceFromComparison_presentation_compare A P.finiteModel
      R.finiteModel B _ _ _ _ hA hB P.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra
      P.toTarget.hom.toAlgebra R.toTarget.hom.toAlgebra phi.hom.toAlgebra
      P.isScalarTower R.isScalarTower P.finite R.finite hflat (P.quasiFinite h)
      P.openImmersion R.openImmersion (P.tensorTarget_range_subtype_injective Q)
      (P.tensorLeft Q) (P.tensorLeft_triangle Q)
  have hq : Q.comparison R hA hB h (P.tensorRight Q) (P.tensorRight_triangle Q)
      (R.traceElement hA hB h hflat) = Q.traceElement hA hB h hflat := by
    rw [comparison_eq_raw Q R hA hB h (P.tensorTarget_range_subtype_injective Q)]
    exact @TraceElement.traceFromComparison_presentation_compare A Q.finiteModel
      R.finiteModel B _ _ _ _ hA hB Q.toFinite.hom.toAlgebra R.toFinite.hom.toAlgebra
      Q.toTarget.hom.toAlgebra R.toTarget.hom.toAlgebra phi.hom.toAlgebra
      Q.isScalarTower R.isScalarTower Q.finite R.finite hflat (Q.quasiFinite h)
      Q.openImmersion R.openImmersion (P.tensorTarget_range_subtype_injective Q)
      (P.tensorRight Q) (P.tensorRight_triangle Q)
  have triangle := comparison_canonicalIso P Q R hA hB h
    (P.tensorLeft Q) (P.tensorRight Q) (P.tensorLeft_triangle Q) (P.tensorRight_triangle Q)
  rw [← hp]
  exact (congrArg (fun g ↦ g (R.traceElement hA hB h hflat)) triangle).trans hq

/-- A refinement of finite/open models transports the explicit trace. -/
theorem traceElement_comparison
    {A B : CommRingCat.{u}} {phi : A ⟶ B} (P Q : Presentation phi)
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (hflat : @Module.Flat A B _ _ phi.hom.toAlgebra.toModule)
    (i : @AlgHom A P.finiteModel Q.finiteModel _ _ _
      P.toFinite.hom.toAlgebra Q.toFinite.hom.toAlgebra)
    (hi : Q.toTarget.hom.comp (refinementRingHom P Q i) = P.toTarget.hom) :
    P.comparison Q hA hB h i hi (Q.traceElement hA hB h hflat) =
      P.traceElement hA hB h hflat := by
  exact traceElement_canonicalIso Q P hA hB h hflat


set_option backward.isDefEq.respectTransparency false in
/-- Finite-dual base change carries the tensor representing the structure map to the
one representing the restricted structure map. Passing to the balanced quotient therefore
preserves the explicit trace, without using existence or uniqueness of universal traces. -/
theorem restrictFunction_trace
    {A B A' B' : CommRingCat.{u}} {phi : A ⟶ B} {psi : A' ⟶ B'}
    (P : Presentation phi) (a : A ⟶ A') (b : B ⟶ B')
    (comm : phi ≫ b = a ≫ psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hflat : @Module.Flat A B _ _ phi.hom.toAlgebra.toModule)
    (hflat' : @Module.Flat A' B' _ _ psi.hom.toAlgebra.toModule) :
    P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.traceElement hA hB h hflat) =
        (P.restrict a b comm ha hb).traceElement hA' hB' h' hflat' := by
  letI := hA
  letI := hA'
  letI := hB
  letI := hB'
  letI := P.toFinite.hom.toAlgebra
  letI := P.toTarget.hom.toAlgebra
  letI := phi.hom.toAlgebra
  letI := P.isScalarTower
  letI := P.finite
  letI := hflat
  letI := a.hom.toAlgebra
  let R := P.restrict a b comm ha hb
  letI := R.toFinite.hom.toAlgebra
  letI := R.toTarget.hom.toAlgebra
  letI := psi.hom.toAlgebra
  letI := R.isScalarTower
  letI := R.finite
  letI := hflat'
  have square (r : A) : b.hom (phi.hom r) = psi.hom (a.hom r) :=
    congrArg (fun f : A ⟶ B' ↦ f.hom r) comm
  let F : Module.Dual A P.finiteModel →ₛₗ[a.hom] Module.Dual A' R.finiteModel :=
    { toFun := baseChangeFunctional A A' P.finiteModel
      map_add' := (baseChangeFunctional A A' P.finiteModel).map_add
      map_smul' := by
        intro r l
        apply DFunLike.ext
        intro x
        change (Module.Dual.baseChange A' (r • l)) x =
          a.hom r * (Module.Dual.baseChange A' l) x
        rw [map_smul]
        rfl }
  let g : B →ₛₗ[a.hom] B' :=
    { toFun := b.hom
      map_add' := b.hom.map_add
      map_smul' := by
        intro r x
        change b.hom (phi.hom r * x) = psi.hom (a.hom r) * b.hom x
        rw [map_mul, square] }
  let T := _root_.TensorProduct.map F g
  let e := (asIso (homTensorComparisonHom A P.finiteModel B)).toLinearEquiv
  let eR := (asIso (homTensorComparisonHom A' R.finiteModel B')).toLinearEquiv
  have naturality (z : Module.Dual A P.finiteModel ⊗[A] B) (s : A') (c : P.finiteModel) :
      homTensorComparison A' R.finiteModel B' (T z) (s ⊗ₜ[A] c) =
        psi.hom s * b.hom (homTensorComparison A P.finiteModel B z c) := by
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul l x =>
        change psi.hom (a.hom (l c) * s) * b.hom x =
          psi.hom s * b.hom (phi.hom (l c) * x)
        rw [map_mul, map_mul, square]
        ring
    | add z w hz hw =>
        simpa only [map_add, LinearMap.add_apply, mul_add] using congrArg₂ (· + ·) hz hw
  have quotient (z : Module.Dual A P.finiteModel ⊗[A] B) :
      P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
        (dualTensorQuotient A P.finiteModel B z) =
          dualTensorQuotient A' R.finiteModel B' (T z) := by
    dsimp +instances only [Presentation.module, RelativeDualizingModule.of,
      Algebra.DualModule.of, ModuleCat.of]
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul l x => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have preimage : T (e.symm (IsScalarTower.toAlgHom A P.finiteModel B).toLinearMap) =
      eR.symm (IsScalarTower.toAlgHom A' R.finiteModel B').toLinearMap := by
    apply eR.injective
    rw [eR.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change homTensorComparison A' R.finiteModel B'
      (T (e.symm (IsScalarTower.toAlgHom A P.finiteModel B).toLinearMap)) x = R.toTarget.hom x
    induction x using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul s c =>
        rw [naturality]
        change psi.hom s * b.hom
          (e (e.symm (IsScalarTower.toAlgHom A P.finiteModel B).toLinearMap) c) = _
        rw [e.apply_symm_apply]
        change psi.hom s * b.hom (P.toTarget.hom c) = restrictionTarget P a b comm (s ⊗ₜ[A] c)
        simp [restrictionTarget]
    | add x y hx hy => simp only [map_add, hx, hy]
  change P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (dualTensorQuotient A P.finiteModel B
        (e.symm (IsScalarTower.toAlgHom A P.finiteModel B).toLinearMap)) =
    dualTensorQuotient A' R.finiteModel B'
      (eR.symm (IsScalarTower.toAlgHom A' R.finiteModel B').toLinearMap)
  rw [quotient, preimage]

/-- Restriction of the explicit trace along an affine open square. This ring-level
interface includes simultaneous restriction of the base and target and arbitrary
finite/open models. It lives here to keep `Presentation` independent of trace theory. -/
theorem restriction_trace
    {A B A' B' : CommRingCat.{u}} {phi : A ⟶ B} {psi : A' ⟶ B'}
    (P : Presentation phi) (a : A ⟶ A') (b : B ⟶ B')
    (comm : phi ≫ b = a ≫ psi) (Q : Presentation psi)
    (ha : IsOpenImmersion (Spec.map a)) (hb : IsOpenImmersion (Spec.map b))
    (hA : IsNoetherianRing A) (hB : IsNoetherianRing B)
    (hA' : IsNoetherianRing A') (hB' : IsNoetherianRing B')
    (h : RingHom.FiniteType.QuasiFinite phi.hom)
    (h' : RingHom.FiniteType.QuasiFinite psi.hom)
    (hflat : @Module.Flat A B _ _ phi.hom.toAlgebra.toModule)
    (hflat' : @Module.Flat A' B' _ _ psi.hom.toAlgebra.toModule) :
    P.restriction a b comm Q ha hb hA hB hA' hB' h h'
      (P.traceElement hA hB h hflat) = Q.traceElement hA' hB' h' hflat' := by
  change ((P.restrict a b comm ha hb).canonicalIso Q hA' hB' h').hom
    (P.restrictFunction a b comm ha hb hA hB hA' hB' h h'
      (P.traceElement hA hB h hflat)) = _
  rw [restrictFunction_trace]
  exact traceElement_canonicalIso _ Q hA' hB' h' hflat'

end Algebra.RelativeDualizingModule.Presentation

end
