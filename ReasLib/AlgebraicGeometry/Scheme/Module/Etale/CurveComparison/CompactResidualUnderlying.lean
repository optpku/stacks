module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricResidualHomology
public import ReasLib.CategoryTheory.Abelian.Projective.LeftDerived.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RelativeCohomologyUnderlying

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace AlgebraicGeometry.SchemeOverField.CompactResidual
variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (ηbar : GeometricPoint (geometricBaseChange X))

/-- Actual compact restriction to the closed geometric subgroup. -/
def restriction := CompactResidualHomology.restrictFunctor Λ
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))) (geometricToArithmetic X ηbar).hom

/-- Compact group restriction is additive and exact. -/
instance restriction_additive : (restriction Λ X ηbar).Additive where
  map_add := by intros; rfl

omit [ConnectedSpace X.left] [ConnectedSpace (Spec (CommRingCat.of k))]
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
/-- Restriction leaves the compact coefficient sequence unchanged. Faithful
forgetfulness therefore detects exactness of the restricted sequence. -/
theorem restriction_map_exact
    (S : ShortComplex (CompactRepresentation.Cat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))))
    (hS : S.Exact) : (S.map (restriction Λ X ηbar)).Exact := by
  apply Functor.reflects_exact_of_faithful
    (CompactRepresentation.underlyingFunctor Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)))
  change (S.map (CompactRepresentation.underlyingFunctor Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))))).Exact
  exact hS.map _

instance restriction_preservesHomology : (restriction Λ X ηbar).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (restriction_map_exact Λ X ηbar)

/-- Compact group restriction preserves finite limits. -/
instance restriction_preservesFiniteLimits : PreservesFiniteLimits (restriction Λ X ηbar) := by
  letI := fun {M N} (f : M ⟶ N) ↦
    Functor.PreservesHomology.preservesKernel (restriction Λ X ηbar) f
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- Compact group restriction preserves finite colimits, without requiring projective preservation. -/
instance restriction_preservesFiniteColimits : PreservesFiniteColimits (restriction Λ X ηbar) := by
  letI : HasFiniteBiproducts (CompactRepresentation.Cat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasFiniteCoproducts (CompactRepresentation.Cat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :=
    hasFiniteCoproducts_of_hasFiniteBiproducts _
  letI : HasCoequalizers (CompactRepresentation.Cat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :=
    Abelian.hasCoequalizers
  letI := fun {M N} (f : M ⟶ N) ↦
    Functor.PreservesHomology.preservesCokernel (restriction Λ X ηbar) f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Forget only the residual quotient action, retaining the actual compact module. -/
def underlyingResidual : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (galoisPoint X (arithmeticPoint X ηbar)))) ⥤ CompactModule Λ :=
  (CompactRepresentation.continuousAction Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (galoisPoint X (arithmeticPoint X ηbar))))).ι ⋙
    Action.forget (CompactModule Λ)
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (galoisPoint X (arithmeticPoint X ηbar))))

/-- Forgetting the compact residual action is additive. -/
instance underlyingResidual_additive : (underlyingResidual Λ X ηbar).Additive :=
  CompactRepresentation.underlyingFunctor_additive Λ _

/-- Kernels and closed-image quotients are unchanged when the compact action is forgotten. -/
instance underlyingResidual_preservesHomology : (underlyingResidual Λ X ηbar).PreservesHomology := by
  change (CompactRepresentation.underlyingFunctor Λ _).PreservesHomology
  infer_instance

/-- The two underived routes are the SAME closed geometric quotient on objects and maps. -/
def underlyingUnderivedIso :
    restriction Λ X ηbar ⋙ CompactRepresentation.coinvariantsFunctor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)) ≅
      geometricCoinvariantsFunctor Λ X ηbar ⋙ underlyingResidual Λ X ηbar :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Functor.comp_map, Iso.refl_hom]
    rfl)

/-- Continuous characters commute with restriction: both directions are the
identity on characters, and the two actions agree by preservation of inverses. -/
def continuousDualRestrictionIso
    (K : CompactRepresentation.Cat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    (Ambient.restriction Λ X ηbar).obj
        (CompactRepresentation.continuousDual Λ
          (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))) K) ≅
      CompactRepresentation.continuousDual Λ
        (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
        ((restriction Λ X ηbar).obj K) :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (by
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro χ
    apply Subtype.ext
    apply CharacterModule.ext
    intro m
    change χ.val (CompactModule.linear Λ (K.obj.ρ
      ((geometricToArithmetic X ηbar).hom g)⁻¹) m) =
        χ.val (CompactModule.linear Λ (K.obj.ρ
          ((geometricToArithmetic X ηbar).hom g⁻¹)) m)
    rw [map_inv (geometricToArithmetic X ηbar).hom g]))

/-- Restriction of a compact arithmetic projective is geometric-coinvariants-acyclic,
dually to closed-subgroup acyclicity of restricted arithmetic injectives. -/
theorem restriction_projective_acyclic
    (P : CompactRepresentation.Cat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))))
    (hP : Projective P) (n : ℕ) :
    IsZero ((CompactRepresentation.continuousHomology Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)) (n + 1)).obj
      ((restriction Λ X ηbar).obj P)) := by
  letI : Projective P := hP
  let Γ := Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))
  let G := Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)
  let D := CompactRepresentation.continuousDual Λ Γ P
  have hDop : Projective (Opposite.op D) :=
    (CompactRepresentation.equivalence Λ Γ).symm.map_projective_iff P |>.2 hP
  letI : Injective D := (Injective.injective_iff_projective_op).2 hDop
  have hz := AmbientGeometry.geometricRestriction_injective_acyclic Λ X ηbar D
    inferInstance n
  let H := CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyFunctor Λ G (n + 1)
  have hz' : IsZero (H.obj
      (CompactRepresentation.continuousDual Λ G ((restriction Λ X ηbar).obj P))) :=
    hz.of_iso (H.mapIso (continuousDualRestrictionIso Λ X ηbar P)).symm
  let K := (restriction Λ X ηbar).obj P
  let I := injectiveResolution (CompactRepresentation.continuousDual Λ G K)
  let e := (CompactModule.forget Λ).mapIso
      ((CompactRepresentation.continuousHomology Λ G (n + 1)).mapIso
        (CompactRepresentation.compactEvaluationIso Λ G K)) ≪≫
    CompactRepresentation.derivedHomologyCharacterIso Λ G I (n + 1)
  have hchars : IsZero (ModuleCat.of Λ (CharacterModule (H.obj
      (CompactRepresentation.continuousDual Λ G K)))) := by
    haveI : Subsingleton (H.obj (CompactRepresentation.continuousDual Λ G K)) :=
      ModuleCat.isZero_iff_subsingleton.1 hz'
    haveI : Subsingleton (CharacterModule (H.obj
        (CompactRepresentation.continuousDual Λ G K))) := ⟨fun f g ↦ by
      apply CharacterModule.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact ModuleCat.isZero_of_subsingleton _
  have hunder := hchars.of_iso e
  apply (IsZero.iff_id_eq_zero _).2
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun f ↦ f x) (hunder.eq_of_src (𝟙 _) 0)

/-- The underlying comparison to Kuhn's compact geometric homology is built
from ACTUAL projective chain lifts and the exact action-forgetting map. -/
def underlyingHomologyIso (n : ℕ) :
    restriction Λ X ηbar ⋙ CompactRepresentation.continuousHomology Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)) n ≅
      homology Λ X ηbar n ⋙ underlyingResidual Λ X ηbar :=
  ActualExactLeftComposition.isoOfAcyclic (restriction Λ X ηbar)
      (CompactRepresentation.coinvariantsFunctor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)))
      (restriction_projective_acyclic Λ X ηbar) n ≪≫
    ActualLeftDerived.mapIso (underlyingUnderivedIso Λ X ηbar) n ≪≫
    ActualLeftDerived.postcompIso (geometricCoinvariantsFunctor Λ X ηbar) (underlyingResidual Λ X ηbar) n

/-- Kuhn's actual geometric compact-homology object receives its residual action
through a purely GROUP-THEORETIC projective-resolution comparison. -/
def geometricHomologyGaloisAction
    (M : CompactRepresentation.Cat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) (n : ℕ) :
    Action (CompactModule Λ) Gal(AlgebraicClosure k/k) where
  V := (CompactRepresentation.continuousHomology Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar)) n).obj
    ((restriction Λ X ηbar).obj M)
  ρ := (((underlyingHomologyIso Λ X ηbar n).app M).symm.conj.toMonoidHom).comp
    ((galoisHomology Λ X ηbar n).obj M).ρ

end AlgebraicGeometry.SchemeOverField.CompactResidual
