module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Projective
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.CategoryTheory.Monoidal.Tor
import StacksCheckRecall

/-!
# Change of rings for first Tor of an extended ideal quotient

@stack 00MN
-/

@[expose] public section

open CategoryTheory ModuleCat
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M]

namespace CategoryTheory.ModuleCat.Tor.QuotientBaseChange

/-- The extension `IS` of an ideal `I` along `R -> S`. -/
abbrev extendedIdeal (I : Ideal R) : Ideal S :=
  Ideal.map (algebraMap R S) I

/-- The quotient coefficient `S / IS`, regarded as an `S`-module. -/
abbrev quotientModule (I : Ideal R) : ModuleCat S :=
  ModuleCat.of S (S ⧸ extendedIdeal I)

/-- The scalar extension `S ⊗[R] M`. -/
abbrev baseChangedModule : ModuleCat S :=
  (ModuleCat.extendScalars (algebraMap R S)).obj (ModuleCat.of R M)

/-- The source `Tor_1^R(S / IS, M)`. -/
abbrev torOneQuotientSource (I : Ideal R) : ModuleCat R :=
  (((CategoryTheory.Tor (ModuleCat R) 1).obj
      (ModuleCat.of R (S ⧸ extendedIdeal I))).obj
    (ModuleCat.of R M))

/-- The target `Tor_1^S(S / IS, S ⊗[R] M)`. -/
abbrev torOneQuotientTarget (I : Ideal R) : ModuleCat S :=
  (((CategoryTheory.Tor (ModuleCat S) 1).obj (quotientModule I)).obj
    (@baseChangedModule R S M _ _ _ _ _))

/-- The target first Tor group after restriction of scalars to `R`. -/
abbrev torOneQuotientTargetRestrict (I : Ideal R) : ModuleCat R :=
  (ModuleCat.restrictScalars (algebraMap R S)).obj
    ((@torOneQuotientTarget R S M _ _ _ _ _ I) : ModuleCat S)

/-- Lift the scalar-extended projective resolution to the projective resolution of
`S ⊗[R] M`, using projectivity and exactness of the augmented target resolution. -/
noncomputable def resolutionComparison :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (projectiveResolution (ModuleCat.of R M)).complex ⟶
        (projectiveResolution (@baseChangedModule R S M _ _ _ _ _)).complex := by
  let E := ModuleCat.extendScalars (algebraMap R S)
  let P := projectiveResolution (ModuleCat.of R M)
  let Q := projectiveResolution (E.obj (ModuleCat.of R M))
  let K := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  letI (n : ℕ) : Projective (K.X n) :=
    E.projective_obj_of_projective (P.projective n)
  let epi₀ : Epi (Q.π.f 0) := epi_of_isColimit_cofork Q.isColimitCokernelCofork
  let f₀ : K.X 0 ⟶ Q.complex.X 0 :=
    @Projective.factorThru (ModuleCat S) _ (K.X 0) (E.obj (ModuleCat.of R M))
      (Q.complex.X 0) inferInstance (E.map (P.π.f 0)) (Q.π.f 0) epi₀
  have h₀ : f₀ ≫ Q.π.f 0 = E.map (P.π.f 0) :=
    @Projective.factorThru_comp (ModuleCat S) _ (K.X 0) (E.obj (ModuleCat.of R M))
      (Q.complex.X 0) inferInstance (E.map (P.π.f 0)) (Q.π.f 0) epi₀
  have hz : (K.d 1 0 ≫ f₀) ≫ Q.π.f 0 = 0 := by
    rw [Category.assoc, h₀]
    change E.map (P.complex.d 1 0) ≫ E.map (P.π.f 0) = 0
    rw [← E.map_comp, P.complex_d_comp_π_f_zero, E.map_zero]
  let f₁ := Q.exact₀.liftFromProjective (K.d 1 0 ≫ f₀) hz
  exact ChainComplex.mkHom K Q.complex f₀ f₁
    (Q.exact₀.liftFromProjective_comp _ _) fun n p ↦
      ⟨(Q.exact_succ n).liftFromProjective (K.d (n + 2) (n + 1) ≫ p.2.1)
        (by rw [Category.assoc, p.2.2, ← Category.assoc,
          HomologicalComplex.d_comp_d, zero_comp]),
        (Q.exact_succ n).liftFromProjective_comp _ _⟩

/-- The resolution comparison lifts the identity of the scalar-extended module. -/
theorem resolutionComparison_comm :
    (resolutionComparison (R := R) (S := S) (M := M)).f 0 ≫
        (projectiveResolution (@baseChangedModule R S M _ _ _ _ _)).π.f 0 =
      (ModuleCat.extendScalars (algebraMap R S)).map
        ((projectiveResolution (ModuleCat.of R M)).π.f 0) := by
  simp [resolutionComparison]

/-- The tensor comparison `N ⊗[R] X → N ⊗[S] (S ⊗[R] X)`, natural in `X`. -/
noncomputable def tensorComparison (N : ModuleCat S) :
    tensorLeft ((ModuleCat.restrictScalars (algebraMap R S)).obj N) ⟶
      ModuleCat.extendScalars (algebraMap R S) ⋙ tensorLeft N ⋙
        ModuleCat.restrictScalars (algebraMap R S) where
  app X := by
    letI : Algebra R S := (algebraMap R S).toAlgebra
    letI : Module R N := Module.compHom N (algebraMap R S)
    letI : IsScalarTower R S N := IsScalarTower.restrictScalars R S N
    exact (ModuleCat.restrictScalars (algebraMap R S)).map
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N X).toModuleIso.inv
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro n x
    rfl

/-- On pure tensors the comparison sends `n ⊗ x` to `n ⊗ (1 ⊗ x)`;
the inner tensor is the unit of scalar extension. -/
theorem tensorComparison_app_tmul (N : ModuleCat S) (X : ModuleCat R)
    (n : N) (x : X) :
    (tensorComparison (R := R) N).app X
        ((show (ModuleCat.restrictScalars (algebraMap R S)).obj N from n) ⊗ₜ[R] x) =
      n ⊗ₜ[S] (show (ModuleCat.extendScalars (algebraMap R S)).obj X from
        (ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).unit.app X x) := rfl

set_option maxHeartbeats 1000000 in
/-- The natural change-of-rings map
`Tor_1^R(S / IS, M) -> Tor_1^S(S / IS, S ⊗[R] M)`, with the target restricted to `R`.
It is induced on homology by the tensor comparison and the augmentation-preserving
map from the scalar-extended resolution to the target resolution. -/
@[stacks 00MN "natural comparison"]
noncomputable def comparison (I : Ideal R) :
    ((@torOneQuotientSource R S M _ _ _ _ _ I) : ModuleCat R) ⟶
      ((@torOneQuotientTargetRestrict R S M _ _ _ _ _ I) : ModuleCat R) := by
  let P := projectiveResolution (ModuleCat.of R M)
  let Q := projectiveResolution (@baseChangedModule R S M _ _ _ _ _)
  let F := tensorLeft (quotientModule (S := S) I)
  let G := ModuleCat.restrictScalars (algebraMap R S)
  exact ((CategoryTheory.Tor (ModuleCat R) 1).map
      (ModuleCat.RestrictScalars.identityIso (R := R) (S := S) (S ⧸ extendedIdeal I)).inv).app
        (ModuleCat.of R M) ≫
    (P.isoLeftDerivedObj (tensorLeft (G.obj (quotientModule I))) 1).hom ≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) 1).map
      ((NatTrans.mapHomologicalComplex (tensorComparison (R := R) (quotientModule I))
        (ComplexShape.down ℕ)).app P.complex) ≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) 1).map
      ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (resolutionComparison (R := R) (S := S) (M := M)))) ≫
    ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).sc 1).mapHomologyIso G).hom ≫
    G.map (Q.isoLeftDerivedObj F 1).inv

/-- **Lemma 10.99.13** ([Stacks tag 00MN](https://stacks.math.columbia.edu/tag/00MN)):
the natural change-of-rings map on first Tor is surjective. -/
@[stacks 00MN]
theorem comparison_surjective (I : Ideal R) :
    Function.Surjective (comparison (R := R) (S := S) (M := M) I) := sorry

end CategoryTheory.ModuleCat.Tor.QuotientBaseChange

@[stacks 00MN "Tor owner"]
#check @CategoryTheory.Tor

@[stacks 00MN "scalar extension"]
#check @ModuleCat.extendScalars

@[stacks 00MN "restriction of scalars"]
#check @ModuleCat.restrictScalars
