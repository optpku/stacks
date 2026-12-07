module

public import stacks_project.Chap10.Lemma_10_99_13
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksCheckRecall

/-!
# Flatness in a localized tensor-product square

@stack 00MO
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Tor.LocalizedTensorSquare

variable {R S R' S' M : Type u}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
variable [IsScalarTower R S S'] [IsScalarTower R R' S']
variable [Algebra (S ⊗[R] R') S']
variable [IsScalarTower S (S ⊗[R] R') S']
variable [IsScalarTower R' (S ⊗[R] R') S']
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The extension `IR'` of an ideal `I` in the tensor-product square. -/
abbrev extendedIdeal (I : Ideal R) : Ideal R' :=
  Ideal.map (algebraMap R R') I

/-- The target-corner module `M' = S' ⊗[S] M`. -/
abbrev baseChangedModule : Type u :=
  S' ⊗[S] M

/-- The source `Tor_1^R(M, R / I)`. -/
abbrev source (I : Ideal R) : ModuleCat R :=
  (((CategoryTheory.Tor' (ModuleCat R) 1).obj (ModuleCat.of R M)).obj
    (ModuleCat.of R (R ⧸ I)))

/-- The target `Tor_1^{R'}(M', R' / IR')`. -/
abbrev target (I : Ideal R) : ModuleCat R' :=
  (((CategoryTheory.Tor' (ModuleCat R') 1).obj
      (ModuleCat.of R' (baseChangedModule (S := S) (S' := S') (M := M)))).obj
    (ModuleCat.of R' (R' ⧸ extendedIdeal (R := R) (R' := R') I)))

/-- The module map in the square sends `m` to `1 ⊗ m`. -/
noncomputable def moduleMap :
    ModuleCat.of R M ⟶
      (ModuleCat.restrictScalars (algebraMap R R')).obj
        (ModuleCat.of R' (baseChangedModule (S := S) (S' := S') (M := M))) :=
  ModuleCat.ofHom ((TensorProduct.mk S S' M 1).restrictScalars R) ≫
    (ModuleCat.RestrictScalars.identityIso (R := R) (S := R')
      (baseChangedModule (S := S) (S' := S') (M := M))).inv

omit [Algebra (S ⊗[R] R') S'] [IsScalarTower S (S ⊗[R] R') S']
  [IsScalarTower R' (S ⊗[R] R') S'] in
@[simp]
theorem moduleMap_apply (m : M) :
    moduleMap (R := R) (S := S) (R' := R') (S' := S') m = 1 ⊗ₜ[S] m := rfl

/-- The coefficient map is the quotient of `R → R'` by `I` and `IR'`. -/
noncomputable def coefficientMap (I : Ideal R) :
    ModuleCat.of R (R ⧸ I) ⟶
      (ModuleCat.restrictScalars (algebraMap R R')).obj
        (ModuleCat.of R' (R' ⧸ extendedIdeal (R' := R') I)) :=
  ModuleCat.ofHom
      (Ideal.quotientMapₐ (extendedIdeal (R' := R') I)
        (Algebra.ofId R R') Ideal.le_comap_map).toLinearMap ≫
    (ModuleCat.RestrictScalars.identityIso (R := R) (S := R')
      (R' ⧸ extendedIdeal (R' := R') I)).inv

@[simp]
theorem coefficientMap_mk (I : Ideal R) (r : R) :
    coefficientMap (R' := R') I (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk (extendedIdeal (R' := R') I) (algebraMap R R' r) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lift an `R`-linear map to a map from its projective resolution to the restricted target
resolution. Restriction preserves exactness, so only the source terms need to be projective. -/
noncomputable def resolutionLift {X : ModuleCat.{u} R} {Y : ModuleCat.{u} R'}
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : X ⟶ (ModuleCat.restrictScalars (algebraMap R R')).obj Y) :
    P.complex ⟶
      ((ModuleCat.restrictScalars (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj Q.complex := by
  let F : ModuleCat.{u} R' ⥤ ModuleCat.{u} R :=
    ModuleCat.restrictScalars (algebraMap R R')
  letI hEpi : Epi (F.map (Q.π.f 0)) := by
    rw [ModuleCat.epi_iff_surjective]
    exact (ModuleCat.epi_iff_surjective (Q.π.f 0)).mp inferInstance
  let f₀ := @Projective.factorThru (ModuleCat.{u} R) _ _ _ _ (P.projective 0)
    (P.π.f 0 ≫ a) (F.map (Q.π.f 0)) hEpi
  have hf₀ : f₀ ≫ F.map (Q.π.f 0) = P.π.f 0 ≫ a :=
    @Projective.factorThru_comp (ModuleCat.{u} R) _ _ _ _ (P.projective 0)
      (P.π.f 0 ≫ a) (F.map (Q.π.f 0)) hEpi
  let h₁ := (Q.exact₀.map F)
  have hz : (P.complex.d 1 0 ≫ f₀) ≫ F.map (Q.π.f 0) = 0 := by
    rw [Category.assoc, hf₀, ← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
  refine ChainComplex.mkHom _ _ f₀ (h₁.liftFromProjective _ hz)
    (h₁.liftFromProjective_comp _ hz) ?_
  rintro n ⟨g, g', w⟩
  change g' ≫ F.map (Q.complex.d (n + 1) n) = P.complex.d (n + 1) n ≫ g at w
  let h := (Q.exact_succ n).map F
  exact ⟨h.liftFromProjective (P.complex.d (n + 2) (n + 1) ≫ g') (by simp [w]),
    h.liftFromProjective_comp _ _⟩

/-- The lifted map extends the specified map of modules. -/
theorem resolutionLift_comm {X : ModuleCat.{u} R} {Y : ModuleCat.{u} R'}
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (a : X ⟶ (ModuleCat.restrictScalars (algebraMap R R')).obj Y) :
    (resolutionLift P Q a).f 0 ≫
        (ModuleCat.restrictScalars (algebraMap R R')).map (Q.π.f 0) = P.π.f 0 ≫ a := by
  letI hEpi : Epi ((ModuleCat.restrictScalars (algebraMap R R')).map (Q.π.f 0)) := by
    rw [ModuleCat.epi_iff_surjective]
    exact (ModuleCat.epi_iff_surjective (Q.π.f 0)).mp inferInstance
  simp only [resolutionLift, ChainComplex.mkHom_f_0]
  exact @Projective.factorThru_comp (ModuleCat.{u} R) _ _ _ _ (P.projective 0)
    (P.π.f 0 ≫ a) ((ModuleCat.restrictScalars (algebraMap R R')).map (Q.π.f 0)) hEpi

/-- Tensor a semilinear chain map with a coefficient map: on pure tensors this sends
`x ⊗ r` to `g(x) ⊗ a(r)`. -/
noncomputable def tensorComplexMap
    (P : ChainComplex (ModuleCat.{u} R) ℕ) (Q : ChainComplex (ModuleCat.{u} R') ℕ)
    (g : P ⟶ ((ModuleCat.restrictScalars (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj Q)
    {X : ModuleCat.{u} R} {Y : ModuleCat.{u} R'}
    (a : X ⟶ (ModuleCat.restrictScalars (algebraMap R R')).obj Y) :
    ((tensorRight X).mapHomologicalComplex (ComplexShape.down ℕ)).obj P ⟶
      ((ModuleCat.restrictScalars (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj
          (((tensorRight Y).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q) where
  f n := ModuleCat.semilinearMapAddEquiv (algebraMap R R') _ _
    (TensorProduct.map
      ((ModuleCat.semilinearMapAddEquiv (algebraMap R R') _ _).symm (g.f n))
      ((ModuleCat.semilinearMapAddEquiv (algebraMap R R') _ _).symm a))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    change Q.d i j (show Q.X i from g.f i x) ⊗ₜ[R'] (show Y from a y) =
      (show Q.X j from g.f j (P.d i j x)) ⊗ₜ[R'] (show Y from a y)
    exact congrArg (fun z : Q.X j => z ⊗ₜ[R'] (show Y from a y))
      (congrArg (fun k => k x) (g.comm i j))

/-- The natural map
`Tor_1^R(M, R / I) -> Tor_1^{R'}(S' ⊗[S] M, R' / IR')`
attached to the tensor-product square, obtained on tensor resolutions from `m ↦ 1 ⊗ m`
and the quotient map `R/I → R'/IR'`. -/
@[stacks 00MO "Tor comparison"]
noncomputable def comparison (I : Ideal R) :
    source (R := R) (M := M) I ⟶
      (ModuleCat.restrictScalars (algebraMap R R')).obj
        (target (R := R) (S := S) (R' := R') (S' := S') (M := M) I) := by
  let P := projectiveResolution (ModuleCat.of R M)
  let Q := projectiveResolution
    (ModuleCat.of R' (baseChangedModule (S := S) (S' := S') (M := M)))
  let F := ModuleCat.restrictScalars (algebraMap R R')
  let T := tensorRight (ModuleCat.of R' (R' ⧸ extendedIdeal (R' := R') I))
  let g := resolutionLift P Q (moduleMap (R := R) (S := S) (R' := R') (S' := S'))
  exact (P.isoLeftDerivedObj (tensorRight (ModuleCat.of R (R ⧸ I))) 1).hom ≫
    HomologicalComplex.homologyMap (tensorComplexMap P.complex Q.complex g
      (coefficientMap (R' := R') I)) 1 ≫
    ((((T.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).sc 1).mapHomologyIso F).hom ≫
    F.map (Q.isoLeftDerivedObj T 1).inv

end CategoryTheory.ModuleCat.Tor.LocalizedTensorSquare

section

variable {R S R' S' M : Type u}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
variable [IsScalarTower R S S'] [IsScalarTower R R' S']
variable [Algebra (S ⊗[R] R') S']
variable [IsScalarTower S (S ⊗[R] R') S']
variable [IsScalarTower R' (S ⊗[R] R') S']
variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing R'] [IsLocalRing S']
variable [IsNoetherianRing R] [IsNoetherianRing S]
variable [IsNoetherianRing R'] [IsNoetherianRing S']
variable [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap R R')]
variable [IsLocalHom (algebraMap S S')] [IsLocalHom (algebraMap R' S')]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
variable [Module.Finite S M]

/-- **Lemma 10.99.14** ([Stacks tag 00MO](https://stacks.math.columbia.edu/tag/00MO)):
in a localized tensor-product square, flatness modulo `I` together with vanishing of the
natural first-Tor comparison implies flatness of the base-changed module. -/
@[stacks 00MO]
theorem Module.Flat.of_localizedTensorSquare
    (W : Submonoid (S ⊗[R] R')) [IsLocalization W S']
    (I : Ideal R) (hI : I ≠ ⊤)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)))
    (hzero :
      CategoryTheory.ModuleCat.Tor.LocalizedTensorSquare.comparison
        (R := R) (S := S) (R' := R') (S' := S') (M := M) I = 0) :
    Module.Flat R'
      (CategoryTheory.ModuleCat.Tor.LocalizedTensorSquare.baseChangedModule
        (S := S) (S' := S') (M := M)) := sorry

end

@[stacks 00MO "change-of-rings comparison"]
#check @CategoryTheory.ModuleCat.Tor.QuotientBaseChange.comparison

@[stacks 00MO "flatness conclusion"]
#check @Module.Flat

@[stacks 00MO "localization hypothesis"]
#check @IsLocalization
