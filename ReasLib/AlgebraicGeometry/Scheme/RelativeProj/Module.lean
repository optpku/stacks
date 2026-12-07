module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.GradedObject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.RelativeTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory SheafOfModules.RingedSite

/-- The pullback-side homogeneous components of a relative-Proj test map, obtained from
its pushforward-side components by the specified pullback-pushforward adjunction.

This only transposes the given maps. Algebra compatibility and the degree-one
surjectivity condition are separate from this data. -/
def relativeProjPullbackPsi
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (n : ℕ) :
    (pullback f).obj (𝒜 (Int.ofNat (n * d))) ⟶ tensorPowerInt ℒ (n : ℤ) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (psi n)

/-- Transposing back recovers the specified homogeneous component of `ψ`. -/
@[simp]
theorem relativeProjPullbackPsi_adjoint
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (n : ℕ) :
    (pullbackPushforwardAdjunction f).homEquiv _ _
        (relativeProjPullbackPsi f 𝒜 ℒ d psi n) = psi n :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply (psi n)

/-- The degree-one surjectivity condition for a relative-Proj test map.

This is an epimorphism of module sheaves on `T`, not surjectivity on sections over
each open and not an epimorphism of the pushforward-side map on `Y`.
The target is the first tensor power of `ℒ`. This predicate does not assert the
unit or multiplication laws for `psi`. -/
def RelativeProjPsiDegreeOneSurjective
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ))) : Prop :=
  Epi (relativeProjPullbackPsi f 𝒜 ℒ d psi 1)

/-- The algebra laws on the original nonnegative Veronese components of `ψ`.

These laws concern `f* A^(d)`, whose degree-one component is `f* A_d`.
No map from the negative components of `A`, or from `A_1` when `d ≠ 1`, is required.
Together with `RelativeProjPsiDegreeOneSurjective` these are the map conditions in
Stacks 01O6. Positivity of `d` is a separate condition on a Proj test quadruple. -/
structure RelativeProjPsiIsAlgebraHom
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ))) : Prop where
  /-- The transposed degree-zero component preserves the unit. -/
  map_one : ∀ U : (T.Opens)ᵒᵖ,
    ((relativeProjPullbackPsi f 𝒜 ℒ d psi 0).val.app U).hom
        ((GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d)).one U) =
      (tensorPowerNatGradedAlgebra ℒ).one U
  /-- The transposed components preserve multiplication. -/
  map_mul : ∀ (U : (T.Opens)ᵒᵖ) (n m : ℕ)
      (a : ((GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d)).obj n).val.obj U)
      (b : ((GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d)).obj m).val.obj U),
    ((relativeProjPullbackPsi f 𝒜 ℒ d psi (n + m)).val.app U).hom
        ((GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d)).mul U n m a b) =
      (tensorPowerNatGradedAlgebra ℒ).mul U n m
        (((relativeProjPullbackPsi f 𝒜 ℒ d psi n).val.app U).hom a)
        (((relativeProjPullbackPsi f 𝒜 ℒ d psi m).val.app U).hom b)

/-- Bundle the specified components of `ψ` as a homomorphism from the pulled-back
nonnegative Veronese algebra. Its maps are the adjoint transposes of the original
components; the algebra laws are explicit hypotheses, with no choice of data. -/
def relativeProjPullbackPsiHom
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) :
    GradedAlgebraSheaf.Hom.{u, u} (GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d))
      (tensorPowerNatGradedAlgebra ℒ) where
  hom := relativeProjPullbackPsi f 𝒜 ℒ d psi
  map_one := hpsi.map_one
  map_mul := hpsi.map_mul

/-- The bundled algebra homomorphism uses exactly the given component of `ψ`. -/
@[simp]
theorem relativeProjPullbackPsiHom_hom
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) (n : ℕ) :
    (relativeProjPullbackPsiHom f 𝒜 ℒ d psi hpsi).hom n =
      relativeProjPullbackPsi f 𝒜 ℒ d psi n := rfl

/-- A relative-Proj test quadruple over a specified scheme map and line bundle.
The algebra laws and degree-one epimorphism concern the same original Veronese map `psi`. -/
structure RelativeProjTestQuadruple
    {Y T : Scheme.{u}} (f : T ⟶ Y) (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] where
  degree : ℕ
  positive : 1 ≤ degree
  psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * degree)) ⟶
    (pushforward f).obj (tensorPowerInt ℒ (n : ℤ))
  psi_isAlgebraHom : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ degree psi
  degreeOne_surjective : RelativeProjPsiDegreeOneSurjective f 𝒜 ℒ degree psi

/-- All integer tensor powers, with their left action induced by the original
nonnegative Veronese algebra map `psi`. -/
def relativeProjBimodule
    {Y T : Scheme.{u}} (f : T ⟶ Y) (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) :
    GradedBimoduleAlong.{u, u} T.sheaf
      (GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d))
      (tensorPowerIntGradedAlgebra ℒ) Int.ofNatHom.toAddMonoidHom :=
  GradedBimoduleAlong.ofHom.{u, u} (relativeProjPullbackPsiHom f 𝒜 ℒ d psi hpsi)

/-- The left action in the relative-Proj tensor is induced by exactly the given `psi`. -/
@[simp]
theorem relativeProjBimodule_leftMul_apply
    {Y T : Scheme.{u}} (f : T ⟶ Y) (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) (n : ℕ) (m : ℤ) (U : (T.Opens)ᵒᵖ)
    (a : ((GradedAlgebra.pullback f (𝒜.nonneg.veroneseNat d)).obj n).val.obj U)
    (x : (tensorPowerInt ℒ m).val.obj U) :
    (relativeProjBimodule f 𝒜 ℒ d psi hpsi).leftMul n m U a x =
      (tensorPowerIntGradedAlgebra ℒ).mul U (n : ℤ) m
        (((relativeProjPullbackPsi f 𝒜 ℒ d psi n).val.app U).hom a) x := rfl

/-- The module factor retains every integer degree and uses Veronese degree `d`. -/
@[simp]
theorem relativeProj_veronese_pullback_obj
    {Y T : Scheme.{u}} (f : T ⟶ Y) (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℳ : GradedModuleSheaf.{u, u} 𝒜) (d : ℕ) (n : ℤ) :
    (GradedModule.pullbackNat f (ℳ.restrictNonneg.veronese d)).obj n =
      (pullback f).obj (ℳ.obj (n * (d : ℤ))) := rfl

/-- Stacks 01O6: the degree-zero part of the sheafified balanced tensor
`f* M^(d) ⊗_(f* A^(d), psi) (⊕ n : ℤ, L^⊗n)`.
Positivity and the degree-one epimorphism belong to test quadruples, while this
balanced tensor construction itself only needs the algebra homomorphism laws. -/
def relativeProjTilde
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℳ : GradedModuleSheaf.{u, u} 𝒜)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) : T.Modules :=
  (PresheafOfModules.sheafification (𝟙 T.ringCatSheaf.obj)).obj
    (GradedRelativeTensor.presheaf.{u, u}
      (GradedModule.pullbackNat f (ℳ.restrictNonneg.veronese d))
      (relativeProjBimodule f 𝒜 ℒ d psi hpsi) 0)

/-- The defining Veronese relative-tensor formula for `relativeProjTilde`. -/
theorem relativeProjTilde_def
    {Y T : Scheme.{u}} (f : T ⟶ Y)
    (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf)
    (ℳ : GradedModuleSheaf.{u, u} 𝒜)
    (ℒ : T.Modules) [Invertible ℒ] (d : ℕ)
    (psi : ∀ n : ℕ, 𝒜 (Int.ofNat (n * d)) ⟶
      (pushforward f).obj (tensorPowerInt ℒ (n : ℤ)))
    (hpsi : RelativeProjPsiIsAlgebraHom f 𝒜 ℒ d psi) :
    relativeProjTilde f 𝒜 ℳ ℒ d psi hpsi =
      (PresheafOfModules.sheafification (𝟙 T.ringCatSheaf.obj)).obj
        (GradedRelativeTensor.presheaf.{u, u}
          (GradedModule.pullbackNat f (ℳ.restrictNonneg.veronese d))
          (relativeProjBimodule f 𝒜 ℒ d psi hpsi) 0) := rfl

end AlgebraicGeometry.Scheme.Modules
