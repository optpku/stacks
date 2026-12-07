module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.SchemeComparison
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist.EtaleSectionRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist.AtlasWitness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist.ChartFibre

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The relative Proj of a quasi-coherent commutative graded `𝒪_X`-algebra, anchored to the
quadruple functor. The space, projection, Serre twists, and universal map are the canonical
objects `toAlgebraicSpace`, `CanonicalTwists.algebra` / `obj` / `psi`; they are not supplied
by the caller. Stacks 084C, 084D, 01NR, and 01O0.

The referenced descent constructions still carry proof debts; this wrapper does not
discharge their existing proof obligations. -/
structure Twist {S : Scheme.{u}} {X : AlgebraicSpace S}
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (deg : DegreePieces 𝒜) : Type (u + 2) where
  /-- The relative Proj functor. Its fields record quasi-coherence and ordinary commutativity
  of `𝒜`. -/
  functor : ProjFunctor X 𝒜
  /-- `functor` classifies equivalence classes of relative projective quadruples. -/
  associated : functor.IsAssociatedToQuadruples deg

namespace Twist

variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜}

/-- Package a quadruple functor as the relative Proj it represents. -/
def ofFunctor (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg) :
    Twist 𝒜 deg where
  functor := F
  associated := hF

/-- `ofFunctor` stores the given functor. -/
theorem ofFunctor_functor (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg) :
    (ofFunctor F hF).functor = F :=
  rfl

/-- `ofFunctor` stores the given quadruple association. -/
theorem ofFunctor_associated (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg) :
    (ofFunctor F hF).associated = hF :=
  rfl

/-- The source algebra of a relative Proj is quasi-coherent. -/
theorem algebra_isQuasicoherent (P : Twist 𝒜 deg) : 𝒜.IsQuasicoherent :=
  P.functor.algebra_isQuasicoherent

/-- The source algebra of a relative Proj is ordinarily commutative. -/
theorem algebra_isCommutative (P : Twist 𝒜 deg) : 𝒜.IsCommutative :=
  P.functor.algebra_isCommutative

/-- The algebraic space `P = underline{Proj}_X(𝒜)`. -/
abbrev space (P : Twist 𝒜 deg) : AlgebraicSpace S :=
  toAlgebraicSpace P.functor P.associated

/-- The structure morphism `π : P ⟶ X`. -/
abbrev π (P : Twist 𝒜 deg) : P.space ⟶ X :=
  toAlgebraicSpace_hom P.functor P.associated

/-- Identify a twist presentation with any quadruple construction of relative Proj.
The comparison preserves quadruple classes, so it also applies when the presentations
use different classifying functors. -/
def comparisonToFunctor (P : Twist 𝒜 deg) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) : P.space ≅ toAlgebraicSpace F hF :=
  toAlgebraicSpaceComparison P.associated hF

/-- The comparison of a twist presentation with the quadruple construction is over `X`. -/
theorem comparisonToFunctor_hom_over (P : Twist 𝒜 deg) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) :
    (P.comparisonToFunctor F hF).hom ≫ toAlgebraicSpace_hom F hF = P.π :=
  toAlgebraicSpaceComparison_hom_over P.associated hF

/-- Every twist presentation has the canonical local-Proj structure. -/
theorem isEtaleLocallyProj (P : Twist 𝒜 deg) : IsEtaleLocallyProj 𝒜 P.π :=
  toAlgebraicSpace_hom_isEtaleLocallyProj P.functor P.associated

/-- The canonical family of Serre twists `𝒪_P(n)`. -/
abbrev twistModule (P : Twist 𝒜 deg) : ℤ → P.space.Modules :=
  CanonicalTwists.obj P.functor P.associated

/-- The quasi-coherent `ℤ`-graded twist algebra `⊕_n 𝒪_P(n)`. -/
abbrev twistAlgebra (P : Twist 𝒜 deg) :
    GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift P.space) :=
  CanonicalTwists.algebra P.functor P.associated

/-- Universe lift identifies `𝒪_P(n)` with the degree-`n` piece of the twist algebra. -/
def twistModuleIso (P : Twist 𝒜 deg) (n : ℤ) :
    Modules.liftModule (P.twistModule n) ≅ P.twistAlgebra n :=
  (CanonicalTwists.family P.functor P.associated).iso n

/-- `twistModuleIso` is the comparison stored on the canonical twist family. -/
theorem twistModuleIso_eq (P : Twist 𝒜 deg) (n : ℤ) :
    twistModuleIso P n = (CanonicalTwists.family P.functor P.associated).iso n :=
  rfl

/-- Degree-`n` component of the canonical graded map `ψ : π^* 𝒜 ⟶ ⊕_{n ≥ 0} 𝒪_P(n)`. -/
abbrev canonicalHom (P : Twist 𝒜 deg) (n : ℕ) :
    (Modules.pullback P.π).obj (deg.obj n) ⟶ P.twistModule n :=
  (CanonicalTwists.psi P.functor P.associated).hom n

/-- `canonicalHom` is the degree-`n` component of `CanonicalTwists.psi`. -/
theorem canonicalHom_eq (P : Twist 𝒜 deg) (n : ℕ) :
    canonicalHom P n = (CanonicalTwists.psi P.functor P.associated).hom n :=
  rfl

/-- The degree-zero component sends the pulled-back unit of `𝒜` to the unit of `𝒪_P`. -/
theorem canonicalHom_map_one (P : Twist 𝒜 deg) :
    Modules.structureModulePullbackInv P.π ≫
        (Modules.pullback P.π).map (degreeZeroUnit deg) ≫
          P.canonicalHom 0 =
      CanonicalTwists.unit P.functor P.associated :=
  (CanonicalTwists.psi P.functor P.associated).map_one

/-- Homogeneous components of `ψ` preserve multiplication. -/
theorem canonicalHom_map_mul (P : Twist 𝒜 deg) (i j : ℕ) :
    pullbackTensorLax P.π (deg.obj i) (deg.obj j) ≫
        (Modules.pullback P.π).map (deg.mul i j) ≫
          P.canonicalHom (i + j) =
      CategoryTheory.MonoidalCategory.tensorHom (P.canonicalHom i) (P.canonicalHom j) ≫
        CanonicalTwists.mul P.functor P.associated (Int.ofNat i) (Int.ofNat j) ≫
          eqToHom (congrArg (CanonicalTwists.obj P.functor P.associated) (Int.natCast_add i j)) :=
  (CanonicalTwists.psi P.functor P.associated).map_mul i j

/-- The canonical integer-graded twist algebra is quasi-coherent. -/
theorem twistAlgebra_isQuasicoherent (P : Twist 𝒜 deg) : P.twistAlgebra.IsQuasicoherent :=
  _root_.AlgebraicGeometry.AlgebraicSpace.RelativeProj.algebra_isQuasicoherent P.functor P.associated

/-- The canonical integer-graded twist algebra is ordinarily commutative in every degree. -/
theorem twistAlgebra_isCommutative (P : Twist 𝒜 deg) : P.twistAlgebra.IsCommutative :=
  CanonicalTwists.algebra_isCommutative P.functor P.associated

/-- The canonical degree-one map `π^* 𝒜_1 ⟶ 𝒪_P(1)`. -/
abbrev canonicalMap (P : Twist 𝒜 deg) :
    (Modules.pullback P.π).obj (deg.obj 1) ⟶ P.twistModule 1 :=
  P.canonicalHom 1

/-- `canonicalMap P` is the degree-one component of `canonicalHom`. -/
theorem canonicalMap_spec (P : Twist 𝒜 deg) :
    canonicalMap P = P.canonicalHom 1 :=
  rfl

/-- After every scheme base change, on every affine open and every positive-degree chart,
every nonnegative component of `ψ` agrees with Serre's homogeneous section map.
Stacks 01NR requires the square for each `A_n`, not only `A_1`. -/
def CanonicalHomAgreesWithTwistSection (P : Twist 𝒜 deg) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ X) (U : Z.left.affineOpens)
    (d : {k : ℕ // 1 ≤ k}) (n : ℕ),
    CanonicalTwists.affineChartPsiComparison g P.functor P.associated U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n =
      CanonicalTwists.affineChartPsiModel g P.functor P.associated U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n

/-- Local Serre compatibility of the canonical homogeneous maps, in every
nonnegative degree after every scheme base change. -/
abbrev IsChartCompatible (P : Twist 𝒜 deg) : Prop :=
  CanonicalHomAgreesWithTwistSection P

/-- Every nonnegative degree of `ψ` agrees with the affine Serre model. -/
theorem canonicalHom_agrees_with_twistSection (P : Twist 𝒜 deg) {Z : Over S}
    (g : ofOver Z ⟶ X) (U : Z.left.affineOpens) (d : {k : ℕ // 1 ≤ k}) (n : ℕ) :
    CanonicalTwists.affineChartPsiComparison g P.functor P.associated U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n =
      CanonicalTwists.affineChartPsiModel g P.functor P.associated U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n :=
  psi_baseChange P.functor P.associated g U d n

/-- The local Serre comparison holds for every nonnegative degree, and the global components
are those of `CanonicalTwists.psi`. -/
theorem CanonicalHomAgreesWithTwistSection_iff (P : Twist 𝒜 deg) :
    CanonicalHomAgreesWithTwistSection P ↔
      (∀ n : ℕ,
          P.canonicalHom n = (CanonicalTwists.psi P.functor P.associated).hom n) ∧
        ∀ {Z : Over S} (g : ofOver Z ⟶ X) (U : Z.left.affineOpens)
          (d : {k : ℕ // 1 ≤ k}) (n : ℕ),
          CanonicalTwists.affineChartPsiComparison g P.functor P.associated U
              (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n =
            CanonicalTwists.affineChartPsiModel g P.functor P.associated U
              (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg P.functor U) d n := by
  constructor
  · intro h
    exact ⟨fun n => canonicalHom_eq P n, h⟩
  · intro h
    exact h.2

/-- The input hypotheses, quasi-coherence, and local formula of Stacks 01NR/01O0
hold for the canonical twists and every nonnegative component of `ψ`. -/
theorem conditions_spec (P : Twist 𝒜 deg) :
    𝒜.IsQuasicoherent ∧ 𝒜.IsCommutative ∧ P.twistAlgebra.IsQuasicoherent ∧
      P.twistAlgebra.IsCommutative ∧
      (∀ n : ℤ, (CanonicalTwists.obj P.functor P.associated n).IsQuasicoherent) ∧
      (∀ n : ℕ, P.canonicalHom n = (CanonicalTwists.psi P.functor P.associated).hom n) ∧
      CanonicalHomAgreesWithTwistSection P :=
  ⟨algebra_isQuasicoherent P, algebra_isCommutative P, twistAlgebra_isQuasicoherent P,
    twistAlgebra_isCommutative P,
    fun n => CanonicalTwists.obj_isQuasicoherent P.functor P.associated n,
    fun n => canonicalHom_eq P n, fun g U d n => canonicalHom_agrees_with_twistSection P g U d n⟩

end Twist

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
