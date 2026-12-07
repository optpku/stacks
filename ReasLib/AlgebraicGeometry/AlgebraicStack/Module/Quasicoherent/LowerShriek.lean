module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.SmallCoefficients
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Quasicoherent

/-!
# Quasi-coherence of module lower shriek

On an algebraic stack, module lower shriek along the lisse-étale and
flat-fppf inclusions preserves quasi-coherence.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- Ring-to-abelian-group sheaf composition exists on every slice of the
lisse-étale topology of an algebraic stack. -/
instance lisseEtaleTopology_over_hasSheafCompose
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, ((lisseEtaleTopology X).over x).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u}) :=
  fun x => GroupoidsOver.Sheafification.ringToAbelianHasSheafCompose _

/-- Weak sheafification of abelian groups exists on every slice of the
lisse-étale topology of an algebraic stack. -/
instance lisseEtaleTopology_over_hasWeakSheafify
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{u} :=
  fun x => SmallCoefficients.canonicalLisseEtaleHasWeakSheafifyOver X x

/-- On every slice of the lisse-étale topology of an algebraic stack,
sheafification equivalences are the locally bijective morphisms. -/
instance lisseEtaleTopology_over_wEqualsLocallyBijective
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  fun x => SmallCoefficients.canonicalLisseEtaleWEqualsLocallyBijectiveOver X x

/-- Ring-to-abelian-group sheaf composition exists on every slice of the
flat-fppf topology of an algebraic stack. -/
instance flatFppfTopology_over_hasSheafCompose
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, ((flatFppfTopology X).over x).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u}) :=
  fun x => GroupoidsOver.Sheafification.ringToAbelianHasSheafCompose _

/-- Weak sheafification of abelian groups exists on every slice of the
flat-fppf topology of an algebraic stack. -/
instance flatFppfTopology_over_hasWeakSheafify
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{u} :=
  fun x => SmallCoefficients.canonicalFlatFppfHasWeakSheafifyOver X x

/-- On every slice of the flat-fppf topology of an algebraic stack,
sheafification equivalences are the locally bijective morphisms. -/
instance flatFppfTopology_over_wEqualsLocallyBijective
    (X : GroupoidsOver S) [AlgebraicStack X] :
    ∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  fun x => SmallCoefficients.canonicalFlatFppfWEqualsLocallyBijectiveOver X x

variable {X : GroupoidsOver S} [AlgebraicStack X]

namespace lisseEtaleModuleLowerShriek

/-- Module lower shriek from the lisse-étale site of an algebraic stack to its
étale site preserves quasi-coherent modules. -/
instance obj_isQuasicoherent
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    (H : SheafOfModules.{u} (lisseEtaleStructureSheaf X))
    [H.IsQuasicoherent] :
    ((lisseEtaleModuleLowerShriek X).obj H).IsQuasicoherent :=
  by
    letI := h
    exact sorry

end lisseEtaleModuleLowerShriek

namespace flatFppfModuleLowerShriek

/-- Module lower shriek from the flat-fppf site of an algebraic stack to its
fppf site preserves quasi-coherent modules. -/
instance obj_isQuasicoherent
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    (H : SheafOfModules.{u} (flatFppfStructureSheaf X))
    [H.IsQuasicoherent] :
    ((flatFppfModuleLowerShriek X).obj H).IsQuasicoherent :=
  by
    letI := h
    exact sorry

end flatFppfModuleLowerShriek

end AlgebraicGeometry.AlgebraicStack
