module

public import ReasLib.Algebra.Category.FGModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.Existence
public import ReasLib.RingTheory.Etale.ElementaryLocalization.FiniteType

/-!
# Existence of complete dévissages after elementary étale localization
-/

@[expose] public section

noncomputable section

universe u

namespace ModuleCat

/-- The nonempty-chain special case at a prime in the support.
For arbitrary primes, use
`exists_completeDevissageAt_withZero_after_elementaryEtaleLocalization`. -/
theorem exists_completeDevissageAt_after_elementaryEtaleLocalization
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.FiniteType)
    (N : ModuleCat.{u} S) [Module.Finite S N] (q : PrimeSpectrum S)
    (hq : q ∈ Module.support S N) :
    let p : PrimeSpectrum R := PrimeSpectrum.comap f q
    ∃ L : RingHom.ElementaryEtaleLocalization.{u, u, u, u} f p q rfl,
      let Sfg : FGAlgCat.{u} L.R' :=
        ⟨@CommAlgCat.of L.R' _ L.S' _ L.right.toAlgebra,
          L.right_finiteType hf⟩
      let Nfg : FGModuleCat.{u} S :=
        ⟨N, (ModuleCat.isFG_iff N).2 inferInstance⟩
      let N' : FGModuleCat.{u} Sfg.obj :=
        (FGModuleCat.extendScalars L.total).obj Nfg
      Nonempty
        (Module.Devissage.CompleteAt L.R' Sfg N' L.p' L.q' L.right_comap) := sorry


/-- Stacks Tag 05I1, including primes outside the support: after an elementary étale
localization, a finite module has a complete dévissage at any specified prime.
The empty chain is allowed precisely when the extended module is zero.  For a
prime outside the support, finiteness allows an open localization on which the
module vanishes; this is an elementary étale localization. -/
theorem exists_completeDevissageAt_withZero_after_elementaryEtaleLocalization
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.FiniteType)
    (N : ModuleCat.{u} S) [Module.Finite S N] (q : PrimeSpectrum S) :
    let p : PrimeSpectrum R := PrimeSpectrum.comap f q
    ∃ L : RingHom.ElementaryEtaleLocalization.{u, u, u, u} f p q rfl,
      let Sfg : FGAlgCat.{u} L.R' :=
        ⟨@CommAlgCat.of L.R' _ L.S' _ L.right.toAlgebra,
          L.right_finiteType hf⟩
      let Nfg : FGModuleCat.{u} S :=
        ⟨N, (ModuleCat.isFG_iff N).2 inferInstance⟩
      let N' : FGModuleCat.{u} Sfg.obj :=
        (FGModuleCat.extendScalars L.total).obj Nfg
      Nonempty
        (Module.Devissage.CompleteAt.WithZero L.R' Sfg N' L.p' L.q' L.right_comap) := sorry

end ModuleCat
