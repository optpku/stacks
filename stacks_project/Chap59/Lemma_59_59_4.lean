module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallEtaleQuasicoherent

import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Etale.Small

universe u

/- Lemma 59.59.4: Let `R` be a local ring of dimension `0` and
`S = Spec (CommRingCat.of R)`. Every `𝒪_S`-module on the small étale site of `S`
is quasi-coherent. -/
@[stacks 0D1W]
#check (AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.all_isQuasicoherent_of_isLocalRing_of_ringKrullDim_eq_zero :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R],
      ringKrullDim R = 0 →
        ∀ F : RingedSite.ModuleCat.{u}
          (ringedSite (Spec (CommRingCat.of R))),
          F.IsQuasicoherent)

/- The local interfaces apply to arbitrary small étale modules. -/
#check @AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.sectionTensorMap
#check @AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.over_isQuasicoherent
#check @AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.isQuasicoherent_iff_of_coversTop

/- Check the affine criterion on arbitrary modules, including both affine
hypotheses in its expanded condition. -/
#check
  (AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.affineTensorCondition_iff_isQuasicoherent :
    ∀ (S : Scheme.{u})
      (F : SheafOfModules.{u} (Scheme.AssociatedModule.smallStructureSheaf .etale S)),
      (∀ (U V : SmallStandardTopology.etale.site S)
        [IsAffine ((SmallStandardTopology.etale.toOver S).obj U).left]
        [IsAffine ((SmallStandardTopology.etale.toOver S).obj V).left]
        (f : V ⟶ U),
        IsIso (AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent.sectionTensorMap S F f)) ↔
      F.IsQuasicoherent)
