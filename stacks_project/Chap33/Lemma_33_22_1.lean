module

public import ReasLib.AlgebraicGeometry.Scheme.Module.GeneratingSections.BaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 33.22.1, corrected: global generation descends under faithfully flat affine base
change when the structure morphism is quasi-compact and quasi-separated. -/
-- The printed statement is false: a non-quasi-compact X over ℤ with A' = ℤ[1/3] × ℤ[1/2] gives a counterexample.
@[stacks 0B57] #check (AlgebraicGeometry.Scheme.Modules.isGloballyGenerated_iff_baseChangeModule_of_faithfullyFlat :
  ∀ {A A' : Type u} [CommRing A] [CommRing A'] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) [QuasiCompact f] [QuasiSeparated f]
    (φ : A →+* A') (hff : φ.FaithfullyFlat)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent],
    SheafOfModules.IsGloballyGenerated ℱ ↔
      SheafOfModules.IsGloballyGenerated
        (Scheme.Modules.baseChangeModule f (Spec.map (CommRingCat.ofHom φ)) ℱ))
