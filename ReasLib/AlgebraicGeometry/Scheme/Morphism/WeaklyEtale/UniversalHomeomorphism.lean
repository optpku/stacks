module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Properties

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.WeaklyEtale

/-- A weakly étale universal homeomorphism of schemes is an isomorphism. -/
instance (priority := 900) instIsIsoOfUniversalHomeomorphism {X Y : Scheme.{u}}
    (f : X ⟶ Y) [WeaklyEtale f] [UniversalHomeomorphism f] : IsIso f := by
  -- Use the defining universal condition directly for both topological maps.
  have hsnd : IsHomeomorph (pullback.snd f f) :=
    UniversalHomeomorphism.universally_isHomeomorph (f := f)
      (pullback.fst f f) f (pullback.snd f f) (IsPullback.of_hasPullback f f).flip
  have hf : IsHomeomorph f :=
    MorphismProperty.universally_le topologicallyIsHomeomorph f
      UniversalHomeomorphism.universally_isHomeomorph
  have hleft : Function.LeftInverse (pullback.snd f f) (pullback.diagonal f) := by
    intro x
    simpa only [← Scheme.Hom.comp_apply, pullback.diagonal_snd] using
      (show (𝟙 X : X ⟶ X) x = x from rfl)
  have hsurj : Function.Surjective (pullback.diagonal f) := by
    intro z
    refine ⟨(pullback.snd f f) z, hsnd.injective ?_⟩
    exact hleft _
  have hdiag : IsHomeomorph (pullback.diagonal f) := by
    refine ⟨(pullback.diagonal f).continuous, ?_, hleft.injective, hsurj⟩
    apply hsnd.homeomorph.comp_isOpenMap_iff.mp
    change IsOpenMap ((pullback.snd f f) ∘ (pullback.diagonal f))
    have heq : (pullback.snd f f) ∘ (pullback.diagonal f) = id := funext hleft
    rw [heq]
    exact IsOpenMap.id
  letI : Surjective (pullback.diagonal f) := ⟨hsurj⟩
  letI : QuasiCompact (pullback.diagonal f) :=
    ⟨fun U _ hU ↦ hdiag.homeomorph.isCompact_preimage.mpr hU⟩
  letI : IsIso (pullback.diagonal f) :=
    Flat.isIso_of_surjective_of_mono (pullback.diagonal f)
  letI : Mono f := (pullback.isIso_diagonal_iff f).mp inferInstance
  letI : Surjective f := ⟨hf.surjective⟩
  letI : QuasiCompact f :=
    ⟨fun U _ hU ↦ hf.homeomorph.isCompact_preimage.mpr hU⟩
  exact Flat.isIso_of_surjective_of_mono f

end AlgebraicGeometry.WeaklyEtale
