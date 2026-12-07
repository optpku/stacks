module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.NoetherianLocalMorphismProperty
public import ReasLib.RingTheory.Topology.Noetherian.BaseChange

/-!
# Relative base change of local properties of locally Noetherian formal algebraic spaces

Stability of local ring-morphism properties under completed base change
transfers affine étale local tests to pullback projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

variable {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
variable [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
variable [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]

/-- Changing the target by a specified isomorphism preserves the full
representable étale condition. -/
private theorem etale_postcomp_iso
    {U V V' : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (p : U ⟶ V) (e : V ≅ V') (hp : ChosenBigFppfSite.etale p) :
    ChosenBigFppfSite.etale (p ≫ e.hom) := by
  have sq (T : 𝒮.bigSite S)
      (ξ : (𝒮.bigTopology S).sheafifiedRepresentable T ⟶ V') :
      IsPullback (pullback.fst (ξ ≫ e.inv) p) (pullback.snd (ξ ≫ e.inv) p)
        ξ (p ≫ e.hom) :=
    (IsPullback.of_hasPullback (ξ ≫ e.inv) p).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by simp) (by simp)
  refine ⟨fun {T} ξ ↦
    isAlgebraicSpace_of_iso (sq T ξ).isoPullback.symm (hp.1 (ξ ≫ e.inv)), ?_⟩
  intro T ξ T' φ hφ
  have hφ' : AlgebraicGeometry.relativelyEtale (φ ≫ (sq T ξ).isoPullback.inv) :=
    (MorphismProperty.cancel_right_of_respectsIso
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) _ _).2 hφ
  have h := hp.2 (ξ ≫ e.inv) (φ ≫ (sq T ξ).isoPullback.inv) hφ'
  simpa only [Category.assoc, IsPullback.isoPullback_inv_fst] using h

variable (P Q : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)

/-- The universal affine étale test transports along a specified source
isomorphism, without any Noetherian or locality assumption. -/
theorem etaleAffineLocally.precomp_iso
    {U V W : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (e : U ≅ V) (f : V ⟶ W) (hf : etaleAffineLocally P f) :
    etaleAffineLocally P (e.hom ≫ f) := by
  intro U' V' pU q pV _ _ hU hV comm
  apply hf (pU ≫ e.hom) q pV (etale_postcomp_iso pU e hU) hV
  exact ⟨by simpa only [Category.assoc] using comm.w⟩

variable {X Y Z : Sheaf (𝒮.bigTopology S) (Type (max u v))}
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [IsLocallyNoetherian Z]

/-- The universal Noetherian affine étale test on a pullback projection
forces the pullback to be locally Noetherian. The source is already a formal
algebraic space because its factors and base are formal algebraic spaces.

This recognition step requires refining the affine étale charts by target
charts and converting their weak-ideal presentations to Noetherian adic power
presentations. It is needed before applying the equivalences of local tests
at the pullback. -/
theorem etaleAffineLocally.isLocallyNoetherian_pullback
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (h : etaleAffineLocally P (pullback.snd f g)) :
    IsLocallyNoetherian (pullback f g) := sorry

/-- If local ring-morphism properties `P` and `Q` satisfy stability of `P` under
base change by `Q`, then the second projection of a pullback satisfies the
affine étale local test for `P` whenever its two input morphisms satisfy
the tests for `P` and `Q`, respectively. -/
theorem etaleAffineLocally.pullback_snd_of_stableUnderBaseChangeBy
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hQ : Noetherian.IsLocalMorphismProperty Q)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChangeBy P Q)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : etaleAffineLocally P f) (hg : etaleAffineLocally Q g) :
    etaleAffineLocally P (pullback.snd f g) := sorry

/-- For a pullback square of locally Noetherian formal algebraic spaces, the
base-change leg satisfies the affine étale local test for `P` if the input
legs satisfy the tests for `P` and `Q` and `P` is stable under base change by `Q`. -/
theorem etaleAffineLocally.of_isPullback_of_stableUnderBaseChangeBy
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hQ : Noetherian.IsLocalMorphismProperty Q)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChangeBy P Q)
    {W : Sheaf (𝒮.bigTopology S) (Type (max u v))} [IsLocallyNoetherian W]
    {f : X ⟶ Y} {g : Z ⟶ Y} {fst : W ⟶ X} {snd : W ⟶ Z}
    (sq : IsPullback fst snd f g) (hf : etaleAffineLocally P f)
    (hg : etaleAffineLocally Q g) :
    etaleAffineLocally P snd := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd_of_stableUnderBaseChangeBy P Q hP hQ hbc f g hf hg
  rw [← sq.isoPullback_hom_snd]
  intro U V pU q pV _ _ hU hV comm
  exact etaleAffineLocally.precomp_iso P sq.isoPullback (pullback.snd f g) h
    pU q pV hU hV comm

/-- If local ring-morphism properties `P` and `Q` satisfy stability of `P` under
base change by `Q`, the second pullback projection satisfies the target-cover
test for `P` whenever the input morphisms satisfy the tests for `P` and `Q`. -/
theorem existsCoverOnTarget.pullback_snd_of_stableUnderBaseChangeBy
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hQ : Noetherian.IsLocalMorphismProperty Q)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChangeBy P Q)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : existsCoverOnTarget P f) (hg : existsCoverOnTarget Q g) :
    existsCoverOnTarget P (pullback.snd f g) := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd_of_stableUnderBaseChangeBy P Q hP hQ hbc
    f g ((etaleAffineLocally_iff_existsCoverOnTarget P f hP).2 hf)
    ((etaleAffineLocally_iff_existsCoverOnTarget Q g hQ).2 hg)
  letI : IsLocallyNoetherian (pullback f g) :=
    etaleAffineLocally.isLocallyNoetherian_pullback P f g h
  exact (etaleAffineLocally_iff_existsCoverOnTarget P (pullback.snd f g) hP).1 h

/-- If local ring-morphism properties `P` and `Q` satisfy stability of `P` under
base change by `Q`, the second pullback projection satisfies the source-cover
test for `P` whenever the input morphisms satisfy the tests for `P` and `Q`. -/
theorem existsCoverOnSource.pullback_snd_of_stableUnderBaseChangeBy
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hQ : Noetherian.IsLocalMorphismProperty Q)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChangeBy P Q)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : existsCoverOnSource P f) (hg : existsCoverOnSource Q g) :
    existsCoverOnSource P (pullback.snd f g) := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd_of_stableUnderBaseChangeBy P Q hP hQ hbc
    f g ((etaleAffineLocally_iff_existsCoverOnSource P f hP).2 hf)
    ((etaleAffineLocally_iff_existsCoverOnSource Q g hQ).2 hg)
  letI : IsLocallyNoetherian (pullback f g) :=
    etaleAffineLocally.isLocallyNoetherian_pullback P f g h
  exact (etaleAffineLocally_iff_existsCoverOnSource P (pullback.snd f g) hP).1 h

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

variable {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
variable [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
variable [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)
variable {X Y Z : Sheaf (𝒮.bigTopology S) (Type (max u v))}
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [IsLocallyNoetherian Z]

/-- On a size-closed chosen big fppf site, a local morphism property of
Noetherian adic rings stable under completed base change induces an affine
étale local test preserved by pullback of locally Noetherian formal algebraic
spaces. -/
theorem etaleAffineLocally.pullback_snd
    (h𝒮 : ChosenBigSite.IsSizeClosed 𝒮)
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChange P)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : etaleAffineLocally P f) :
    etaleAffineLocally P (pullback.snd f g) := sorry

/-- If `IsPullback fst snd f g` and `f` satisfies `etaleAffineLocally P`, then
the base-change leg `snd` satisfies `etaleAffineLocally P`. -/
theorem etaleAffineLocally.of_isPullback
    (h𝒮 : ChosenBigSite.IsSizeClosed 𝒮)
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChange P)
    {W : Sheaf (𝒮.bigTopology S) (Type (max u v))} [IsLocallyNoetherian W]
    {f : X ⟶ Y} {g : Z ⟶ Y} {fst : W ⟶ X} {snd : W ⟶ Z}
    (sq : IsPullback fst snd f g) (hf : etaleAffineLocally P f) :
    etaleAffineLocally P snd := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd P h𝒮 hP hbc f g hf
  rw [← sq.isoPullback_hom_snd]
  intro U V pU q pV _ _ hU hV comm
  exact etaleAffineLocally.precomp_iso P sq.isoPullback (pullback.snd f g) h
    pU q pV hU hV comm

/-- On a size-closed chosen big fppf site, the target-cover test of a local
Noetherian adic ring morphism property stable under completed base change is
preserved by pullback of locally Noetherian formal algebraic spaces. -/
theorem existsCoverOnTarget.pullback_snd
    (h𝒮 : ChosenBigSite.IsSizeClosed 𝒮)
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChange P)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : existsCoverOnTarget P f) :
    existsCoverOnTarget P (pullback.snd f g) := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd P h𝒮 hP hbc f g
    ((etaleAffineLocally_iff_existsCoverOnTarget P f hP).2 hf)
  letI : IsLocallyNoetherian (pullback f g) :=
    etaleAffineLocally.isLocallyNoetherian_pullback P f g h
  exact (etaleAffineLocally_iff_existsCoverOnTarget P (pullback.snd f g) hP).1 h

/-- On a size-closed chosen big fppf site, the source-cover test of a local
Noetherian adic ring morphism property stable under completed base change is
preserved by pullback of locally Noetherian formal algebraic spaces. -/
theorem existsCoverOnSource.pullback_snd
    (h𝒮 : ChosenBigSite.IsSizeClosed 𝒮)
    (hP : Noetherian.IsLocalMorphismProperty P)
    (hbc : Noetherian.IsLocalMorphismProperty.IsStableUnderBaseChange P)
    (f : X ⟶ Y) (g : Z ⟶ Y) [HasPullback f g]
    (hf : existsCoverOnSource P f) :
    existsCoverOnSource P (pullback.snd f g) := by
  have h : etaleAffineLocally P (pullback.snd f g) :=
    etaleAffineLocally.pullback_snd P h𝒮 hP hbc f g
    ((etaleAffineLocally_iff_existsCoverOnSource P f hP).2 hf)
  letI : IsLocallyNoetherian (pullback f g) :=
    etaleAffineLocally.isLocallyNoetherian_pullback P f g h
  exact (etaleAffineLocally_iff_existsCoverOnSource P (pullback.snd f g) hP).1 h

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian
