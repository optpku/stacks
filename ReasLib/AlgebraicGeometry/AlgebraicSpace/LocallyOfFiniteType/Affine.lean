module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.OverOpen
public import ReasLib.AlgebraicGeometry.Scheme.Spectrum.OpenComplement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.AffineBaseChange
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Algebraic spaces isomorphic over an ideal complement

Specialize the relative open-isomorphism category to an affine Noetherian base.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The category of algebraic spaces locally of finite type over `Spec A` whose restriction
to `Spec A ∖ V(I)` is isomorphic to that open. -/
abbrev SpecComplement (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :=
  LocallyOfFiniteTypeOverOpen (Scheme.idealComplementOpens I)

/-!
The affine notation above is a source-facing abbreviation.  The completion
construction uses the equivalent slice presentation over `specOver`; the
following declarations keep that comparison explicit while reusing the
canonical change-of-base equivalence.
-/

namespace SpecComplement

noncomputable section

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

abbrev base (R : Type u) [CommRing R] : Scheme := Spec (.of R)

abbrev baseOpen (R : Type u) [CommRing R] (J : Ideal R) : (base R).Opens :=
  Scheme.idealComplementOpens J

abbrev completionBase (R : Type u) [CommRing R] : AlgebraicSpace (base R) :=
  AffineFormalAlgebraicSpace.specOver (𝟙 (base R))

abbrev completionClosed (R : Type u) [CommRing R] (J : Ideal R) :
    Closeds (Points (completionBase R)) :=
  AffineFormalAlgebraicSpace.zeroLocusPoints (𝟙 (base R)) J

abbrev completionOpenIsOpenImmersion (R : Type u) [CommRing R] (J : Ideal R) :
    IsOpenImmersion (openComplementι (completionBase R) (completionClosed R J)) :=
  OpenSubspace.Construction.inclusion_isOpenImmersion _ _

abbrev completionIsoProperty (R : Type u) [CommRing R] (J : Ideal R) :
    ObjectProperty (Over (completionBase R)) :=
  @locallyOfFiniteTypeIsoOverOpenProperty (base R) (completionBase R)
    (openComplementAlong (completionBase R) (completionClosed R J))
    (openComplementι (completionBase R) (completionClosed R J))
    (completionOpenIsOpenImmersion R J)

/- The terminal-presheaf condition on `SpecComplement` agrees with the
geometric iso-over-open condition used by `completionAlong.Source`. -/
theorem terminal_iff_isIsoOverOpen (X : AlgebraicSpace (base A)) :
    IsIsoOverSchemeOpen X (baseOpen A I) ↔
      @IsIsoOverOpen (base A) X (completionBase A)
        (openComplementAlong (completionBase A) (completionClosed A I))
        (SchemeRealization.toBase X)
        (openComplementι (completionBase A) (completionClosed A I))
        (completionOpenIsOpenImmersion A I) := by
  sorry

/- Membership in the affine category is exactly the corresponding
locally-of-finite-type iso-over-open property in the canonical slice. -/
theorem property_iff (X : AlgebraicSpace (base A)) :
    locallyOfFiniteTypeOverOpenProperty (baseOpen A I) X ↔
      completionIsoProperty A I (Over.mk (SchemeRealization.toBase X)) := by
  change
    (LocallyOfFiniteType (SchemeRealization.toBase X) ∧
      IsIsoOverSchemeOpen X (baseOpen A I)) ↔
      (LocallyOfFiniteType (SchemeRealization.toBase X) ∧
        @IsIsoOverOpen (base A) X (completionBase A)
          (openComplementAlong (completionBase A) (completionClosed A I))
          (SchemeRealization.toBase X)
          (openComplementι (completionBase A) (completionClosed A I))
          (completionOpenIsOpenImmersion A I))
  rw [terminal_iff_isIsoOverOpen I X]

/- The affine source category is sent to the completion source category by
the canonical ambient change-of-base equivalence, restricted to the object
properties.  This membership lemma is a proposition, so it does not fabricate
any slice object data. -/
theorem comparison_mem (X : SpecComplement A I) :
    completionIsoProperty A I
      ((extendBaseOver (𝟙 (base A))).obj X.obj) := by
  sorry

noncomputable def comparison :
    SpecComplement A I ⥤
      completionAlong.Source (completionBase A) (completionClosed A I) :=
  ObjectProperty.lift
    (completionIsoProperty A I)
    (LocallyOfFiniteTypeOverOpen.inclusion (baseOpen A I) ⋙
      extendBaseOver (𝟙 (base A)))
    (comparison_mem I)

/- The restricted canonical comparison is an equivalence of categories. -/
instance comparison.instIsEquivalence : (comparison I).IsEquivalence := by
  sorry

/- A proposition-shaped witness of the requested category comparison.  The
usable owner is `comparison I` together with its `IsEquivalence` instance. -/
theorem source_equivalence :
    Nonempty (SpecComplement A I ≌
      completionAlong.Source (completionBase A) (completionClosed A I)) := by
  exact ⟨(comparison I).asEquivalence⟩

end

end SpecComplement

end AlgebraicGeometry.AlgebraicSpace
