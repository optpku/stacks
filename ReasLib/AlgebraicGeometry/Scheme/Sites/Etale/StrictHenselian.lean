module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.RingTheory.Henselian.Equiv
public import ReasLib.RingTheory.Henselian.StrictHenselian

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- For a strictly henselian local ring, sections on the small étale site of
the spectrum of the ring form an exact functor on abelian sheaves. -/
theorem strictHenselianGlobalSectionsExact
    {R : Type u} [CommRing R] [StrictHenselianLocalRing R] :
    exactFunctor
      (Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) AddCommGrpCat.{u})
      AddCommGrpCat.{u}
      (siteAbelianSectionsFunctor
        (Scheme.smallEtaleTopology (Spec (.of R)))
        (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)) := sorry

/-- For a sheaf of sets on the spectrum of a strictly henselian local ring,
the canonical germ map from global sections to the closed geometric stalk is
invertible (Stacks, Tag 03QO). The lift at the identity étale object is the
residue-field morphism itself. -/
theorem strictHenselianGlobalSectionsToClosedPointStalk_isIso
    {R : Type u} [CommRing R] [StrictHenselianLocalRing R]
    (F : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) (Type u)) :
    IsIso
      ((Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).toPresheafFiber
        (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)
        (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
          (Category.comp_id _)) F.obj) := sorry

/-- The existence-only form of the canonical closed-point germ isomorphism.
See `strictHenselianGlobalSectionsToClosedPointStalk_isIso` for the comparison map. -/
theorem strictHenselianGlobalSectionsEqClosedPointStalk
    {R : Type u} [CommRing R] [StrictHenselianLocalRing R]
    (F : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) (Type u)) :
    IsIsomorphic
      (F.obj.obj (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)))
      (((Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).sheafFiber).obj F) := by
  change IsIsomorphic
    (F.obj.obj (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)))
    ((Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).presheafFiber.obj F.obj)
  letI : IsIso
      ((Scheme.pointSmallEtale
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).toPresheafFiber
        (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)
        (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
          (Category.comp_id _)) F.obj) :=
    strictHenselianGlobalSectionsToClosedPointStalk_isIso F
  exact ⟨asIso
    ((Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).toPresheafFiber
      (MorphismProperty.Over.mk _ (𝟙 (Spec (.of R))) inferInstance)
      (Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
        (Category.comp_id _)) F.obj)⟩

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme

/-- A scheme whose structure-sheaf stalks are all strictly henselian local rings. -/
class HasStrictlyHenselianStalks (S : Scheme.{u}) : Prop where
  stalks : ∀ x : S, StrictHenselianLocalRing (S.presheaf.stalk x)

/-- The defining stalk condition of `HasStrictlyHenselianStalks`. -/
theorem HasStrictlyHenselianStalks.spec (S : Scheme.{u}) [HasStrictlyHenselianStalks S]
    (x : S) : StrictHenselianLocalRing (S.presheaf.stalk x) :=
  HasStrictlyHenselianStalks.stalks x

/-- If every prime localization of a ring is strictly henselian, its spectrum has
strictly henselian stalks. Strict henselianity of the ring itself does not suffice.
This is the affine form of the local-ring hypothesis in Stacks, Tag 09AX. -/
instance instHasStrictlyHenselianStalks_of_strictHenselianLocalRing
    {R : Type u} [CommRing R]
    [h : ∀ p : PrimeSpectrum R, StrictHenselianLocalRing (Localization.AtPrime p.asIdeal)] :
    HasStrictlyHenselianStalks (Spec (.of R)) where
  stalks x := by
    letI := h x
    exact StrictHenselianLocalRing.of_ringEquiv
      (Spec.stalkIso (.of R) x).symm.commRingCatIsoToRingEquiv

/-- For a scheme with strictly henselian local rings, the cohomology of every
abelian sheaf on the small étale site is isomorphic to the cohomology of its
canonical pushforward to the small Zariski site in every degree. -/
theorem etaleCohomology_eq_zariski_of_hasStrictlyHenselianStalks
    (S : Scheme.{u}) [HasStrictlyHenselianStalks S]
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (i : ℕ)
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasSheafify S.smallZariskiTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u})] :
    IsIsomorphic
      ((Sheaf.functorH S.smallEtaleTopology i).obj F)
      ((Sheaf.functorH S.smallZariskiTopology i).obj
        (((SiteRestriction.smallZariskiToSmallEtale S).sheafPushforwardContinuous
          AddCommGrpCat.{u} S.smallZariskiTopology S.smallEtaleTopology).obj F)) := sorry

end AlgebraicGeometry.Scheme
