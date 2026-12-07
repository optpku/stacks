module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition.Choice

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open Compactification.Of
open Scheme.DerivedQCoh

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Compactification.Of

/-- The counit comparison `Rq_* a_P → a_Q` attached to an actual morphism `q` of
compactifications. It is the transpose, under the adjunction for `Q`, of the counit
for `P`, using the canonical pushforward-composition comparison. -/
noncomputable def upperShriekRefinementPushforward
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q)) (K : DerivedQCoh T) :
    (pushforwardCohomologyIn (ambientMap q)).obj (A.right.obj K) ⟶ B.right.obj K :=
  let pushforwardComp :=
    pushforwardCompIso (ambientMap q) (ambientMorphism Q)
        (RingedSpace.modulePullbackDerived.compComparison_isIso
          (ambientMap q).toShHom (ambientMorphism Q).toShHom) ≪≫
      eqToIso (congrArg (fun r : ambient P ⟶ T ↦ pushforwardCohomologyIn r)
        (Over.w q.hom.right))
  B.adjunction.homEquiv _ K
    (pushforwardComp.hom.app (A.right.obj K) ≫ A.adjunction.counit.app K)

/-- Ordinary base change for the square with identity on the common interior. The
formula uses only pullback composition and the counit for `q^* ⊣ Rq_*`; no inverse
of an unproved base-change isomorphism is used. For a dense source this map is
invertible, by the interior-preimage assertion of Stacks 0ATU. -/
noncomputable def upperShriekRefinementRestriction
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (K : DerivedQCoh (ambient P)) :
    (pullback (ι Q)).obj ((pushforwardCohomologyIn (ambientMap q)).obj K) ⟶
      (pullback (ι P)).obj K :=
  (UpperShriekCompChoice.pullbackCompIsoOfEq (ι P) (ambientMap q) (ι Q)
      (ι_comp_ambientMap q)).inv.app ((pushforwardCohomologyIn (ambientMap q)).obj K) ≫
    (pullback (ι P)).map ((pullbackPushforwardAdjunction (ambientMap q)).counit.app K)

/-- Express a bounded comparison in the ambient derived category, using the specified
compatibilities of its two right-adjoint models. -/
noncomputable def upperShriekRefinementAmbientApp
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (η : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ⟶
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q)) (K : Plus T) :
    (inclusion U.left).obj ((pullback (ι P)).obj
        (A.right.obj ((DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace)).obj K))) ⟶
      (inclusion U.left).obj ((pullback (ι Q)).obj
        (B.right.obj ((DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace)).obj K))) :=
  (A.openRestrictionAmbientIso (ι P)).inv.app K ≫
    (DerivedCategory.Plus.CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty U.left.toRingedSpace)).map (η.app K) ≫
    (B.openRestrictionAmbientIso (ι Q)).hom.app K

/-- The mate specification for the comparison `α_q` of Stacks 0AA0.

After ordinary base change along the common interior, the comparison must equal
the restriction of the actual counit transpose for `q`. For a dense source the
ordinary base-change map is invertible, so this equation uniquely determines `η`.
This specification retains bounded comparison data without extracting inverses
from an unproved invertibility theorem. -/
def IsUpperShriekRefinementMap
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (η : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ⟶
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q)) : Prop :=
  ∀ K : Plus T,
    let K₀ := (DerivedCategory.Plus.CohomologyIn.toUnbounded
      (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace)).obj K
    (inclusion U.left).map (upperShriekRefinementRestriction q (A.right.obj K₀)) ≫
        upperShriekRefinementAmbientApp A B η K =
      (inclusion U.left).map ((pullback (ι Q)).map
        (upperShriekRefinementPushforward q A B K₀))

/-- Right-adjoint uniqueness for the proper factorization underlying a refinement.
The map is determined by the two supplied adjunctions and pushforward composition. -/
noncomputable def upperShriekRefinementRightIso
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q)) : A.right ≅ B.right ⋙ C.right :=
  A.adjunction.rightAdjointUniq
    ((compositeRightAdjunction (ambientMap q) (ambientMorphism Q)
      (RingedSpace.modulePullbackDerived.compComparison_isIso
        (ambientMap q).toShHom (ambientMorphism Q).toShHom)
      C.right B.right C.adjunction B.adjunction).ofNatIsoLeft
        (eqToIso (congrArg (fun r : ambient P ⟶ T ↦ pushforwardCohomologyIn r)
          (Over.w q.hom.right))))

/-- The unbounded natural transformation whose bounded restriction is `α_q`.
Its second factor is the exceptional unit / inverse base-change / counit map for
`q`, evaluated on the right adjoint for `Q`, as in Stacks 0AA0. The open-preimage
hypothesis is explicit, rather than inferred from arbitrary refinement geometry. -/
noncomputable def upperShriekRefinementExceptional
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) :
    A.right ⋙ pullback (ι P) ⟶ B.right ⋙ pullback (ι Q) :=
  letI : QuasiCompact (ι P) := P.property.quasiCompact
  letI : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace (ι P)
  letI : QuasiSeparatedSpace U.left := quasiSeparatedSpace_of_quasiSeparated (ι P)
  Functor.whiskerRight (upperShriekRefinementRightIso q A B C).hom (pullback (ι P)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft B.right
      (PlusRightAdjoint.interiorExceptional (ambientMap q) (ι Q) (ι P)
        (ι_comp_ambientMap q) C hpre)

/-- The actual bounded-below `α_q`, lifted through the fully faithful ambient
inclusion. No comparison isomorphism is accepted as input or chosen from existence. -/
noncomputable def upperShriekRefinementAlpha
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) :
    A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ⟶
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q) :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.left.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight (Plus T)).preimage
    ((A.openRestrictionAmbientIso (ι P)).hom ≫
      Functor.whiskerRight
        (Functor.whiskerLeft
          (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace))
          (upperShriekRefinementExceptional q A B C hpre)) (inclusion U.left) ≫
      (B.openRestrictionAmbientIso (ι Q)).inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every component of `α_q` is the displayed exceptional comparison after the
specified ambient identifications. -/
theorem upperShriekRefinementAlpha_app
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) (K : Plus T) :
    upperShriekRefinementAmbientApp A B (upperShriekRefinementAlpha q A B C hpre) K =
      (inclusion U.left).map ((upperShriekRefinementExceptional q A B C hpre).app
        ((DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace)).obj K)) := by
  simp [upperShriekRefinementAmbientApp, upperShriekRefinementAlpha, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the exceptional `α_q` with every further quasi-compact open
restriction. Together with `upperShriekRefinementAlpha_app` and faithfulness of the
ambient inclusion, this also specifies all further restrictions of the bounded
comparison. The comparison on the smaller interior is constructed independently
from its own unit, dual base-change inverse, and counit. -/
theorem upperShriekRefinementExceptional_restrict
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange)
    {W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    (i : W ⟶ U.left) [IsOpenImmersion i] :
    Functor.whiskerRight (upperShriekRefinementExceptional q A B C hpre) (pullback i) ≫
        Functor.whiskerLeft B.right
          (pullbackCompIso i (ι Q)
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              i.toShHom (ι Q).toShHom)).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft A.right
          (pullbackCompIso i (ι P)
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              i.toShHom (ι P).toShHom)).hom ≫
        Functor.whiskerRight (upperShriekRefinementRightIso q A B C).hom
          (pullback (i ≫ ι P)) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft B.right
          (PlusRightAdjoint.interiorExceptional (ambientMap q) (i ≫ ι Q) (i ≫ ι P)
            (by rw [Category.assoc, ι_comp_ambientMap q]) C
            (PlusRightAdjoint.interior_preimage_comp (ambientMap q) (ι Q) (ι P)
              (ι_comp_ambientMap q) hpre i)) := by
  letI : QuasiCompact (ι P) := P.property.quasiCompact
  letI : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace (ι P)
  letI : QuasiSeparatedSpace U.left := quasiSeparatedSpace_of_quasiSeparated (ι P)
  apply NatTrans.ext
  funext K
  have h := congrArg (fun η ↦ η.app (B.right.obj K))
    (PlusRightAdjoint.interiorExceptional_restrict (ambientMap q) (ι Q) (ι P)
      (ι_comp_ambientMap q) C hpre i)
  dsimp at h
  simp only [upperShriekRefinementExceptional, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.comp_map, Functor.map_comp, Category.id_comp, Category.assoc]
  rw [h]
  simpa only [Functor.comp_obj, Functor.comp_map, Category.assoc, Category.id_comp] using
    congrArg (fun k ↦ k ≫
      (PlusRightAdjoint.interiorExceptional (ambientMap q) (i ≫ ι Q) (i ≫ ι P)
        (by rw [Category.assoc, ι_comp_ambientMap q]) C
        (PlusRightAdjoint.interior_preimage_comp (ambientMap q) (ι Q) (ι P)
          (ι_comp_ambientMap q) hpre i)).app (B.right.obj K))
      ((pullbackCompIso i (ι P)
        (RingedSpace.modulePullbackDerived.compComparison_isIso
          i.toShHom (ι P).toShHom)).hom.naturality
            ((upperShriekRefinementRightIso q A B C).hom.app K))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Properness of the refinement and bounded-below input give invertibility of the
specified `α_q`. Only its unique inverse is indirect data (D1). -/
theorem upperShriekRefinementAlpha_isIso
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) [IsProper (ambientMap q)]
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) :
    IsIso (upperShriekRefinementAlpha q A B C hpre) := by
  letI : QuasiCompact (ι P) := P.property.quasiCompact
  letI : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace (ι P)
  letI : QuasiSeparatedSpace U.left := quasiSeparatedSpace_of_quasiSeparated (ι P)
  let η := PlusRightAdjoint.interiorExceptional (ambientMap q) (ι Q) (ι P)
    (ι_comp_ambientMap q) C hpre
  let J := DerivedCategory.Plus.CohomologyIn.toUnbounded
    (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace)
  have hIso (K : Plus T) : IsIso ((upperShriekRefinementExceptional q A B C hpre).app
      (J.obj K)) := by
    let e := B.restrictionIso.app K
    haveI : IsIso (η.app ((DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty (ambient Q).toRingedSpace)).obj
          (B.plus.obj K))) :=
      PlusRightAdjoint.interiorExceptional_app_isIso (ambientMap q) (ι Q) (ι P)
        (ι_comp_ambientMap q) C hpre (B.plus.obj K)
    have h : η.app (B.right.obj (J.obj K)) =
        (C.right ⋙ pullback (ι P)).map e.inv ≫ η.app ((DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty (ambient Q).toRingedSpace)).obj
          (B.plus.obj K)) ≫
          (pullback (ι Q)).map e.hom := by
      have hn := congrArg (fun k ↦ (C.right ⋙ pullback (ι P)).map e.inv ≫ k)
        (η.naturality e.hom)
      simpa [J, Functor.comp_obj, Functor.comp_map,
        ← Functor.map_comp, ← Category.assoc] using hn
    simp only [upperShriekRefinementExceptional, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp]
    rw [show (PlusRightAdjoint.interiorExceptional (ambientMap q) (ι Q) (ι P)
      (ι_comp_ambientMap q) C hpre).app (B.right.obj (J.obj K)) = _ from h]
    infer_instance
  letI : ∀ K, IsIso ((Functor.whiskerLeft J
      (upperShriekRefinementExceptional q A B C hpre)).app K) := fun K ↦ hIso K
  haveI : IsIso (Functor.whiskerLeft J
      (upperShriekRefinementExceptional q A B C hpre)) :=
    NatIso.isIso_of_isIso_app _
  let Φ := (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.left.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight (Plus T))
  let δ := (A.openRestrictionAmbientIso (ι P)).hom ≫
    Functor.whiskerRight
      (Functor.whiskerLeft J (upperShriekRefinementExceptional q A B C hpre))
      (inclusion U.left) ≫ (B.openRestrictionAmbientIso (ι Q)).inv
  letI : IsIso δ := by
    dsimp only [δ]
    infer_instance
  exact (Φ.preimageIso (asIso δ)).isIso_hom

/-- The canonical exceptional comparison as an isomorphism, with its forward map
fixed by `upperShriekRefinementAlpha`. -/
noncomputable def upperShriekRefinementAlphaIso
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) [IsProper (ambientMap q)]
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) :
    A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ≅
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q) :=
  @asIso _ _ _ _ (upperShriekRefinementAlpha q A B C hpre)
    (upperShriekRefinementAlpha_isIso q A B C hpre)

/-- The constructed exceptional comparison satisfies the existing counit-transpose
specification; this bridges the old specification to the actual `α_q` data. -/
theorem upperShriekRefinementAlpha_spec
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    (C : PlusRightAdjoint (ambientMap q))
    (hpre : ambientMap q ⁻¹ᵁ (ι Q).opensRange = (ι P).opensRange) :
    IsUpperShriekRefinementMap q A B (upperShriekRefinementAlpha q A B C hpre) := sorry

/-- The geometric mate specification has at most one solution for a dense source. -/
theorem IsUpperShriekRefinementMap.hom_ext
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (dense : IsDominant (ι P))
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    {η θ : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ⟶
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q)}
    (hη : IsUpperShriekRefinementMap q A B η)
    (hθ : IsUpperShriekRefinementMap q A B θ) : η = θ := sorry

/-- Identity geometry has the identity mate. -/
theorem isUpperShriekRefinementMap_id
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} (P : Of T U)
    (A : PlusRightAdjoint (ambientMorphism P)) :
    IsUpperShriekRefinementMap (𝟙 P) A A (𝟙 _) := sorry

/-- Two invertible realizations of the same geometric mate agree. -/
theorem IsUpperShriekRefinementMap.iso_ext
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (dense : IsDominant (ι P))
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q))
    {e e' : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ≅
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q)}
    (he : IsUpperShriekRefinementMap q A B e.hom)
    (he' : IsUpperShriekRefinementMap q A B e'.hom) : e = e' :=
  Iso.ext (IsUpperShriekRefinementMap.hom_ext q dense A B he he')

/-- An invertible comparison over identity geometry is forced to be the identity. -/
theorem IsUpperShriekRefinementMap.iso_id
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} (P : Of T U)
    (dense : IsDominant (ι P)) (A : PlusRightAdjoint (ambientMorphism P))
    {e : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ≅
      A.plus ⋙ OpenImmersion.pullbackPlus (ι P)}
    (he : IsUpperShriekRefinementMap (𝟙 P) A A e.hom) : e = Iso.refl _ :=
  IsUpperShriekRefinementMap.iso_ext (𝟙 P) dense A A he
    (isUpperShriekRefinementMap_id P A)

/-- Mate comparisons compose along the actual composite of geometric refinements. -/
theorem IsUpperShriekRefinementMap.comp
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q R : Of T U}
    {q : P ⟶ Q} {r : Q ⟶ R}
    {A : PlusRightAdjoint (ambientMorphism P)}
    {B : PlusRightAdjoint (ambientMorphism Q)}
    {C : PlusRightAdjoint (ambientMorphism R)}
    {η : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ⟶
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q)}
    {θ : B.plus ⋙ OpenImmersion.pullbackPlus (ι Q) ⟶
      C.plus ⋙ OpenImmersion.pullbackPlus (ι R)}
    (hη : IsUpperShriekRefinementMap q A B η)
    (hθ : IsUpperShriekRefinementMap r B C θ) :
    IsUpperShriekRefinementMap (q ≫ r) A C (η ≫ θ) := sorry

/-- Existence is kept in `Prop`: this theorem is not used to choose comparison data. -/
theorem exists_upperShriekRefinementIso
    {T : Scheme.{u}} [IsNoetherian T] {U : Over T} {P Q : Of T U}
    (q : P ⟶ Q) (dense : IsDominant (ι P))
    (A : PlusRightAdjoint (ambientMorphism P))
    (B : PlusRightAdjoint (ambientMorphism Q)) :
    ∃ e : A.plus ⋙ OpenImmersion.pullbackPlus (ι P) ≅
      B.plus ⋙ OpenImmersion.pullbackPlus (ι Q),
      IsUpperShriekRefinementMap q A B e.hom := sorry

/-- A comparison system realizes Stacks 0AA0 when each of its maps has the actual
geometric counit/base-change specification. Functoriality alone does not imply this. -/
def UpperShriekComparisonSystem.IsCanonical
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} {f : X ⟶ Y}
    (H : UpperShriekComparisonSystem f) : Prop :=
  ∀ {P Q : Of Y.obj.left (Over.mk f.hom.left)} (q : P ⟶ Q),
    IsDominant (ι P) → IsUpperShriekRefinementMap q (H.model P) (H.model Q)
      ((H.modelIso P).inv ≫ H.comparison.map q ≫ (H.modelIso Q).hom)

/-- The comparison supplied by a canonical 0AA0 system agrees with every realization
of the geometric mate. This bridge requires canonicality of the system's maps. -/
theorem UpperShriekComparisonSystem.iso_eq_of_refinement
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} {f : X ⟶ Y}
    (H : UpperShriekComparisonSystem f) (hH : H.IsCanonical)
    {P Q : Of Y.obj.left (Over.mk f.hom.left)} (q : P ⟶ Q)
    (dense : IsDominant (ι P))
    (e : upperShriek f P (H.model P).plus ≅ upperShriek f Q (H.model Q).plus)
    (he : IsUpperShriekRefinementMap q (H.model P) (H.model Q) e.hom) :
    H.iso P Q (H.model P) (H.model Q) = e := sorry

/-- The composite proper right-adjoint model used in the middle term. -/
noncomputable def UpperShriekCompChoice.compositeModel
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    PlusRightAdjoint (ambientMorphism (comp f g C.P_g C.P_bar)) :=
  PlusRightAdjoint.comp (ambientMorphism C.P_bar) (ambientMorphism C.P_g) C.A_bar C.A_g

/-- Reassociate the restriction of the composite proper model to the middle term. -/
noncomputable def UpperShriekCompChoice.middleReassoc
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    upperShriek (f ≫ g) (comp f g C.P_g C.P_bar) C.compositeModel.plus ≅
      upperShriekCompMiddle C :=
  Functor.associator _ _ _

end Scheme.Compactification.Of
end AlgebraicGeometry
