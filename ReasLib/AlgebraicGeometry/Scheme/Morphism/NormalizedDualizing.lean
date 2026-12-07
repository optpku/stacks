module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Pseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.OpenRestriction
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Base
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Dualizing
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A chosen finite open cover of `X` whose members are separated over `S`. -/
structure FiniteSeparatedOpenCover {S X : Scheme.{u}} (f : X ⟶ S) where
  /-- The type indexing the chosen cover. -/
  index : Type u
  /-- The chosen cover has finitely many members. -/
  finiteIndex : Finite index
  /-- The open subschemes in the chosen cover. -/
  opens : index → X.Opens
  /-- The chosen opens cover `X`. -/
  iSup_opens : iSup opens = ⊤
  /-- Each member of the cover is separated over `S`. -/
  isSeparated (i : index) : IsSeparated ((opens i).ι ≫ f)

namespace FiniteSeparatedOpenCover

/-- Construct a finite separated open cover from an explicitly indexed family. -/
def ofFamily {S X : Scheme.{u}} (f : X ⟶ S) (ι : Type u) [Finite ι]
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hSeparated : ∀ i, IsSeparated ((U i).ι ≫ f)) :
    FiniteSeparatedOpenCover f :=
  { index := ι
    finiteIndex := inferInstance
    opens := U
    iSup_opens := hU
    isSeparated := hSeparated }

end FiniteSeparatedOpenCover

/-- Descent data for local derived-module functors and open restriction. No adjunction,
finite-cover, separation, or duality property is asserted. The transition is supplied data;
its identification with the upper-shriek comparison is a separate construction. -/
structure OpenRestrictionDescentData (S X : Scheme.{u}) {ι : Type u}
    (opens : ι → X.Opens) where
  /-- The supplied local functor on a member of the open family. -/
  exceptionalPullback (i : ι) :
    RingedSpace.ModuleDerived S.toRingedSpace ⥤
      RingedSpace.moduleDerivedOnOpen X.toRingedSpace (opens i)
  /-- The supplied transition between local functors restricted to a common open. -/
  canonicalTransition (i j : ι) (W : X.Opens)
      (hWi : W ≤ opens i) (hWj : W ≤ opens j) :
    exceptionalPullback i ⋙
        RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWi ≅
      exceptionalPullback j ⋙
        RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWj
  /-- The canonical transition from a member of the cover to itself is the identity. -/
  canonicalTransition_self (i : ι) (W : X.Opens) (hWi : W ≤ opens i) :
    canonicalTransition i i W hWi hWi = Iso.refl _
  /-- Canonical transitions satisfy the cocycle law on every common open. -/
  canonicalTransition_cocycle (i j k : ι) (W : X.Opens)
      (hWi : W ≤ opens i) (hWj : W ≤ opens j) (hWk : W ≤ opens k) :
    canonicalTransition i j W hWi hWj ≪≫ canonicalTransition j k W hWj hWk =
      canonicalTransition i k W hWi hWk
  /-- Restricting a transition to a smaller common open agrees with the transition there,
  after the canonical identifications of iterated derived restriction. -/
  canonicalTransition_restrict (i j : ι) (W T : X.Opens)
      (hTW : T ≤ W) (hWi : W ≤ opens i) (hWj : W ≤ opens j) :
    Functor.isoWhiskerRight (canonicalTransition i j W hWi hWj)
        (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hTW) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (exceptionalPullback j)
        (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
          X.toRingedSpace hTW hWj) =
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (exceptionalPullback i)
        (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
          X.toRingedSpace hTW hWi) ≪≫
      canonicalTransition i j T (hTW.trans hWi) (hTW.trans hWj)

namespace OpenRestrictionDescentData

/-- Assemble local functors and transitions coherent with composition and restriction. -/
def ofLocalFunctors (S X : Scheme.{u}) {ι : Type u} (opens : ι → X.Opens)
    (exceptionalPullback : ∀ i : ι,
      RingedSpace.ModuleDerived S.toRingedSpace ⥤
        RingedSpace.moduleDerivedOnOpen X.toRingedSpace (opens i))
    (canonicalTransition : ∀ (i j : ι) (W : X.Opens)
      (hWi : W ≤ opens i) (hWj : W ≤ opens j),
      exceptionalPullback i ⋙
          RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWi ≅
        exceptionalPullback j ⋙
          RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWj)
    (canonicalTransition_self : ∀ (i : ι) (W : X.Opens)
      (hWi : W ≤ opens i),
      canonicalTransition i i W hWi hWi = Iso.refl _)
    (canonicalTransition_cocycle : ∀ (i j k : ι) (W : X.Opens)
      (hWi : W ≤ opens i) (hWj : W ≤ opens j) (hWk : W ≤ opens k),
      canonicalTransition i j W hWi hWj ≪≫ canonicalTransition j k W hWj hWk =
        canonicalTransition i k W hWi hWk)
    (canonicalTransition_restrict : ∀ (i j : ι) (W T : X.Opens)
      (hTW : T ≤ W) (hWi : W ≤ opens i) (hWj : W ≤ opens j),
      Functor.isoWhiskerRight (canonicalTransition i j W hWi hWj)
          (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hTW) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (exceptionalPullback j)
          (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
            X.toRingedSpace hTW hWj) =
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (exceptionalPullback i)
          (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
            X.toRingedSpace hTW hWi) ≪≫
        canonicalTransition i j T (hTW.trans hWi) (hTW.trans hWj)) :
    OpenRestrictionDescentData S X opens :=
  { exceptionalPullback
    canonicalTransition
    canonicalTransition_self
    canonicalTransition_cocycle
    canonicalTransition_restrict }

/-- Restrict a transition on `W` to `T`, transporting its endpoints by the canonical
iterated/direct restriction comparisons. -/
def restrictedCanonicalTransition {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j : ι) (W T : X.Opens)
    (hTW : T ≤ W) (hWi : W ≤ opens i) (hWj : W ≤ opens j) :
    duality.exceptionalPullback i ⋙ RingedSpace.OpenSubspace.Restriction.derivedBetween
        X.toRingedSpace (hTW.trans hWi) ≅
      duality.exceptionalPullback j ⋙ RingedSpace.OpenSubspace.Restriction.derivedBetween
        X.toRingedSpace (hTW.trans hWj) :=
  (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (duality.exceptionalPullback i)
        (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
          X.toRingedSpace hTW hWi)).symm ≪≫
    Functor.isoWhiskerRight (duality.canonicalTransition i j W hWi hWj)
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hTW) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (duality.exceptionalPullback j)
      (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
        X.toRingedSpace hTW hWj)

/-- A restricted transition is the transition on the smaller common open. -/
theorem restrictedCanonicalTransition_eq {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j : ι) (W T : X.Opens)
    (hTW : T ≤ W) (hWi : W ≤ opens i) (hWj : W ≤ opens j) :
    duality.restrictedCanonicalTransition i j W T hTW hWi hWj =
      duality.canonicalTransition i j T (hTW.trans hWi) (hTW.trans hWj) := by
  have h := congrArg
    (fun e ↦ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (duality.exceptionalPullback i)
        (RingedSpace.OpenSubspace.Restriction.derivedBetweenCompIso
          X.toRingedSpace hTW hWi)).symm ≪≫ e)
    (duality.canonicalTransition_restrict i j W T hTW hWi hWj)
  simpa [restrictedCanonicalTransition, Iso.trans_assoc] using h

/-- Restrict the pairwise overlap transition further to an arbitrary common open. -/
abbrev restrictedOverlapTransition {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j : ι) (T : X.Opens)
    (hTi : T ≤ opens i) (hTj : T ≤ opens j) :=
  duality.restrictedCanonicalTransition i j (opens i ⊓ opens j) T
    (le_inf hTi hTj) inf_le_left inf_le_right

/-- Pairwise overlap transitions satisfy the cocycle law after actual restriction to a
common open, in particular to the triple intersection. -/
theorem restrictedOverlapTransition_cocycle {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j k : ι) (T : X.Opens)
    (hTi : T ≤ opens i) (hTj : T ≤ opens j) (hTk : T ≤ opens k) :
    duality.restrictedOverlapTransition i j T hTi hTj ≪≫
      duality.restrictedOverlapTransition j k T hTj hTk =
        duality.restrictedOverlapTransition i k T hTi hTk := by
  simp only [restrictedOverlapTransition, restrictedCanonicalTransition_eq]
  exact duality.canonicalTransition_cocycle i j k T hTi hTj hTk

/-- The canonical transition on the pairwise intersection of two members of the cover. -/
abbrev overlapTransition {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j : ι) :
    duality.exceptionalPullback i ⋙ RingedSpace.OpenSubspace.Restriction.derivedBetween
        X.toRingedSpace (inf_le_left : opens i ⊓ opens j ≤ opens i) ≅
      duality.exceptionalPullback j ⋙ RingedSpace.OpenSubspace.Restriction.derivedBetween
        X.toRingedSpace (inf_le_right : opens i ⊓ opens j ≤ opens j) :=
  duality.canonicalTransition i j (opens i ⊓ opens j) inf_le_left inf_le_right

/-- The pairwise overlap transition is the canonical transition specialized to the
intersection. -/
theorem overlapTransition_eq_canonicalTransition {S X : Scheme.{u}} {ι : Type u} {opens : ι → X.Opens}
    (duality : OpenRestrictionDescentData S X opens)
    (i j : ι) :
    duality.overlapTransition i j =
      duality.canonicalTransition i j (opens i ⊓ opens j) inf_le_left inf_le_right :=
  rfl

end OpenRestrictionDescentData

/-- Compatibility name for the local descent interface on a finite separated cover.
This package does not assert that its functors are upper shriek, or right adjoints to
pushforward. Those identifications must be supplied by the duality construction. -/
abbrev ExceptionalInverseImageSetup {S X : Scheme.{u}} (f : X ⟶ S)
    (cover : FiniteSeparatedOpenCover f) :=
  OpenRestrictionDescentData S X cover.opens

namespace ExceptionalInverseImageSetup

/-- Legacy constructor name. Its inputs are descent data only; no adjunction is required. -/
abbrev ofAdjunctions {S X : Scheme.{u}} (f : X ⟶ S)
    (cover : FiniteSeparatedOpenCover f) :=
  OpenRestrictionDescentData.ofLocalFunctors S X cover.opens

/-- Restrict a supplied transition using the canonical restriction comparisons. -/
abbrev restrictedCanonicalTransition {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.restrictedCanonicalTransition duality

/-- Restricted transitions agree with the supplied transitions on the smaller open. -/
abbrev restrictedCanonicalTransition_eq {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.restrictedCanonicalTransition_eq duality

/-- Restrict an overlap transition to a smaller common open. -/
abbrev restrictedOverlapTransition {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.restrictedOverlapTransition duality

/-- The restricted overlap transitions satisfy the cocycle law. -/
abbrev restrictedOverlapTransition_cocycle {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.restrictedOverlapTransition_cocycle duality

/-- Transition on a pairwise intersection. -/
abbrev overlapTransition {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.overlapTransition duality

/-- Pairwise transitions are the supplied transitions on intersections. -/
abbrev overlapTransition_eq_canonicalTransition {S X : Scheme.{u}} {f : X ⟶ S}
    {cover : FiniteSeparatedOpenCover f} (duality : ExceptionalInverseImageSetup f cover) :=
  OpenRestrictionDescentData.overlapTransition_eq_canonicalTransition duality

/-- For a proper local morphism, two specified right adjoints have the usual unique
comparison. This is independent of descent data and does not provide an adjunction for an
arbitrary local functor. -/
theorem nonempty_rightAdjointComparison_of_isProper {S X : Scheme.{u}}
    (f : X ⟶ S) (U : X.Opens) [IsProper (U.ι ≫ f)]
    (F G : RingedSpace.ModuleDerived S.toRingedSpace ⥤
      RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hF : RingedSpace.moduleDerivedPushforward (U.ι ≫ f).toShHom ⊣ F)
    (hG : RingedSpace.moduleDerivedPushforward (U.ι ≫ f).toShHom ⊣ G) :
    Nonempty (F ≅ G) :=
  ⟨Adjunction.rightAdjointUniq hF hG⟩

end ExceptionalInverseImageSetup

namespace NormalizedDualizingComplexOnCover

/-- Restrict a local normalization isomorphism further to a smaller open, using the canonical
comparison between iterated and direct derived restriction. -/
noncomputable def restrictNormalizationIso {X : Scheme.{u}}
    (complex : RingedSpace.ModuleDerived X.toRingedSpace) {U W : X.Opens} (hWU : W ≤ U)
    {L : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U}
    (e : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj complex ≅ L) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).obj complex ≅
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWU).obj L :=
  ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace hWU).app complex).symm ≪≫
    (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWU).mapIso e

/-- Restricted local normalization is given by the iterated/direct restriction comparison
followed by restriction of the original normalization. -/
theorem restrictNormalizationIso_def {X : Scheme.{u}}
    (complex : RingedSpace.ModuleDerived X.toRingedSpace) {U W : X.Opens} (hWU : W ≤ U)
    {L : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U}
    (e : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj complex ≅ L) :
    restrictNormalizationIso complex hWU e =
      ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace hWU).app complex).symm ≪≫
        (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWU).mapIso e :=
  rfl

end NormalizedDualizingComplexOnCover


namespace FiniteSeparatedOpenCover

/-- Pullback along the inclusion of an open is the existing exact restriction functor. -/
theorem exactPullback_openι_eq {X : Scheme.{u}} (U : X.Opens) :
    DerivedQCoh.OpenImmersion.exactPullback U.ι =
      RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace U := by
  apply ObjectProperty.FullSubcategory.ext
  rfl

/-- Bounded-below pullback along an open inclusion, after forgetting quasicoherence,
is direct derived restriction from the ambient scheme. -/
noncomputable def openPullbackAmbientIso {X : Scheme.{u}} (U : X.Opens) :
    DerivedQCoh.OpenImmersion.pullbackPlus U.ι ⋙
        DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty (U : Scheme.{u}).toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U :=
  Functor.isoWhiskerRight
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (ExactFunctor.Derived.Plus.functor (DerivedQCoh.OpenImmersion.exactPullback U.ι))
        (DerivedQCoh.OpenImmersion.pullbackPlusMapsTo U.ι))
      DerivedCategory.Plus.ι ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ExactFunctor.Derived.Plus.compιIso
      (DerivedQCoh.OpenImmersion.exactPullback U.ι)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun F ↦ F.mapDerivedCategory) (exactPullback_openι_eq U)))

/-- A separated open of a finite-type scheme is an object of the existing separated slice. -/
@[reducible]
def openObject {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f] (U : X.Opens) (hU : IsSeparated (U.ι ≫ f)) :
    FiniteTypeSeparatedOver S := by
  letI : IsNoetherian X := FiniteTypeOver.instIsNoetherian
    ⟨Over.mk f, by change FiniteType f; infer_instance⟩
  exact ⟨Over.mk (U.ι ≫ f), hU, by change FiniteType (U.ι ≫ f); infer_instance⟩

/-- Separatedness over the base restricts to smaller opens. -/
theorem isSeparated_below {S X : Scheme.{u}} (f : X ⟶ S)
    {W U : X.Opens} (h : W ≤ U) (hU : IsSeparated (U.ι ≫ f)) :
    IsSeparated (W.ι ≫ f) := by
  letI := hU
  have e : X.homOfLE h ≫ (U.ι ≫ f) = W.ι ≫ f := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  rw [← e]
  infer_instance

/-- Inclusion of two separated opens, as an actual morphism in the existing slice. -/
@[reducible]
def openInclusion {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f] {W U : X.Opens} (h : W ≤ U)
    (hW : IsSeparated (W.ι ≫ f)) (hU : IsSeparated (U.ι ≫ f)) :
    openObject f W hW ⟶ openObject f U hU :=
  ObjectProperty.homMk (Over.homMk (X.homOfLE h) (by
    change X.homOfLE h ≫ (U.ι ≫ f) = W.ι ≫ f
    rw [← Category.assoc, Scheme.homOfLE_ι]))

/-- The structure map of the inclusion is the structure map of the smaller open. -/
theorem openInclusion_toBase {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f] {W U : X.Opens} (h : W ≤ U)
    (hW : IsSeparated (W.ι ≫ f)) (hU : IsSeparated (U.ι ≫ f)) :
    openInclusion f h hW hU ≫ FiniteTypeSeparatedOver.toBase (openObject f U hU) =
      FiniteTypeSeparatedOver.toBase (openObject f W hW) := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change X.homOfLE h ≫ (U.ι ≫ f) = W.ι ≫ f
  rw [← Category.assoc, Scheme.homOfLE_ι]

/-- Compare two specified compactifications through the scheme-theoretic image of their
interior diagonal. The common refinement and its two maps are explicit constructions;
only the fixed comparison maps are inverted, using the supplied comparison system. -/
noncomputable def upperShriekComparisonIso
    {S : Scheme.{u}} [IsNoetherian S]
    {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V)
    (H : Compactification.Of.UpperShriekComparisonSystem g)
    (P Q : Compactification.Of V.obj.left (Over.mk g.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (Compactification.Of.ambientMorphism P))
    (B : DerivedQCoh.PlusRightAdjoint (Compactification.Of.ambientMorphism Q)) :
    Compactification.Of.upperShriek g P A.plus ≅
      Compactification.Of.upperShriek g Q B.plus :=
  Functor.isoWhiskerRight (A.iso (H.model P))
      (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (Compactification.Of.ι P)
        P.property.isOpenImmersion) ≪≫
    Compactification.Of.upperShriekIsoOfDenseRefinement g
      (fun R ↦ (H.model R).plus) H.comparison H.modelIso
      (Compactification.Of.commonRefinement P Q)
      (Compactification.Of.commonRefinementFst P Q)
      (Compactification.Of.commonRefinementSnd P Q)
      (H.comparisonIsIso _ (Compactification.Of.commonRefinement P Q).property.isDominant)
      (H.comparisonIsIso _ (Compactification.Of.commonRefinement P Q).property.isDominant) ≪≫
    Functor.isoWhiskerRight ((H.model Q).iso B)
      (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (Compactification.Of.ι Q)
        Q.property.isOpenImmersion)

/-- The canonical source-restriction comparison uses the same proper ambient, followed by
comparison with the assignment's selected compactification. No arbitrary transition is used. -/
noncomputable def upperShriekSourceRestrictionIso
    {S : Scheme.{u}} [IsNoetherian S] (E : UpperShriekAssignment S)
    {U V Y : FiniteTypeSeparatedOver S} (j : U ⟶ V) (f : V ⟶ Y)
    [IsOpenImmersion j.hom.left] :
    E.map (j ≫ f) ≅ E.map f ⋙ DerivedQCoh.OpenImmersion.pullbackPlus j.hom.left :=
  let P := E.compactification f
  let A := (E.comparisonSystem f).model P
  let C := Compactification.Of.UpperShriekCompChoice.ofOpenRestriction j f P A
  eqToIso (E.map_spec (j ≫ f)) ≪≫
    upperShriekComparisonIso (j ≫ f) (E.comparisonSystem (j ≫ f))
      (E.compactification (j ≫ f))
      (Compactification.Of.comp j f C.P_g C.P_bar)
      ((E.comparisonSystem (j ≫ f)).model (E.compactification (j ≫ f)))
      C.A_fg ≪≫
    Compactification.Of.openRestrictionShriekIso j f P A ≪≫
    Functor.isoWhiskerRight (eqToIso (E.map_spec f).symm) _

set_option backward.isDefEq.respectTransparency false in
/-- Scheme inclusions and the restricted ringed-space lift define the same exact pullback. -/
theorem exactPullback_openInclusion_eq
    {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U) :
    DerivedQCoh.OpenImmersion.exactPullback (X.homOfLE h) =
      RingedSpace.OpenSubspace.Restriction.betweenExact X.toRingedSpace h := by
  apply ObjectProperty.FullSubcategory.ext
  change RingedSpace.Hom.pullback (X.homOfLE h).toShHom =
    RingedSpace.Hom.pullback (RingedSpace.restrictedMorphismBetweenOpens X.toRingedSpace h)
  congr 1
  apply InducedCategory.hom_ext
  apply PresheafedSpace.IsOpenImmersion.lift_uniq
  · exact fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩
  · exact congrArg (fun g : (W : Scheme.{u}) ⟶ X ↦ g.toShHom.hom) (X.homOfLE_ι h)

/-- Bounded-below pullback along an inclusion of opens is exact derived restriction.
Both directions come from restriction of the exact-functor computation isomorphism. -/
noncomputable def openRestrictionPlusAmbientIso
    {X : Scheme.{u}} {W U : X.Opens} (h : W ≤ U) :
    DerivedQCoh.OpenImmersion.pullbackPlus (X.homOfLE h) ⋙
        DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty (W : Scheme.{u}).toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty (U : Scheme.{u}).toRingedSpace) ⋙
        RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace h :=
  Functor.isoWhiskerRight
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (ExactFunctor.Derived.Plus.functor (DerivedQCoh.OpenImmersion.exactPullback (X.homOfLE h)))
        (DerivedQCoh.OpenImmersion.pullbackPlusMapsTo (X.homOfLE h)))
      DerivedCategory.Plus.ι ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (ExactFunctor.Derived.Plus.compιIso
      (DerivedQCoh.OpenImmersion.exactPullback (X.homOfLE h))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun F ↦ F.mapDerivedCategory) (exactPullback_openInclusion_eq h)))

/-- The geometric identification of the upper shriek on a smaller open with restriction
of the upper shriek on a member of the cover. -/
noncomputable def upperShriekRestrictionApp
    {S X : Scheme.{u}} [IsNoetherian S] (f : X ⟶ S) [FiniteType f]
    (E : UpperShriekAssignment S) (cover : FiniteSeparatedOpenCover f)
    (i : cover.index) (W : X.Opens) (hWi : W ≤ cover.opens i)
    (hW : IsSeparated (W.ι ≫ f)) (B : DerivedQCoh.Plus S) :
    ((E.map (FiniteTypeSeparatedOver.toBase (openObject f W hW))).obj B).obj.obj ≅
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace hWi).obj
        ((E.map (FiniteTypeSeparatedOver.toBase
          (openObject f (cover.opens i) (cover.isSeparated i)))).obj B).obj.obj :=
  let j := openInclusion f hWi hW (cover.isSeparated i)
  let p := FiniteTypeSeparatedOver.toBase
    (openObject f (cover.opens i) (cover.isSeparated i))
  letI : IsOpenImmersion j.hom.left := by
    change IsOpenImmersion (X.homOfLE hWi)
    infer_instance
  let e := eqToIso (congrArg E.map
    (openInclusion_toBase f hWi hW (cover.isSeparated i)).symm) ≪≫
      upperShriekSourceRestrictionIso E j p
  (DerivedCategory.Plus.CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty (W : Scheme.{u}).toRingedSpace)).mapIso (e.app B) ≪≫
    (openRestrictionPlusAmbientIso hWi).app ((E.map p).obj B)

/-- The transition required by the source is the pair of geometric restriction comparisons. -/
noncomputable def upperShriekTransition
    {S X : Scheme.{u}} [IsNoetherian S] (f : X ⟶ S) [FiniteType f]
    (E : UpperShriekAssignment S) (cover : FiniteSeparatedOpenCover f)
    (B : DerivedQCoh.Plus S) (i j : cover.index) :
    (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).obj
        ((E.map (FiniteTypeSeparatedOver.toBase
          (openObject f (cover.opens i) (cover.isSeparated i)))).obj B).obj.obj ≅
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).obj
        ((E.map (FiniteTypeSeparatedOver.toBase
          (openObject f (cover.opens j) (cover.isSeparated j)))).obj B).obj.obj :=
  let hW := isSeparated_below f inf_le_left (cover.isSeparated i)
  (upperShriekRestrictionApp f E cover i _ inf_le_left hW B).symm ≪≫
    upperShriekRestrictionApp f E cover j _ inf_le_right hW B

end FiniteSeparatedOpenCover

/-- A complex normalized to actual compactification upper shrieks on a separated cover.
The generic descent interface is retained, but its values and transitions at the fixed base
complex must be identified with the geometric upper-shriek construction. -/
structure NormalizedDualizingComplexOnCover {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (cover : FiniteSeparatedOpenCover f) (duality : ExceptionalInverseImageSetup f cover) where
  /-- The global complex obtained from the finite-cover gluing construction. -/
  complex : RingedSpace.ModuleDerived X.toRingedSpace
  /-- The normalization isomorphism on each member of the chosen cover. -/
  normalizationIso (i : cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).obj complex ≅
      (duality.exceptionalPullback i).obj ωS
  /-- On every pairwise intersection, the local normalizations induce the canonical transition. -/
  overlapCompatibility (i j : cover.index) :
    (NormalizedDualizingComplexOnCover.restrictNormalizationIso complex
        (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)
        (normalizationIso i)).symm ≪≫
      NormalizedDualizingComplexOnCover.restrictNormalizationIso complex
        (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)
        (normalizationIso j) =
      (duality.overlapTransition i j).app ωS

  /-- The existing compactification upper-shriek owner determining all local models. -/
  upperShriek : UpperShriekAssignment S
  /-- Refinement comparisons are the actual geometric counit/base-change mates. -/
  comparison_isCanonical {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V) :
    (upperShriek.comparisonSystem g).IsCanonical
  /-- A bounded-below quasicoherent lift of the fixed base dualizing complex. -/
  basePlus : DerivedQCoh.Plus S
  /-- Identification of the chosen lift with the fixed base object. -/
  baseIso : basePlus.obj.obj ≅ ωS
  /-- The supplied local descent values are the actual upper shrieks of the base lift. -/
  localUpperShriekIso (i : cover.index) :
    (duality.exceptionalPullback i).obj ωS ≅
      ((upperShriek.map (FiniteTypeSeparatedOver.toBase
        (FiniteSeparatedOpenCover.openObject f (cover.opens i) (cover.isSeparated i)))).obj
        basePlus).obj.obj
  /-- On overlaps the supplied transition is exactly the geometric restriction comparison,
  transported across the displayed identifications of local values. -/
  localUpperShriekIso_overlap (i j : cover.index) :
    ((RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).mapIso
        (localUpperShriekIso i)).symm ≪≫
      (duality.overlapTransition i j).app ωS ≪≫
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).mapIso
        (localUpperShriekIso j) =
      FiniteSeparatedOpenCover.upperShriekTransition f upperShriek cover basePlus i j

namespace NormalizedDualizingComplexOnCover

/-- Assemble source-facing normalization from explicit geometric identification data.
No global comparison or dualizing conclusion is included among the inputs. -/
def ofLocalNormalizations {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (cover : FiniteSeparatedOpenCover f) (duality : ExceptionalInverseImageSetup f cover)
    (complex : RingedSpace.ModuleDerived X.toRingedSpace)
    (normalizationIso : ∀ i : cover.index,
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (cover.opens i)).obj complex ≅
        (duality.exceptionalPullback i).obj ωS)
    (overlapCompatibility : ∀ i j : cover.index,
      (restrictNormalizationIso complex inf_le_left (normalizationIso i)).symm ≪≫
        restrictNormalizationIso complex inf_le_right (normalizationIso j) =
        (duality.overlapTransition i j).app ωS)
    (upperShriek : UpperShriekAssignment S)
    (comparison_isCanonical : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (upperShriek.comparisonSystem g).IsCanonical)
    (basePlus : DerivedQCoh.Plus S) (baseIso : basePlus.obj.obj ≅ ωS)
    (localUpperShriekIso : ∀ i : cover.index,
      (duality.exceptionalPullback i).obj ωS ≅
        ((upperShriek.map (FiniteTypeSeparatedOver.toBase
          (FiniteSeparatedOpenCover.openObject f (cover.opens i) (cover.isSeparated i)))).obj
          basePlus).obj.obj)
    (localUpperShriekIso_overlap : ∀ i j : cover.index,
      ((RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (inf_le_left : cover.opens i ⊓ cover.opens j ≤ cover.opens i)).mapIso
          (localUpperShriekIso i)).symm ≪≫
        (duality.overlapTransition i j).app ωS ≪≫
        (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (inf_le_right : cover.opens i ⊓ cover.opens j ≤ cover.opens j)).mapIso
          (localUpperShriekIso j) =
        FiniteSeparatedOpenCover.upperShriekTransition f upperShriek cover basePlus i j) :
    NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality :=
  { complex, normalizationIso, overlapCompatibility, upperShriek,
    comparison_isCanonical, basePlus, baseIso, localUpperShriekIso,
    localUpperShriekIso_overlap }

end NormalizedDualizingComplexOnCover

end AlgebraicGeometry.Scheme.Hom
