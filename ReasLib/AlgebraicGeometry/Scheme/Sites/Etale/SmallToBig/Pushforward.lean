module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.CategoryTheory.Sites.Over.Derived.Unbounded
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.BoundedBelow
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.DerivedModels
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleInverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.DerivedComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small-to-big étale pushforward comparisons

Canonical mates identifying small étale direct images with big étale direct images after
`π⁻¹`, at the level of sheaves of sets and of derived categories of abelian and `ZMod n`
coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Sheaf
open scoped MorphismOfTopoiIn

noncomputable section

universe w u v

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {S T : Scheme.{u}}

section
variable {f : T ⟶ S}

/-- Continuous sheaf pushforward along `Over.pullback f` on big étale sites is a right adjoint,
via `etaleTopology.overMapPushforwardAdjunction`. -/
instance isRightAdjoint_overPullback_sheafPushforwardContinuous
    {A : Type v} [Category A] :
    ((Over.pullback f).sheafPushforwardContinuous A
      (S.overGrothendieckTopology @Etale)
      (T.overGrothendieckTopology @Etale)).IsRightAdjoint :=
  (Scheme.etaleTopology.overMapPushforwardAdjunction A f).isRightAdjoint

/-- The composite `smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T)` is continuous from the
small étale topology of `S` to the big étale topology of `T`. -/
instance isContinuous_smallEtalePullback_comp_relocalization :
    Functor.IsContinuous (smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T))
      S.smallEtaleTopology (T.overGrothendieckTopology @Etale) :=
  Functor.isContinuous_comp (smallEtalePullback f) (relocalizationFunctor (𝟙 T))
    S.smallEtaleTopology T.smallEtaleTopology (T.overGrothendieckTopology @Etale)

end

variable (f : T ⟶ S)

/-- Large-coefficient small étale sheafification is supplied by the explicit
double-plus construction. The filtered-colimit witnesses are given objectwise. -/
theorem largeSmallEtale_hasWeakSheafify (X : Scheme.{u}) :
    HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} := by
  letI (U : X.Etale) : PreservesColimitsOfShape (X.smallEtaleTopology.Cover U)ᵒᵖ
      (CategoryTheory.forget AddCommGrpCat.{u + 1}) := by
    letI : Nonempty (X.smallEtaleTopology.Cover U) := ⟨⊤⟩
    letI : IsCofiltered (X.smallEtaleTopology.Cover U) :=
      isCofiltered_of_semilatticeInf_nonempty _
    letI : IsFiltered (X.smallEtaleTopology.Cover U)ᵒᵖ :=
      isFiltered_op_of_isCofiltered (X.smallEtaleTopology.Cover U)
    letI := AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits.{u + 1}
    exact PreservesFilteredColimitsOfSize.preserves_filtered_colimits
      (F := CategoryTheory.forget AddCommGrpCat.{u + 1}) _
  exact (CategoryTheory.plusPlusAdjunction X.smallEtaleTopology AddCommGrpCat.{u + 1}).isRightAdjoint

/-- The large-coefficient small étale pullback uses actual pointwise colimits
for its left Kan extension, independently of legacy existence certificates. -/
theorem smallEtalePullback_large_hasLeftKanExtension
    (P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (smallEtalePullback f).op.HasLeftKanExtension P := by
  letI : (smallEtalePullback f).op.HasPointwiseLeftKanExtension P := fun Y => by
    letI : Small.{u + 1} (CostructuredArrow (smallEtalePullback f).op Y) := small_self _
    exact AddCommGrpCat.hasColimit (CostructuredArrow.proj (smallEtalePullback f).op Y ⋙ P)
  exact Functor.HasLeftKanExtension.mk
    ((smallEtalePullback f).op.pointwiseLeftKanExtension P)
    ((smallEtalePullback f).op.pointwiseLeftKanExtensionUnit P)

/-- A specified continuous adjunction for large small-étale coefficients.
Its existence certificate uses the double-plus construction and pointwise colimits. -/
instance (priority := 1100) largeSmallPushforward_isRightAdjoint :
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint := by
  letI : HasWeakSheafify T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
    largeSmallEtale_hasWeakSheafify T
  letI (P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
      (smallEtalePullback f).op.HasLeftKanExtension P :=
    smallEtalePullback_large_hasLeftKanExtension f P
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtalePullback f) AddCommGrpCat.{u + 1}
    S.smallEtaleTopology T.smallEtaleTopology).isRightAdjoint

/-- Large big-site direct image uses actual pointwise limits. -/
instance (priority := 1100) largeOverMap_hasPointwiseRightKanExtension
    (P : (Over T)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (Over.map f).op.HasPointwiseRightKanExtension P := by
  intro Y
  letI : Small.{u + 1} (StructuredArrow Y (Over.map f).op) := small_self _
  letI : HasLimitsOfShape (StructuredArrow Y (Over.map f).op) AddCommGrpCat.{u + 1} :=
    AddCommGrpCat.hasLimitsOfShape
  exact Limits.hasLimitOfHasLimitsOfShape (StructuredArrow.proj Y (Over.map f).op ⋙ P)

/-- Exact small étale inverse image with the specified large-coefficient adjunction. -/
abbrev largeSmallPullbackExact (f : T ⟶ S) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ₑ
      Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  by
    letI : HasWeakSheafify T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
      largeSmallEtale_hasWeakSheafify T
    letI (P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
        (smallEtalePullback f).op.HasLeftKanExtension P :=
      smallEtalePullback_large_hasLeftKanExtension f P
    letI := smallEtaleInverseImage_preservesFiniteLimits_addCommGrp.{u, u + 1} f
    letI := (smallEtalePullback_sheafAdjunction f AddCommGrpCat.{u + 1}).isLeftAdjoint
    exact ExactFunctor.of ((smallEtalePullback f).sheafPullback AddCommGrpCat.{u + 1}
      S.smallEtaleTopology T.smallEtaleTopology)

/-- The large inverse-image square, constructed using the specified adjunctions.
In particular its small inverse image does not select data from legacy Kan certificates. -/
def abelianSmallBigInverseImageSquare_large :
    FppfEtale.piInverseImage S ⋙ etaleTopology.overMapPullback AddCommGrpCat.{u + 1} f ≅
      (largeSmallPullbackExact f).obj ⋙ FppfEtale.piInverseImage T :=
  let adjSmall := (smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    S.smallEtaleTopology T.smallEtaleTopology
  let adjBig := etaleTopology.overMapPushforwardAdjunction AddCommGrpCat.{u + 1} f
  letI := adjBig.isRightAdjoint
  let adjBigCont := (Over.pullback f).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (etaleTopology.over S) (etaleTopology.over T)
  Functor.isoWhiskerLeft (FppfEtale.piInverseImage S)
      (Adjunction.leftAdjointUniq adjBig adjBigCont) ≪≫
    Adjunction.leftAdjointCompIso (FppfEtale.piAdjunction S) adjBigCont
      (adjSmall.comp (FppfEtale.piAdjunction T))
      (Functor.sheafPushforwardContinuousComp'
          (fppfSmallRelocalizationSiteIso f).symm AddCommGrpCat.{u + 1}
          S.smallEtaleTopology (etaleTopology.over S) (etaleTopology.over T) ≪≫
        (Functor.sheafPushforwardContinuousComp'
          (Iso.refl (smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T)))
          AddCommGrpCat.{u + 1} S.smallEtaleTopology T.smallEtaleTopology
          (etaleTopology.over T)).symm)

/-- The specified square as an isomorphism of exact functors. -/
def abelianSmallBigExactSquare_large :
    (FppfEtale.piExact S).comp (etaleTopology.overMapPullbackExact f) ≅
      (largeSmallPullbackExact f).comp (FppfEtale.piExact T) :=
  (exactFunctor (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    (Sheaf (etaleTopology.over T) AddCommGrpCat.{u + 1})).isoMk
      (abelianSmallBigInverseImageSquare_large f)

/-- The bounded-below square induced by the specified large-coefficient square. -/
def plusSmallBigInverseImageSquare_large :
    FppfEtale.piInverseImagePlus S ⋙
        GrothendieckTopology.Derived.Over.Plus.pullback etaleTopology f ≅
      ExactFunctor.Derived.Plus.functor (largeSmallPullbackExact f) ⋙
        FppfEtale.piInverseImagePlus T :=
  ExactFunctor.Derived.Plus.squareIso
    (FppfEtale.piExact S) (etaleTopology.overMapPullbackExact f)
    (largeSmallPullbackExact f) (FppfEtale.piExact T) (abelianSmallBigExactSquare_large f)

/-- At the fppf comparison universe, big étale direct image is derived using
proved bounded-below injective resolutions, rather than assumed existence. -/
instance largeBigPushforward_hasRightDerivedFunctor :
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
      (etaleTopology.over T) (etaleTopology.over S)).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (etaleTopology.over T) AddCommGrpCat.{u + 1})) :=
  DerivedModels.hasRightDerivedFunctor (etaleTopology.over T) _

/-- The canonical small/big étale mate for all bounded-below `u + 1` coefficient complexes.
Its inverse-image square is the specified exact-derived square; both adjunctions
use the proved injective-resolution model. No coefficient-lifting restriction
or derived-functor existence parameter is imposed. -/
def plusSmallBigPushforwardHom_large :
    Adjunction.Derived.Plus.right (FppfEtale.smallPushforwardAb f) ⋙
        FppfEtale.piInverseImagePlus S ⟶
      FppfEtale.piInverseImagePlus T ⋙
        GrothendieckTopology.Derived.Over.Plus.pushforward etaleTopology f :=
  DerivedBaseChange.map
    (DerivedModels.adjunction T.smallEtaleTopology (largeSmallPullbackExact f)
      (FppfEtale.smallPushforwardAb f)
      (@smallEtalePullback_sheafAdjunction S T f AddCommGrpCat.{u + 1} _
        (largeSmallEtale_hasWeakSheafify T)
        (smallEtalePullback_large_hasLeftKanExtension f)))
    (DerivedModels.adjunction (etaleTopology.over T)
      (etaleTopology.overMapPullbackExact f)
      ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (etaleTopology.over T) (etaleTopology.over S))
      (etaleTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u + 1} f))
    (plusSmallBigInverseImageSquare_large f)

/-- The same specified inverse-image square on unbounded derived categories,
with coefficients in `u + 1`. -/
def unboundedSmallBigInverseImageSquare_large :
    (FppfEtale.piExact S).mapDerivedCategory ⋙
        (etaleTopology.overMapPullbackExact f).mapDerivedCategory ≅
      (largeSmallPullbackExact f).mapDerivedCategory ⋙
        (FppfEtale.piExact T).mapDerivedCategory :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (FppfEtale.piExact S) (etaleTopology.overMapPullbackExact f)).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (abelianSmallBigExactSquare_large f) ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso
      (largeSmallPullbackExact f) (FppfEtale.piExact T)

/-- The canonical small/big mate on all unbounded `u + 1` coefficient complexes.
The right adjoints use the existing K-injective derived owner in the proved
Grothendieck abelian sheaf categories. Properness and cohomology conditions
are imposed only when asserting invertibility of its bounded-below version. -/
def unboundedSmallBigPushforwardHom_large :
    Adjunction.Derived.KInjective.right (FppfEtale.smallPushforwardAb f) ⋙
        (FppfEtale.piExact S).mapDerivedCategory ⟶
      (FppfEtale.piExact T).mapDerivedCategory ⋙
        Adjunction.Derived.KInjective.right
          ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
            (etaleTopology.over T) (etaleTopology.over S)) :=
  DerivedBaseChange.map
    (Adjunction.Derived.KInjective.adjunction (largeSmallPullbackExact f)
      (FppfEtale.smallPushforwardAb f)
      (@smallEtalePullback_sheafAdjunction S T f AddCommGrpCat.{u + 1} _
        (largeSmallEtale_hasWeakSheafify T)
        (smallEtalePullback_large_hasLeftKanExtension f)))
    (Adjunction.Derived.KInjective.adjunction (etaleTopology.overMapPullbackExact f)
      ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
        (etaleTopology.over T) (etaleTopology.over S))
      (etaleTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u + 1} f))
    (unboundedSmallBigInverseImageSquare_large f)

/-- Site-level identification of the two paths around the small/big étale square, using
`MorphismProperty.Over.pullbackCompForgetIso` and identity reindexing on slices. -/
noncomputable def smallBigRelocalizationSiteIso :
    smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T) ≅
      relocalizationFunctor (𝟙 S) ⋙ Over.pullback f :=
  (Functor.associator (smallEtalePullback f)
      (MorphismProperty.Over.forget (@Etale) ⊤ T) (Over.map (𝟙 T))).symm ≪≫
    Functor.isoWhiskerRight
      (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) f)
      (Over.map (𝟙 T)) ≪≫
    Functor.associator
      (MorphismProperty.Over.forget (@Etale) ⊤ S) (Over.pullback f) (Over.map (𝟙 T)) ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.forget (@Etale) ⊤ S)
      (Functor.isoWhiskerLeft (Over.pullback f) (Over.mapId T) ≪≫
        Functor.rightUnitor (Over.pullback f)) ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.forget (@Etale) ⊤ S)
      ((Functor.leftUnitor (Over.pullback f)).symm ≪≫
        Functor.isoWhiskerRight (Over.mapId S).symm (Over.pullback f)) ≪≫
    (Functor.associator (MorphismProperty.Over.forget (@Etale) ⊤ S)
      (Over.map (𝟙 S)) (Over.pullback f)).symm

/-- The inverse image of the big étale morphism of topoi is the sheaf pullback along
`Over.pullback f`. -/
noncomputable def bigInverseImageIsoPullback :
    (Big.morphismOfTopoi f)⁻¹ ≅
      (Over.pullback f).sheafPullback (Type (u + 1))
        (S.overGrothendieckTopology @Etale) (T.overGrothendieckTopology @Etale) :=
  Adjunction.leftAdjointUniq
    (Scheme.etaleTopology.overMapPushforwardAdjunction (Type (u + 1)) f)
    ((Over.pullback f).sheafAdjunctionContinuous (Type (u + 1))
      (S.overGrothendieckTopology @Etale) (T.overGrothendieckTopology @Etale))

section TypeSheaves

variable [HasSheafify T.smallEtaleTopology (Type (u + 1))]
variable [HasSheafify S.smallEtaleTopology (Type (u + 1))]

/-- Inverse-image square `π_S⁻¹ ⋙ f_big⁻¹ ≅ f_small⁻¹ ⋙ π_T⁻¹` on sheaves of sets. -/
noncomputable def smallBigInverseImageSquare :
    (siteMorphismOfTopoi S)⁻¹ ⋙ (Big.morphismOfTopoi f)⁻¹ ≅
      (smallMorphism f)⁻¹ ⋙ (siteMorphismOfTopoi T)⁻¹ :=
  let adjπS :=
    (relocalizationFunctor (𝟙 S)).sheafAdjunctionContinuous (Type (u + 1))
      S.smallEtaleTopology (S.overGrothendieckTopology @Etale)
  let adjπT :=
    (relocalizationFunctor (𝟙 T)).sheafAdjunctionContinuous (Type (u + 1))
      T.smallEtaleTopology (T.overGrothendieckTopology @Etale)
  let adjSmall :=
    (smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology
  let adjBigCont :=
    (Over.pullback f).sheafAdjunctionContinuous (Type (u + 1))
      (S.overGrothendieckTopology @Etale) (T.overGrothendieckTopology @Etale)
  Functor.isoWhiskerLeft ((siteMorphismOfTopoi S)⁻¹) (bigInverseImageIsoPullback f) ≪≫
    Adjunction.leftAdjointCompIso adjπS adjBigCont (adjSmall.comp adjπT)
      (Functor.sheafPushforwardContinuousComp'
          (smallBigRelocalizationSiteIso f).symm (Type (u + 1))
          S.smallEtaleTopology (S.overGrothendieckTopology @Etale)
          (T.overGrothendieckTopology @Etale) ≪≫
        (Functor.sheafPushforwardContinuousComp'
          (Iso.refl (smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T)))
          (Type (u + 1)) S.smallEtaleTopology T.smallEtaleTopology
          (T.overGrothendieckTopology @Etale)).symm)

/-- Canonical Type-valued mate `π_S⁻¹ ∘ f_small,* ⟶ f_big,* ∘ π_T⁻¹`. -/
noncomputable def smallBigPushforwardHom :
    (smallMorphism f).pushforward ⋙ (siteMorphismOfTopoi S)⁻¹ ⟶
      (siteMorphismOfTopoi T)⁻¹ ⋙ (Big.morphismOfTopoi f).pushforward :=
  DerivedBaseChange.map
    (smallMorphism f).adjunction
    (Big.morphismOfTopoi f).adjunction
    (smallBigInverseImageSquare f)


end TypeSheaves

/-- Direct image of abelian sheaves along the big étale morphism of `f`. -/
noncomputable abbrev bigAbelianPushforward
    [∀ P : (Over T)ᵒᵖ ⥤ AddCommGrpCat.{u},
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤
      Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  (Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u}
    (T.overGrothendieckTopology @Etale) (S.overGrothendieckTopology @Etale)

/-- Inverse image of abelian sheaves along the big étale morphism of `f`. -/
noncomputable abbrev bigAbelianInverseImage :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤
      Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  Scheme.etaleTopology.overMapPullback AddCommGrpCat.{u} f

section AbelianSheaves

variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ P : (Over T)ᵒᵖ ⥤ AddCommGrpCat.{u},
    (Over.map f).op.HasPointwiseRightKanExtension P]

/-- Inverse-image square `π_S⁻¹ ⋙ f_big⁻¹ ≅ f_small⁻¹ ⋙ π_T⁻¹` on abelian sheaves. -/
noncomputable def abelianSmallBigInverseImageSquare :
    etalePiInverseImage_affine S ⋙ bigAbelianInverseImage f ≅
      etaleAbelianSheafPullback f ⋙ etalePiInverseImage_affine T :=
  let adjBig :=
    Scheme.etaleTopology.overMapPushforwardAdjunction AddCommGrpCat.{u} f
  let adjπS := etalePiAdjunction_affine S
  let adjπT := etalePiAdjunction_affine T
  let adjSmall :=
    (smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology
  Adjunction.leftAdjointCompIso adjπS adjBig (adjSmall.comp adjπT)
      (Functor.sheafPushforwardContinuousComp'
          (smallBigRelocalizationSiteIso f).symm AddCommGrpCat.{u}
          S.smallEtaleTopology (S.overGrothendieckTopology @Etale)
          (T.overGrothendieckTopology @Etale) ≪≫
        (Functor.sheafPushforwardContinuousComp'
          (Iso.refl (smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T)))
          AddCommGrpCat.{u} S.smallEtaleTopology T.smallEtaleTopology
          (T.overGrothendieckTopology @Etale)).symm)

/-- Canonical abelian mate `π_S⁻¹ ∘ f_small,* ⟶ f_big,* ∘ π_T⁻¹`. -/
noncomputable def abelianSmallBigPushforwardHom :
    abelianPushforwardAlong f ⋙ etalePiInverseImage_affine S ⟶
      etalePiInverseImage_affine T ⋙ bigAbelianPushforward f :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology)
    (Scheme.etaleTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u} f)
    (abelianSmallBigInverseImageSquare f)


section AbelianDerived

variable [PreservesFiniteLimits (bigAbelianInverseImage f)]
variable [PreservesFiniteColimits (bigAbelianInverseImage f)]
variable [(abelianPushforwardAlong f).Additive]
variable [(bigAbelianPushforward f).Additive]
variable [HasDerivedCategory.{w} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w}
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

/-- Exact inverse image `π_S⁻¹` on abelian small-étale sheaves. -/
noncomputable abbrev etalePiExact (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ₑ
      Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  ExactFunctor.of (etalePiInverseImage_affine X)

/-- Exact inverse image along the big étale morphism of `f`. -/
noncomputable abbrev bigEtaleExact :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤ₑ
      Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  ExactFunctor.of (bigAbelianInverseImage f)

/-- Bounded-below derived inverse image `π_S⁻¹` on `D⁺`. -/
noncomputable abbrev plusPiInverseImage (X : Scheme.{u})
    [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w}
      (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory.Plus
        (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  ExactFunctor.Derived.Plus.functor (etalePiExact X)

/-- Bounded-below derived inverse image along the big étale morphism of `f`. -/
noncomputable abbrev plusBigInverseImage :
    DerivedCategory.Plus
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) ⥤
      DerivedCategory.Plus
        (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  ExactFunctor.Derived.Plus.functor (bigEtaleExact f)

/-- Bounded-below derived direct image along the big étale morphism of `f`. -/
noncomputable abbrev plusBigDerivedPushforward
    [(bigAbelianPushforward f).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}))] :
    DerivedCategory.Plus
      (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) ⥤
      DerivedCategory.Plus
        (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  Adjunction.Derived.Plus.right (bigAbelianPushforward f)

/-- Bundled exact-functor form of the abelian inverse-image square. -/
noncomputable def abelianSmallBigExactSquare :
    (etalePiExact S).comp (bigEtaleExact f) ≅
      (etalePullbackExact.{u} f).comp (etalePiExact T) :=
  (exactFunctor
      (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})).isoMk
    (abelianSmallBigInverseImageSquare f)

/-- Inverse-image square on `D⁺` induced by the abelian small/big square. -/
noncomputable def plusSmallBigInverseImageSquare :
    plusPiInverseImage S ⋙ plusBigInverseImage f ≅
      ExactFunctor.Derived.Plus.functor (etalePullbackExact.{u} f) ⋙
        plusPiInverseImage T :=
  ExactFunctor.Derived.Plus.squareIso
    (etalePiExact S) (bigEtaleExact f) (etalePullbackExact.{u} f) (etalePiExact T)
    (abelianSmallBigExactSquare f)

section PlusDerived

variable [EnoughInjectives (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

variable [(abelianPushforwardAlong f).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}))]
variable [(bigAbelianPushforward f).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso
      (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}))]

/-- Canonical `D⁺` mate `π_S⁻¹ Rf_small,* ⟶ Rf_big,* π_T⁻¹`. -/
noncomputable def plusSmallBigPushforwardHom :
    Adjunction.Derived.Plus.right (abelianPushforwardAlong f) ⋙ plusPiInverseImage S ⟶
      plusPiInverseImage T ⋙ plusBigDerivedPushforward f :=
  DerivedBaseChange.map
    (Adjunction.Derived.Plus.adjunction (etalePullbackExact.{u} f)
      (abelianPushforwardAlong f)
      ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology T.smallEtaleTopology))
    (Adjunction.Derived.Plus.adjunction (bigEtaleExact f)
      (bigAbelianPushforward f)
      (Scheme.etaleTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u} f))
    (plusSmallBigInverseImageSquare f)


end PlusDerived

section UnboundedDerived

variable [IsGrothendieckAbelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian
    (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]

/-- Unbounded derived inverse image `π_S⁻¹`. -/
noncomputable abbrev unboundedPiInverseImage (X : Scheme.{u})
    [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w}
      (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory
        (Sheaf (X.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  (etalePiExact X).mapDerivedCategory

/-- Unbounded derived inverse image along the big étale morphism of `f`. -/
noncomputable abbrev unboundedBigInverseImage :
    DerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) ⥤
      DerivedCategory
        (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  (bigEtaleExact f).mapDerivedCategory

/-- Unbounded derived direct image along the small étale morphism of `f`. -/
noncomputable abbrev unboundedSmallDerivedPushforward
    [IsGrothendieckAbelian (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})] :
    DerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  Adjunction.Derived.KInjective.right (abelianPushforwardAlong f)

/-- Unbounded derived direct image along the big étale morphism of `f`. -/
noncomputable abbrev unboundedBigDerivedPushforward
    [IsGrothendieckAbelian
      (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    DerivedCategory
      (Sheaf (T.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) ⥤
      DerivedCategory
        (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  Adjunction.Derived.KInjective.right (bigAbelianPushforward f)

/-- Inverse-image square on unbounded derived categories. -/
noncomputable def unboundedSmallBigInverseImageSquare :
    unboundedPiInverseImage S ⋙ unboundedBigInverseImage f ≅
      (etalePullbackExact.{u} f).mapDerivedCategory ⋙ unboundedPiInverseImage T :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (etalePiExact S) (bigEtaleExact f)).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (abelianSmallBigExactSquare f) ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso
      (etalePullbackExact.{u} f) (etalePiExact T)

/-- Canonical unbounded derived mate `π_S⁻¹ Rf_small,* ⟶ Rf_big,* π_T⁻¹`. -/
noncomputable def unboundedSmallBigPushforwardHom :
    unboundedSmallDerivedPushforward f ⋙ unboundedPiInverseImage S ⟶
      unboundedPiInverseImage T ⋙ unboundedBigDerivedPushforward f :=
  DerivedBaseChange.map
    (Adjunction.Derived.KInjective.adjunction (etalePullbackExact.{u} f)
      (abelianPushforwardAlong f)
      ((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
        S.smallEtaleTopology T.smallEtaleTopology))
    (Adjunction.Derived.KInjective.adjunction (bigEtaleExact f)
      (bigAbelianPushforward f)
      (Scheme.etaleTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u} f))
    (unboundedSmallBigInverseImageSquare f)


end UnboundedDerived

end AbelianDerived

end AbelianSheaves

/-- Inverse image of small-étale `ZMod n`-module sheaves along identity-base relocalization. -/
noncomputable def zmodPiInverseImage (X : Scheme.{u}) (n : ℕ)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify (X.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf (X.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) :=
  (relocalizationFunctor (𝟙 X)).sheafPullback (ModuleCat.{u} (ZMod n))
    X.smallEtaleTopology (X.overGrothendieckTopology @Etale)

/-- Direct image of `ZMod n`-module sheaves along the big étale morphism of `f`. -/
noncomputable abbrev zmodBigPushforward (n : ℕ)
    [∀ P : (Over T)ᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) :=
  (Over.map f).sheafPushforwardCocontinuous (ModuleCat.{u} (ZMod n))
    (T.overGrothendieckTopology @Etale) (S.overGrothendieckTopology @Etale)

/-- Inverse image of `ZMod n`-module sheaves along the big étale morphism of `f`. -/
noncomputable abbrev zmodBigInverseImage (n : ℕ) :
    Sheaf (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)) :=
  Scheme.etaleTopology.overMapPullback (ModuleCat.{u} (ZMod n)) f

/-- Inverse-image square on sheaves of `ZMod n`-modules. -/
noncomputable def zmodSmallBigInverseImageSquare (n : ℕ)
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [HasSheafify (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [∀ P : T.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 T)).op.HasLeftKanExtension P]
    [((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint] :
    zmodPiInverseImage S n ⋙ zmodBigInverseImage f n ≅
      zmodSheafPullback f n ⋙ zmodPiInverseImage T n :=
  let adjBig :=
    Scheme.etaleTopology.overMapPushforwardAdjunction (ModuleCat.{u} (ZMod n)) f
  let adjπS :=
    (relocalizationFunctor (𝟙 S)).sheafAdjunctionContinuous (ModuleCat.{u} (ZMod n))
      S.smallEtaleTopology (S.overGrothendieckTopology @Etale)
  let adjπT :=
    (relocalizationFunctor (𝟙 T)).sheafAdjunctionContinuous (ModuleCat.{u} (ZMod n))
      T.smallEtaleTopology (T.overGrothendieckTopology @Etale)
  let adjSmall := zmodSheafAdjunction f n
  let adjBigCont :=
    (Over.pullback f).sheafAdjunctionContinuous (ModuleCat.{u} (ZMod n))
      (S.overGrothendieckTopology @Etale) (T.overGrothendieckTopology @Etale)
  let isoPullback :
      zmodBigInverseImage f n ≅
        (Over.pullback f).sheafPullback (ModuleCat.{u} (ZMod n))
          (S.overGrothendieckTopology @Etale) (T.overGrothendieckTopology @Etale) :=
    Adjunction.leftAdjointUniq adjBig adjBigCont
  Functor.isoWhiskerLeft (zmodPiInverseImage S n) isoPullback ≪≫
    Adjunction.leftAdjointCompIso adjπS adjBigCont (adjSmall.comp adjπT)
      (Functor.sheafPushforwardContinuousComp'
          (smallBigRelocalizationSiteIso f).symm (ModuleCat.{u} (ZMod n))
          S.smallEtaleTopology (S.overGrothendieckTopology @Etale)
          (T.overGrothendieckTopology @Etale) ≪≫
        (Functor.sheafPushforwardContinuousComp'
          (Iso.refl (smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T)))
          (ModuleCat.{u} (ZMod n)) S.smallEtaleTopology T.smallEtaleTopology
          (T.overGrothendieckTopology @Etale)).symm)

/-- Bundled exact-functor form of the `ZMod n` inverse-image square. -/
noncomputable def zmodSmallBigExactSquare (n : ℕ)
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [HasSheafify (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [∀ P : T.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 T)).op.HasLeftKanExtension P]
    [((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]
    [PreservesFiniteLimits (zmodPiInverseImage S n)]
    [PreservesFiniteColimits (zmodPiInverseImage S n)]
    [PreservesFiniteLimits (zmodPiInverseImage T n)]
    [PreservesFiniteColimits (zmodPiInverseImage T n)]
    [PreservesFiniteLimits (zmodBigInverseImage f n)]
    [PreservesFiniteColimits (zmodBigInverseImage f n)]
    [(zmodSheafPullback f n).Additive]
    [(zmodPiInverseImage S n).Additive]
    [(zmodPiInverseImage T n).Additive]
    [(zmodBigInverseImage f n).Additive] :
    (ExactFunctor.of (zmodPiInverseImage S n)).comp
      (ExactFunctor.of (zmodBigInverseImage f n)) ≅
      (zmodPullbackExact f n).comp (ExactFunctor.of (zmodPiInverseImage T n)) :=
  (exactFunctor
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))
      (Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)))).isoMk
    (zmodSmallBigInverseImageSquare f n)

/-- Canonical `D(T_étale, ZMod n)` mate `π_S⁻¹ Rf_small,* ⟶ Rf_big,* π_T⁻¹`. -/
noncomputable def zmodSmallBigPushforwardHom (n : ℕ)
    [NeZero n]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [HasSheafify (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory
      (Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)))]
    [IsGrothendieckAbelian (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [IsGrothendieckAbelian
      (Sheaf (T.overGrothendieckTopology @Etale) (ModuleCat.{u} (ZMod n)))]
    [∀ P : S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [∀ P : T.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (relocalizationFunctor (𝟙 T)).op.HasLeftKanExtension P]
    [∀ P : (Over T)ᵒᵖ ⥤ ModuleCat.{u} (ZMod n),
      (Over.map f).op.HasPointwiseRightKanExtension P]
    [((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
        S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]
    [PreservesFiniteLimits (zmodPiInverseImage S n)]
    [PreservesFiniteColimits (zmodPiInverseImage S n)]
    [PreservesFiniteLimits (zmodPiInverseImage T n)]
    [PreservesFiniteColimits (zmodPiInverseImage T n)]
    [PreservesFiniteLimits (zmodBigInverseImage f n)]
    [PreservesFiniteColimits (zmodBigInverseImage f n)]
    [(zmodSheafPushforward f n).Additive]
    [(zmodBigPushforward f n).Additive]
    [(zmodSheafPullback f n).Additive]
    [(zmodPiInverseImage S n).Additive]
    [(zmodPiInverseImage T n).Additive]
    [(zmodBigInverseImage f n).Additive] :
    zmodDerivedPushforward f n ⋙
        (ExactFunctor.of (zmodPiInverseImage S n)).mapDerivedCategory ⟶
      (ExactFunctor.of (zmodPiInverseImage T n)).mapDerivedCategory ⋙
        Adjunction.Derived.KInjective.right (zmodBigPushforward f n) :=
  DerivedBaseChange.map
    (Adjunction.Derived.KInjective.adjunction (zmodPullbackExact f n)
      (zmodSheafPushforward f n) (zmodSheafAdjunction f n))
    (Adjunction.Derived.KInjective.adjunction
      (ExactFunctor.of (zmodBigInverseImage f n)) (zmodBigPushforward f n)
      (Scheme.etaleTopology.overMapCocontinuousAdjunction (ModuleCat.{u} (ZMod n)) f))
    ((ExactFunctor.MapDerivedCategory.compFunctorIso
        (ExactFunctor.of (zmodPiInverseImage S n))
        (ExactFunctor.of (zmodBigInverseImage f n))).symm ≪≫
      ExactFunctor.MapDerivedCategory.mapIso (zmodSmallBigExactSquare f n) ≪≫
      ExactFunctor.MapDerivedCategory.compFunctorIso
        (zmodPullbackExact f n) (ExactFunctor.of (zmodPiInverseImage T n)))


end AlgebraicGeometry.Scheme.Etale.SmallToBig

end

end
