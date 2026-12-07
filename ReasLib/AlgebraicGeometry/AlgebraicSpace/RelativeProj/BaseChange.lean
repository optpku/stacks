module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange.SchemeGluing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange.QuadruplePushalong
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange.PointEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Presentation
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Base change for relative projective functors of algebraic spaces

Relative representability and the canonical Stacks 084B base-change isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf.InternalModule
open SheafOfModules SheafOfModules.RingedSite
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}

/-- The structural map of a relative projective functor associated to quadruples is
representable. -/
theorem baseMap_relativelyRepresentable {𝒜} (F : ProjFunctor X 𝒜)
    (deg : DegreePieces 𝒜) (hF : F.IsAssociatedToQuadruples deg) :
    yoneda.relativelyRepresentable F.baseMap :=
  sorry

/-- The algebraic space over `S` whose functor of points is a relative projective functor
associated to quadruples. -/
def toAlgebraicSpace {𝒜} (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) : AlgebraicSpace S :=
  ofRelativelyRepresentable F.baseMap (baseMap_relativelyRepresentable F deg hF)

/-- The functor of points of `toAlgebraicSpace F hF` is the underlying functor of `F`. -/
theorem toAlgebraicSpace_functorOfPoints {𝒜} (F : ProjFunctor X 𝒜)
    {deg : DegreePieces 𝒜} (hF : F.IsAssociatedToQuadruples deg) :
    (toAlgebraicSpace F hF).functorOfPoints = F.toFunctor :=
  rfl

/-- The structure morphism `π : toAlgebraicSpace F ⟶ X` is the stored base map of `F`. -/
def toAlgebraicSpace_hom {𝒜} (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) :
    toAlgebraicSpace F hF ⟶ X :=
  ofRelativelyRepresentable_hom F.baseMap (baseMap_relativelyRepresentable F deg hF)

/-- `toAlgebraicSpace_hom F hF` is the stored base map of `F`. -/
theorem toAlgebraicSpace_hom_eq {𝒜} (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) :
    toAlgebraicSpace_hom F hF = F.baseMap :=
  rfl

/-- The quadruple construction of relative Proj has the canonical scheme `Proj`
presentation on every affine étale chart of the base. This connects the algebraic space
of Stacks 084C to the local-Proj properties of Stacks 084E and subsequent lemmas. -/
theorem toAlgebraicSpace_hom_isEtaleLocallyProj {𝒜} (F : ProjFunctor X 𝒜)
    {deg : DegreePieces 𝒜} (hF : F.IsAssociatedToQuadruples deg) :
    IsEtaleLocallyProj 𝒜 (toAlgebraicSpace_hom F hF) :=
  sorry

namespace ProjFunctor

set_option backward.isDefEq.respectTransparency false

/-- Quasi-compact test schemes, on which quadruples classify points directly. -/
def qcTestObjects (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun T ↦ CompactSpace T.left

/-- Affine open covers make the quasi-compact tests cover dense. -/
theorem qcTestObjects_coverDense (S : Scheme.{u}) :
    (qcTestObjects S).ι.IsCoverDense (Scheme.fppfTopology.over S) := by
  constructor
  intro T
  let C := T.left.affineCover
  let V (i : C.I₀) : Over S := Over.mk (C.f i ≫ T.hom)
  let f (i : C.I₀) : V i ⟶ T := Over.homMk (C.f i) rfl
  have hC : Sieve.ofArrows V f ∈ (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (C.changeProp (Q :=
      @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation)
        (fun i ↦ ⟨inferInstance, inferInstance⟩)).mem_grothendieckTopology
  apply (Scheme.fppfTopology.over S).superset_covering _ hC
  apply (Sieve.generate_le_iff _ _).2
  intro U k hk
  cases hk with
  | mk i =>
    exact Presieve.in_coverByImage (qcTestObjects S).ι
      (Y := ⟨V i, inferInstanceAs (CompactSpace (C.X i))⟩) (f i)

namespace IsAssociatedToQuadruples

variable {F G : ProjFunctor X 𝒜} {deg : DegreePieces 𝒜}

/-- The comparison on the full subcategory of quasi-compact tests. -/
def compareQcHom (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) :
    (qcTestObjects S).ι.op ⋙ F.toFunctor ⟶ (qcTestObjects S).ι.op ⋙ G.toFunctor where
  app T := by
    letI : CompactSpace T.unop.obj.left := T.unop.property
    exact TypeCat.ofHom (compareQc hF hG T.unop.obj)
  naturality T T' g := by
    letI : CompactSpace T.unop.obj.left := T.unop.property
    letI : CompactSpace T'.unop.obj.left := T'.unop.property
    ext x
    exact compareQc_naturality hF hG _ _ g.unop.hom x

/-- The componentwise open-limit comparison is natural. Descent is used only to
prove this law; the actual values are those explicitly defined by `compareApp`. -/
theorem compareApp_naturality (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) (T T' : Over S) (g : T' ⟶ T)
    (x : F.toFunctor.obj (op T)) :
    compareApp hF hG T' (F.toFunctor.map (op g) x) =
      G.toFunctor.map (op g) (compareApp hF hG T x) := by
  letI := qcTestObjects_coverDense S
  let H : F.toFunctor ⟶ G.toFunctor :=
    Functor.IsCoverDense.sheafHom (G := (qcTestObjects S).ι)
      (ℱ' := ⟨G.toFunctor, (toAlgebraicSpace G hG).isSheaf⟩) (compareQcHom hF hG)
  have hH (U : Over S) [CompactSpace U.left] (y : F.toFunctor.obj (op U)) :
      H.app (op U) y = compareQc hF hG U y := by
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq
        (G := (qcTestObjects S).ι)
        (ℱ' := ⟨G.toFunctor, (toAlgebraicSpace G hG).isSheaf⟩)
        (compareQcHom hF hG)) (op ⟨U, (inferInstance : CompactSpace U.left)⟩)) y
  have hApp (U : Over S) (y : F.toFunctor.obj (op U)) :
      compareApp hF hG U y = H.app (op U) y := by
    apply (hG.qcLimit U).injective
    apply ProjFunctor.QcCompatibleSystem.ext
    intro V hV
    rw [hG.qcLimit_restrict, hG.qcLimit_restrict, compareApp_restrict]
    rw [← hH]
    exact ConcreteCategory.congr_hom (H.naturality (op (openOverι U V))) y
  rw [hApp, hApp]
  exact ConcreteCategory.congr_hom (H.naturality (op g)) x

/-- The canonical comparison of two quadruple functors. Both directions use
the stored representatives and quasi-compact open limits, with proved inverse laws. -/
def comparisonIso (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) : F.toFunctor ≅ G.toFunctor where
  hom :=
    { app T := TypeCat.ofHom (compareApp hF hG T.unop)
      naturality T T' g := by
        ext x
        exact compareApp_naturality hF hG _ _ g.unop x }
  inv :=
    { app T := TypeCat.ofHom (compareApp hG hF T.unop)
      naturality T T' g := by
        ext x
        exact compareApp_naturality hG hF _ _ g.unop x }
  hom_inv_id := by ext T x; exact compareApp_compareApp hF hG T.unop x
  inv_hom_id := by ext T x; exact compareApp_compareApp hG hF T.unop x

/-- The canonical comparison commutes with the morphisms to the base. -/
theorem comparisonIso_hom_baseMap (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) :
    (comparisonIso hF hG).hom ≫ G.baseMap = F.baseMap := by
  letI := qcTestObjects_coverDense S
  ext T x
  apply Functor.IsCoverDense.ext (qcTestObjects S).ι
    ⟨X.functorOfPoints, X.isSheaf⟩ T.unop
  intro U f
  letI : CompactSpace U.obj.left := U.property
  change X.functorOfPoints.map (op f)
      (G.baseMap.app T (compareApp hF hG T.unop x)) =
    X.functorOfPoints.map (op f) (F.baseMap.app T x)
  calc
    _ = G.baseMap.app (op U.obj)
        (G.toFunctor.map (op f) (compareApp hF hG T.unop x)) :=
      (ConcreteCategory.congr_hom (G.baseMap.naturality (op f)) _).symm
    _ = G.baseMap.app (op U.obj)
        (compareApp hF hG U.obj (F.toFunctor.map (op f) x)) :=
      congrArg (G.baseMap.app (op U.obj))
        (compareApp_naturality hF hG T.unop U.obj f x).symm
    _ = F.baseMap.app (op U.obj) (F.toFunctor.map (op f) x) :=
      (congrArg (G.baseMap.app (op U.obj))
        (compareApp_eq_compareQc hF hG U.obj _)).trans (compareQc_base hF hG U.obj _)
    _ = _ := ConcreteCategory.congr_hom (F.baseMap.naturality (op f)) x

end IsAssociatedToQuadruples
end ProjFunctor

/-- Canonical identification of the spaces represented by two classifications
of the same relative projective quadruples. -/
def toAlgebraicSpaceComparison {𝒜} {F G : ProjFunctor X 𝒜} {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) (hG : G.IsAssociatedToQuadruples deg) :
    toAlgebraicSpace F hF ≅ toAlgebraicSpace G hG where
  hom := (hF.comparisonIso hG).hom
  inv := (hF.comparisonIso hG).inv
  hom_inv_id := (hF.comparisonIso hG).hom_inv_id
  inv_hom_id := (hF.comparisonIso hG).inv_hom_id

/-- On a quasi-compact test scheme the comparison preserves the quadruple class. -/
theorem toAlgebraicSpaceComparison_hom_app {𝒜} {F G : ProjFunctor X 𝒜}
    {deg : DegreePieces 𝒜} (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) (T : Over S) [CompactSpace T.left]
    (x : F.toFunctor.obj (op T)) :
    (toAlgebraicSpaceComparison hF hG).hom.app (op T) x =
      hG.pointOf T (hF.quadrupleOf T x) :=
  hF.compareApp_eq_compareQc hG T x

/-- The canonical identification is over the original base algebraic space. -/
theorem toAlgebraicSpaceComparison_hom_over {𝒜} {F G : ProjFunctor X 𝒜}
    {deg : DegreePieces 𝒜} (hF : F.IsAssociatedToQuadruples deg)
    (hG : G.IsAssociatedToQuadruples deg) :
    (toAlgebraicSpaceComparison hF hG).hom ≫ toAlgebraicSpace_hom G hG =
      toAlgebraicSpace_hom F hF :=
  hF.comparisonIso_hom_baseMap hG


/-- The fibre product `Z ×_X F` as an algebraic space. -/
def pullbackOverSpace {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    {deg : DegreePieces 𝒜} (hF : F.IsAssociatedToQuadruples deg) :
    AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver g (toAlgebraicSpace_hom F hF) X.isSheaf X.representableDiagonal

/-- The functor of points of `pullbackOverSpace g F hF` is the categorical pullback of
`g` and `F.baseMap`. -/
theorem pullbackOverSpace_functorOfPoints {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) :
    (pullbackOverSpace g F hF).functorOfPoints = functorPullback g F :=
  rfl

/-- For a morphism `g : Z ⟶ X` with `Z` a scheme, there is a
canonical isomorphism `underline{Proj}_Z(g^* 𝒜) = Z ×_X F`. -/
@[stacks 084B]
def baseChangeIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)] :
    ofOver (relativeProjOver g deg) ≅ pullbackOverSpace g F hF where
  hom := (RelativeProjBaseChangeData.ofPushalong g F hF).toPullbackIso'.hom
  inv := (RelativeProjBaseChangeData.ofPushalong g F hF).toPullbackIso'.inv
  hom_inv_id :=
    (RelativeProjBaseChangeData.ofPushalong g F hF).toPullbackIso'.hom_inv_id
  inv_hom_id :=
    (RelativeProjBaseChangeData.ofPushalong g F hF).toPullbackIso'.inv_hom_id

/-- The isomorphism `underline{Proj}_Z(g^* 𝒜) ≅ Z ×_X F` commutes with the structure
maps to `Z`. -/
theorem baseChangeIso_fst {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)] :
    (baseChangeIso g F hF).hom ≫
        AlgebraicGeometry.AlgebraicSpace.pullbackOverFst g (toAlgebraicSpace_hom F hF) X.isSheaf
          X.representableDiagonal =
      yoneda.map (relativeProjToZ g deg) :=
  by
    apply NatTrans.ext
    funext T
    change
      ((RelativeProjBaseChangeData.ofPushalong g F hF).toBaseChangeIsoHom.app T ≫
          (baseChangeObjIsoPullback g F T).hom) ≫
          (pullback.fst (C := (Over S)ᵒᵖ ⥤ Type u) g F.baseMap).app T =
        (yoneda.map (relativeProjToZ g deg)).app T
    apply ConcreteCategory.hom_ext
    intro f
    change
      (pullback.fst (C := (Over S)ᵒᵖ ⥤ Type u) g F.baseMap).app T
          ((pullbackObjIso g F.baseMap T).inv
            ((Types.pullbackIsoPullback (g.app T) (F.baseMap.app T)).inv
              ((RelativeProjBaseChangeData.ofPushalong g F hF).homApp T f))) = _
    calc
      _ = pullback.fst (g.app T) (F.baseMap.app T)
          ((Types.pullbackIsoPullback (g.app T) (F.baseMap.app T)).inv
            ((RelativeProjBaseChangeData.ofPushalong g F hF).homApp T f)) :=
        ConcreteCategory.congr_hom (pullbackObjIso_inv_comp_fst g F.baseMap T) _
      _ = ((RelativeProjBaseChangeData.ofPushalong g F hF).homApp T f).1.1 :=
        ConcreteCategory.congr_hom
          (Types.pullbackIsoPullback_inv_fst (g.app T) (F.baseMap.app T)) _
      _ = _ := rfl

/-- The morphism `Z' ×_X F ⟶ Z ×_X F` induced by a morphism of schemes `h : Z' ⟶ Z`
over `X`. -/
def pullbackOverSpaceMap {Z Z' : Over S} (g : ofOver Z ⟶ X)
    (h : ofOver Z' ⟶ ofOver Z) (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg) :
    pullbackOverSpace (h ≫ g) F hF ⟶ pullbackOverSpace g F hF :=
  RelativeProjBaseChangeData.pullbackFunctorMap g h F

/-- The canonical isomorphism is compatible with further base
change along a morphism of schemes over `S`. -/
@[stacks 084B]
theorem baseChangeIso_comp {Z Z' : Over S} (g : ofOver Z ⟶ X)
    (h : ofOver Z' ⟶ ofOver Z)
    (F : ProjFunctor X 𝒜) {deg : DegreePieces 𝒜}
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [F_Z' : AlgebraicGeometry.RelativeProjFunctor Z'.left
      (pullbackAlgebra (h ≫ g) deg)] :
    (baseChangeIso (h ≫ g) F hF).hom ≫
        pullbackOverSpaceMap g h F hF =
      ofOverMap (RelativeProjBaseChangeData.furtherRelativeProjMap g h F hF) ≫
        (baseChangeIso g F hF).hom :=
  sorry


end AlgebraicGeometry.AlgebraicSpace.RelativeProj
