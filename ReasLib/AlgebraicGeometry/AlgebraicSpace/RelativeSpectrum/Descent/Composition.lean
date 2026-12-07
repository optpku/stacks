module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.ChartCartesian

/-!
# Concrete composition in the relative-spectrum descent relation

The triple-overlap scheme is the actual pullback of the base atlas relation.
Chart-spectrum pullback lifts provide the limiting cone of its spectrum, and
the represented kernel-pair lift supplies the composition map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace RelativeSpectrumComposition

open Opposite RingedSpace

variable {T E F : Scheme.{u}} {B : T.QcAlgebraUnder}
  {A : S.QcAlgebraUnder}

set_option backward.isDefEq.respectTransparency false in
/-- Push a point forward along its given algebra map, using sheaf pushforward. -/
def mapOverPoint (f : T ⟶ S)
    (α : A.obj ⟶ Scheme.qcAlgebraPushforwardTarget f B)
    (p : Scheme.relativeSpectrumPair B E) : Scheme.relativeSpectrumPair A E :=
  ⟨p.1 ≫ f, Under.homMk
    (α.right ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} f.toShHom.hom.base).map p.2.right) (by
      rw [← Category.assoc, α.w]
      change (Hom.commRingSheafPushforwardMap f.toShHom ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.toShHom.hom.base).map B.obj.hom) ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.toShHom.hom.base).map p.2.right = _
      rw [Category.assoc, ← Functor.map_comp]
      erw [p.2.w]
      rfl)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual pushforward of a point commutes with precomposition. -/
theorem mapOverPoint_pullback (f : T ⟶ S)
    (α : A.obj ⟶ Scheme.qcAlgebraPushforwardTarget f B)
    (a : F ⟶ E) (p : Scheme.relativeSpectrumPair B E) :
    mapOverPoint f α (Scheme.relativeSpectrumPairPullbackMap B a p) =
      Scheme.relativeSpectrumPairPullbackMap A a (mapOverPoint f α p) := by
  apply Sigma.ext (Category.assoc a p.1 f)
  apply heq_of_eq
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  exact (Category.assoc
    ((InducedCategory.Hom.hom α.right).app W)
    ((InducedCategory.Hom.hom p.2.right).app (op (f ⁻¹ᵁ W.unop)))
    (a.app (p.1 ⁻¹ᵁ (f ⁻¹ᵁ W.unop)))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the explicit inverse to the universal-point correspondence. -/
theorem pointMap_naturality (A : S.QcAlgebraUnder)
    (a : F ⟶ E) (p : Scheme.relativeSpectrumPair A E) :
    Scheme.relativeSpectrumPointMap A (Scheme.relativeSpectrumPairPullbackMap A a p) =
      a ≫ Scheme.relativeSpectrumPointMap A p := by
  apply (Scheme.relativeSpectrumHomEquiv A F).injective
  change Scheme.relativeSpectrumPairPullbackMap A _ (Scheme.relativeSpectrumOver A).point = _
  rw [Scheme.relativeSpectrumHomEquiv_right_inv]
  change _ = Scheme.relativeSpectrumFunctorMap A (op (a ≫ _)) _
  rw [show op (a ≫ Scheme.relativeSpectrumPointMap A p) =
      (Scheme.relativeSpectrumPointMap A p).op ≫ a.op from rfl,
    Scheme.relativeSpectrumFunctor_map_comp]
  change _ = Scheme.relativeSpectrumPairPullbackMap A a
    (Scheme.relativeSpectrumPairPullbackMap A (Scheme.relativeSpectrumPointMap A p)
      (Scheme.relativeSpectrumOver A).point)
  rw [Scheme.relativeSpectrumHomEquiv_right_inv]

variable {Q : Scheme.{u}} {X : AlgebraicSpace Q}

set_option backward.isDefEq.respectTransparency false in
/-- Open-chart restriction preserves composition of chart morphisms. -/
theorem openRestriction_comp {U V W : smallEtaleSite X}
    (m : U ⟶ V) (n : V ⟶ W) (P : W.left.left.Opens) :
    chartOpenRestrictionMap (m ≫ n) P =
      chartOpenRestrictionMap m (n.left.left ⁻¹ᵁ P) ≫ chartOpenRestrictionMap n P := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Over.OverMorphism.ext
  exact morphismRestrict_comp m.left.left n.left.left P

set_option backward.isDefEq.respectTransparency false in
/-- Pushing chart points forward twice is the pushforward along the composite. -/
theorem chartPointMap_comp (A : X.QcAlgebraUnder) {U V W : smallEtaleSite X}
    (m : U ⟶ V) (n : V ⟶ W) (p : Scheme.relativeSpectrumPair (onChart A U) E) :
    mapOverPoint (m ≫ n).left.left (onChartMap A (m ≫ n)) p =
      mapOverPoint n.left.left (onChartMap A n)
        (mapOverPoint m.left.left (onChartMap A m) p) := by
  apply Sigma.ext (Category.assoc p.1 m.left.left n.left.left).symm
  apply heq_of_eq
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext P
  change A.obj.right.obj.map (chartOpenRestrictionMap (m ≫ n) P.unop).op ≫ _ =
    A.obj.right.obj.map (chartOpenRestrictionMap n P.unop).op ≫
      (A.obj.right.obj.map (chartOpenRestrictionMap m (n.left.left ⁻¹ᵁ P.unop)).op ≫ _)
  rw [openRestriction_comp, op_comp, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual glued chart-spectrum maps preserve composition. -/
theorem chartSpectrum_comp (A : X.QcAlgebraUnder) {U V W : smallEtaleSite X}
    (m : U ⟶ V) (n : V ⟶ W) :
    chartSpectrumMap A m ≫ chartSpectrumMap A n = chartSpectrumMap A (m ≫ n) := by
  change chartSpectrumMap A m ≫ Scheme.relativeSpectrumPointMap (onChart A W)
    (mapOverPoint n.left.left (onChartMap A n) (Scheme.relativeSpectrumOver (onChart A V)).point) = _
  rw [← pointMap_naturality, ← mapOverPoint_pullback]
  change Scheme.relativeSpectrumPointMap (onChart A W)
    (mapOverPoint n.left.left (onChartMap A n)
      (Scheme.relativeSpectrumPairPullbackMap (onChart A V)
        (Scheme.relativeSpectrumPointMap (onChart A V)
          (mapOverPoint m.left.left (onChartMap A m)
            (Scheme.relativeSpectrumOver (onChart A U)).point))
        (Scheme.relativeSpectrumOver (onChart A V)).point)) = _
  rw [Scheme.relativeSpectrumHomEquiv_right_inv, ← chartPointMap_comp]
  rfl

end RelativeSpectrumComposition

/-- The actual triple overlap U×_XU×_XU, formed by composing the base relation arrows. -/
abbrev relativeSpectrumTripleOver (X : AlgebraicSpace S) : Over S :=
  pullback (atlasKernelPair_s X) (atlasKernelPair_t X)

set_option backward.isDefEq.respectTransparency false in
/-- The triple overlap as an étale scheme chart of X. -/
def relativeSpectrumTripleChart (X : AlgebraicSpace S) : smallEtaleSite X :=
  @smallEtaleSite.mk S X (relativeSpectrumTripleOver X)
    ((ofOverFunctor S).map (pullback.fst (atlasKernelPair_s X) (atlasKernelPair_t X)) ≫
      atlasKernelPairHom X) (by
      letI : AlgebraicGeometry.Etale
          (pullback.fst (atlasKernelPair_s X) (atlasKernelPair_t X)).left :=
        MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
          ((IsPullback.of_hasPullback (atlasKernelPair_s X) (atlasKernelPair_t X)).map
            (Over.forget S)).flip (atlasKernelPair_t_etale X)
      exact smallEtaleSite.etale_precomp _ _)

/-- Forget the third factor of the triple overlap. -/
def relativeSpectrumTripleChart₁₂ (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart X ⟶ relativeSpectrumKernelChart X :=
  MorphismProperty.CostructuredArrow.homMk
    (pullback.fst (atlasKernelPair_s X) (atlasKernelPair_t X)) trivial rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forget the first factor of the triple overlap. -/
def relativeSpectrumTripleChart₂₃ (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart X ⟶ relativeSpectrumKernelChart X :=
  MorphismProperty.CostructuredArrow.homMk
    (pullback.snd (atlasKernelPair_s X) (atlasKernelPair_t X)) trivial (by
      change yoneda.map (pullback.snd _ _) ≫
          (yoneda.map (atlasKernelPair_t X) ≫ atlasHom X) =
        yoneda.map (pullback.fst _ _) ≫
          (yoneda.map (atlasKernelPair_t X) ≫ atlasHom X)
      erw [← Category.assoc, ← Functor.map_comp, ← pullback.condition,
        Functor.map_comp, Category.assoc, ← atlasKernelPair_t_comp_eq_s_comp X]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Retain the first and third factors using the actual represented kernel-pair lift. -/
def relativeSpectrumTripleChart₁₃ (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart X ⟶ relativeSpectrumKernelChart X :=
  MorphismProperty.CostructuredArrow.homMk
    (yoneda.preimage (((atlasHom_presheaf_etale X).rep.isPullback (atlasHom X)).lift
      (yoneda.map (pullback.fst (atlasKernelPair_s X) (atlasKernelPair_t X) ≫ atlasKernelPair_t X))
      (yoneda.map (pullback.snd (atlasKernelPair_s X) (atlasKernelPair_t X) ≫ atlasKernelPair_s X))
      (by
        erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          atlasKernelPair_t_comp_eq_s_comp X, ← Category.assoc, ← Functor.map_comp,
          pullback.condition, Functor.map_comp, Category.assoc,
          atlasKernelPair_t_comp_eq_s_comp X]
        change yoneda.map (pullback.snd (atlasKernelPair_s X) (atlasKernelPair_t X)) ≫
            yoneda.map (atlasKernelPair_s X) ≫ atlasHom X =
          yoneda.map (pullback.snd (atlasKernelPair_s X) (atlasKernelPair_t X) ≫
            atlasKernelPair_s X) ≫ atlasHom X
        rw [Functor.map_comp, Category.assoc]))) trivial (by
      change yoneda.map (yoneda.preimage _) ≫
          (yoneda.map (atlasKernelPair_t X) ≫ atlasHom X) = _
      erw [Functor.map_preimage, ← Category.assoc]
      have ht : yoneda.map (atlasKernelPair_t X) =
          (atlasHom_presheaf_etale X).rep.fst (atlasHom X) := by
        change yoneda.map (prod.lift _ _ ≫ prod.fst) = _
        erw [prod.lift_fst, Functor.map_preimage]
      erw [ht, IsPullback.lift_fst, Functor.map_comp, Category.assoc]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of the retained 13 chart is the original first projection. -/
theorem relativeSpectrumTripleChart₁₃_t (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart₁₃ X ≫ relativeSpectrumKernelChart_t X =
      relativeSpectrumTripleChart₁₂ X ≫ relativeSpectrumKernelChart_t X := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  have ht : yoneda.map (atlasKernelPair_t X) =
      (atlasHom_presheaf_etale X).rep.fst (atlasHom X) := by
    change yoneda.map (prod.lift _ _ ≫ prod.fst) = _
    erw [prod.lift_fst, Functor.map_preimage]
  change yoneda.map (yoneda.preimage _ ≫ atlasKernelPair_t X) =
    yoneda.map (pullback.fst (atlasKernelPair_s X) (atlasKernelPair_t X) ≫ atlasKernelPair_t X)
  erw [Functor.map_comp, Functor.map_preimage, ht, IsPullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of the retained 13 chart is the original third projection. -/
theorem relativeSpectrumTripleChart₁₃_s (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart₁₃ X ≫ relativeSpectrumKernelChart_s X =
      relativeSpectrumTripleChart₂₃ X ≫ relativeSpectrumKernelChart_s X := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  have hs : yoneda.map (atlasKernelPair_s X) =
      yoneda.map ((atlasHom_presheaf_etale X).rep.snd (atlasHom X)) := by
    change yoneda.map (prod.lift _ _ ≫ prod.snd) = _
    erw [prod.lift_snd]
  change yoneda.map (yoneda.preimage _ ≫ atlasKernelPair_s X) =
    yoneda.map (pullback.snd (atlasKernelPair_s X) (atlasKernelPair_t X) ≫ atlasKernelPair_s X)
  erw [Functor.map_comp, Functor.map_preimage, hs, IsPullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The two adjacent chart projections agree on the middle factor. -/
theorem relativeSpectrumTripleChart_condition (X : AlgebraicSpace S) :
    relativeSpectrumTripleChart₁₂ X ≫ relativeSpectrumKernelChart_s X =
      relativeSpectrumTripleChart₂₃ X ≫ relativeSpectrumKernelChart_t X := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact pullback.condition

/-- The actual chart-spectrum structural map, with its original map to S. -/
def relativeSpectrumChartToBase (A : X.QcAlgebraUnder) (U : smallEtaleSite X) :
    relativeSpectrumChartOver A U ⟶ U.left :=
  Over.homMk (Scheme.relativeSpectrumOver (onChart A U)).π rfl

/-- Chart-spectrum maps commute with the structural maps in the slice over `S`. -/
theorem relativeSpectrumChartOverMap_toBase (A : X.QcAlgebraUnder)
    {U V : smallEtaleSite X} (m : U ⟶ V) :
    relativeSpectrumChartOverMap A m ≫ relativeSpectrumChartToBase A V =
      relativeSpectrumChartToBase A U ≫ m.left := by
  apply Over.OverMorphism.ext
  exact chartSpectrumMap_toBase A m

/-- The chart-spectrum square is also cartesian in the slice over `S`. -/
theorem relativeSpectrumChartOverMap_isPullback (A : X.QcAlgebraUnder)
    {U V : smallEtaleSite X} (m : U ⟶ V) :
    IsPullback (relativeSpectrumChartOverMap A m) (relativeSpectrumChartToBase A U)
      (relativeSpectrumChartToBase A V) m.left := by
  exact IsPullback.of_map (Over.forget S) (relativeSpectrumChartOverMap_toBase A m)
    (chartSpectrumMap_isPullback A m)

set_option backward.isDefEq.respectTransparency false in
/-- The maps of chart spectra in the slice preserve composition. -/
theorem relativeSpectrumChartOverMap_comp (A : X.QcAlgebraUnder) {U V W : smallEtaleSite X}
    (m : U ⟶ V) (n : V ⟶ W) :
    relativeSpectrumChartOverMap A m ≫ relativeSpectrumChartOverMap A n =
      relativeSpectrumChartOverMap A (m ≫ n) := by
  apply Over.OverMorphism.ext
  exact RelativeSpectrumComposition.chartSpectrum_comp A m n

set_option backward.isDefEq.respectTransparency false in
/-- The triple-overlap spectrum cone uses its two actual projection maps. -/
def relativeSpectrumTripleCone (A : X.QcAlgebraUnder) :
    PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t :=
  PullbackCone.mk
    (relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₁₂ X))
    (relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₂₃ X)) (by
      have hs : (relativeSpectrumDescentRelation A).s =
          relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_s X) := prod.lift_snd _ _
      have ht : (relativeSpectrumDescentRelation A).t =
          relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_t X) := prod.lift_fst _ _
      erw [hs, ht, relativeSpectrumChartOverMap_comp, relativeSpectrumChartOverMap_comp,
        relativeSpectrumTripleChart_condition])

set_option backward.isDefEq.respectTransparency false in
/-- A cone of spectrum relation arrows gives the actual cone on the base atlas relation. -/
def relativeSpectrumTripleBaseLift (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    c.pt ⟶ relativeSpectrumTripleOver X :=
  pullback.lift
    (c.fst ≫ relativeSpectrumChartToBase A (relativeSpectrumKernelChart X))
    (c.snd ≫ relativeSpectrumChartToBase A (relativeSpectrumKernelChart X)) (by
      have hs : (relativeSpectrumDescentRelation A).s ≫
          relativeSpectrumChartToBase A (relativeSpectrumAtlasChart X) =
          relativeSpectrumChartToBase A (relativeSpectrumKernelChart X) ≫
            atlasKernelPair_s X := by
        change (prod.lift _ _ ≫ prod.snd) ≫ _ = _
        erw [prod.lift_snd]
        exact relativeSpectrumChartOverMap_toBase A (relativeSpectrumKernelChart_s X)
      have ht : (relativeSpectrumDescentRelation A).t ≫
          relativeSpectrumChartToBase A (relativeSpectrumAtlasChart X) =
          relativeSpectrumChartToBase A (relativeSpectrumKernelChart X) ≫
            atlasKernelPair_t X := by
        change (prod.lift _ _ ≫ prod.fst) ≫ _ = _
        erw [prod.lift_fst]
        exact relativeSpectrumChartOverMap_toBase A (relativeSpectrumKernelChart_t X)
      erw [Category.assoc, ← hs, ← Category.assoc, c.condition, Category.assoc, ht,
        ← Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The geometric triangle for the actual first projection of a triple cone. -/
theorem relativeSpectrumTripleLift_triangle (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    c.fst.left ≫ (Scheme.relativeSpectrumOver (onChart A (relativeSpectrumKernelChart X))).π =
      (relativeSpectrumTripleBaseLift A c).left ≫ (relativeSpectrumTripleChart₁₂ X).left.left := by
  exact (congrArg (fun f ↦ f.left)
    (pullback.lift_fst (f := atlasKernelPair_s X) (g := atlasKernelPair_t X)
      (c.fst ≫ relativeSpectrumChartToBase A (relativeSpectrumKernelChart X))
      (c.snd ≫ relativeSpectrumChartToBase A (relativeSpectrumKernelChart X)) _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual triple-spectrum lift comes from its affine-glued algebra point. -/
def relativeSpectrumTripleLift (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    c.pt ⟶ relativeSpectrumChartOver A (relativeSpectrumTripleChart X) :=
  Over.homMk
    (relativeSpectrumChartPullbackLift A (relativeSpectrumTripleChart₁₂ X)
      (relativeSpectrumTripleBaseLift A c).left c.fst.left
      (relativeSpectrumTripleLift_triangle A c)) (by
      have h : relativeSpectrumChartPullbackLift A (relativeSpectrumTripleChart₁₂ X)
          (relativeSpectrumTripleBaseLift A c).left c.fst.left
          (relativeSpectrumTripleLift_triangle A c) ≫
          (Scheme.relativeSpectrumOver (onChart A (relativeSpectrumTripleChart X))).π =
          (relativeSpectrumTripleBaseLift A c).left :=
        (relativeSpectrumChartPullbackIsLimit A (relativeSpectrumTripleChart₁₂ X)).fac
        (PullbackCone.mk c.fst.left (relativeSpectrumTripleBaseLift A c).left
          (relativeSpectrumTripleLift_triangle A c)) WalkingCospan.right
      change _ ≫ ((Scheme.relativeSpectrumOver (onChart A (relativeSpectrumTripleChart X))).π ≫
        (relativeSpectrumTripleOver X).hom) = c.pt.hom
      erw [← Category.assoc, h]
      exact Over.w (relativeSpectrumTripleBaseLift A c))

set_option backward.isDefEq.respectTransparency false in
/-- The specified triple lift has the prescribed first projection. -/
theorem relativeSpectrumTripleLift_fst (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    relativeSpectrumTripleLift A c ≫
      relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₁₂ X) = c.fst := by
  apply Over.OverMorphism.ext
  exact (relativeSpectrumChartPullbackIsLimit A (relativeSpectrumTripleChart₁₂ X)).fac
    (PullbackCone.mk c.fst.left (relativeSpectrumTripleBaseLift A c).left
      (relativeSpectrumTripleLift_triangle A c)) WalkingCospan.left

set_option backward.isDefEq.respectTransparency false in
/-- The specified triple lift lies over the lift to the base triple overlap. -/
theorem relativeSpectrumTripleLift_toBase (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    relativeSpectrumTripleLift A c ≫
      relativeSpectrumChartToBase A (relativeSpectrumTripleChart X) =
        relativeSpectrumTripleBaseLift A c := by
  apply Over.OverMorphism.ext
  exact (relativeSpectrumChartPullbackIsLimit A (relativeSpectrumTripleChart₁₂ X)).fac
    (PullbackCone.mk c.fst.left (relativeSpectrumTripleBaseLift A c).left
      (relativeSpectrumTripleLift_triangle A c)) WalkingCospan.right

set_option backward.isDefEq.respectTransparency false in
/-- The specified triple lift has the prescribed second projection. -/
theorem relativeSpectrumTripleLift_snd (A : X.QcAlgebraUnder)
    (c : PullbackCone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) :
    relativeSpectrumTripleLift A c ≫
      relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₂₃ X) = c.snd := by
  apply (relativeSpectrumChartOverMap_isPullback A (relativeSpectrumKernelChart_t X)).hom_ext
  · have ht : (relativeSpectrumDescentRelation A).t =
        relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_t X) :=
      prod.lift_fst _ _
    have hc : relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₁₂ X) ≫
        (relativeSpectrumDescentRelation A).s =
        relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₂₃ X) ≫
          (relativeSpectrumDescentRelation A).t := (relativeSpectrumTripleCone A).condition
    rw [← ht, Category.assoc, ← hc, ← Category.assoc, relativeSpectrumTripleLift_fst,
      c.condition]
  · rw [Category.assoc, relativeSpectrumChartOverMap_toBase A (relativeSpectrumTripleChart₂₃ X),
      ← Category.assoc, relativeSpectrumTripleLift_toBase A c]
    exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The triple spectrum cone is limiting with the specified actual lift operation. -/
def relativeSpectrumTripleConeIsLimit (A : X.QcAlgebraUnder) :
    IsLimit (relativeSpectrumTripleCone A) :=
  PullbackCone.IsLimit.mk (relativeSpectrumTripleCone A).condition (relativeSpectrumTripleLift A)
    (relativeSpectrumTripleLift_fst A) (relativeSpectrumTripleLift_snd A) (by
      intro c m hfst hsnd
      have hb : m ≫ relativeSpectrumChartToBase A (relativeSpectrumTripleChart X) =
          relativeSpectrumTripleBaseLift A c := by
        apply pullback.hom_ext
        · erw [Category.assoc, ← relativeSpectrumChartOverMap_toBase A
            (relativeSpectrumTripleChart₁₂ X), ← Category.assoc, hfst]
          exact (pullback.lift_fst _ _ _).symm
        · erw [Category.assoc, ← relativeSpectrumChartOverMap_toBase A
            (relativeSpectrumTripleChart₂₃ X), ← Category.assoc, hsnd]
          exact (pullback.lift_snd _ _ _).symm
      apply (relativeSpectrumChartOverMap_isPullback A (relativeSpectrumTripleChart₁₂ X)).hom_ext
      · exact hfst.trans (relativeSpectrumTripleLift_fst A c).symm
      · exact hb.trans (relativeSpectrumTripleLift_toBase A c).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The transitive relation has a native pullback cone and a concrete composition arrow. -/
def relativeSpectrumDescentTransitive (A : X.QcAlgebraUnder) :
    TransitiveRelation (relativeSpectrumDescentRelation A).t (relativeSpectrumDescentRelation A).s where
  right_cancellation := (relativeSpectrumDescentReflexive A).right_cancellation
  c := pullback.cone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t
  isLimit := pullback.isLimit (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t
  t := (relativeSpectrumTripleConeIsLimit A).lift
      (pullback.cone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t) ≫
    relativeSpectrumChartOverMap A (relativeSpectrumTripleChart₁₃ X)
  transitivity₁ := by
    have ht : (relativeSpectrumDescentRelation A).t =
        relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_t X) := prod.lift_fst _ _
    conv_lhs => arg 2; rw [ht]
    conv_rhs => arg 2; rw [ht]
    rw [Category.assoc, relativeSpectrumChartOverMap_comp, relativeSpectrumTripleChart₁₃_t,
      ← relativeSpectrumChartOverMap_comp, ← Category.assoc]
    exact congrArg (fun f ↦ f ≫ relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_t X))
      ((relativeSpectrumTripleConeIsLimit A).fac
        (pullback.cone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t)
        WalkingCospan.left)
  transitivity₂ := by
    have hs : (relativeSpectrumDescentRelation A).s =
        relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_s X) := prod.lift_snd _ _
    conv_lhs => arg 2; rw [hs]
    conv_rhs => arg 2; rw [hs]
    rw [Category.assoc, relativeSpectrumChartOverMap_comp, relativeSpectrumTripleChart₁₃_s,
      ← relativeSpectrumChartOverMap_comp, ← Category.assoc]
    exact congrArg (fun f ↦ f ≫ relativeSpectrumChartOverMap A (relativeSpectrumKernelChart_s X))
      ((relativeSpectrumTripleConeIsLimit A).fac
        (pullback.cone (relativeSpectrumDescentRelation A).s (relativeSpectrumDescentRelation A).t)
        WalkingCospan.right)

/-- The equivalence relation structure has its actual reflexive, symmetric and composition data. -/
def relativeSpectrumDescentEquivalence (A : X.QcAlgebraUnder) :
    EquivalenceRelation (relativeSpectrumDescentRelation A).t (relativeSpectrumDescentRelation A).s where
  right_cancellation := (relativeSpectrumDescentReflexive A).right_cancellation
  r := (relativeSpectrumDescentReflexive A).r
  reflexivity₁ := (relativeSpectrumDescentReflexive A).reflexivity₁
  reflexivity₂ := (relativeSpectrumDescentReflexive A).reflexivity₂
  s := (relativeSpectrumDescentSymmetric A).s
  symmetry₁ := (relativeSpectrumDescentSymmetric A).symmetry₁
  symmetry₂ := (relativeSpectrumDescentSymmetric A).symmetry₂
  c := (relativeSpectrumDescentTransitive A).c
  isLimit := (relativeSpectrumDescentTransitive A).isLimit
  t := (relativeSpectrumDescentTransitive A).t
  transitivity₁ := (relativeSpectrumDescentTransitive A).transitivity₁
  transitivity₂ := (relativeSpectrumDescentTransitive A).transitivity₂

/-- The constructed affine descent relation is an étale equivalence relation with genuine operations. -/
instance relativeSpectrumDescentRelation_isEtaleEquivalenceRelation (A : X.QcAlgebraUnder) :
    (relativeSpectrumDescentRelation A).IsEtaleEquivalenceRelation where
  isEquivalenceRelation := (relativeSpectrumDescentEquivalence A).isEquivalenceRelation
  etale_t := relativeSpectrumDescentRelation_etale_t A
  etale_s := relativeSpectrumDescentRelation_etale_s A

end AlgebraicGeometry.AlgebraicSpace
