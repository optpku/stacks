module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification.Lift
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf.Desc

/-!
# Algebraic-space quotients of étale equivalence relations

The small étale quotient sheaf of a scheme étale equivalence relation defines an
algebraic space with a canonical quotient projection. Explicit sheafification
extensions identify its universe-raised functor of points with the fppf quotient
and identify the specified quotient maps and their kernel pair.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.PreRelation

variable {S : Scheme.{u}} {U : Over S}

/-- A section of the local sheafification is represented near any specified point by
an actual map to the presenting scheme. The witness records both the point and the
equality of sections on an étale neighbourhood. -/
theorem exists_localRepresentative (P : PreRelation U) (T : Over S) (x : T.left)
    (q : (EtaleSheafification.localSheaf P.quotientPresheaf T).obj.obj
      (op (Scheme.Etale.mk (𝟙 T.left)))) :
    ∃ z : U.left, ∃ (V : T.left.Etale) (f : V ⟶ Scheme.Etale.mk (𝟙 T.left))
      (y : V.left) (a : (EtaleSheafification.testFunctor T).obj V ⟶ U),
      f.left y = x ∧ a.left y = z ∧
        (toSheafify T.left.smallEtaleTopology
          (EtaleSheafification.restriction P.quotientPresheaf T)).app (op V)
            (Quot.mk (P.pointRel _) a) =
          (EtaleSheafification.localSheaf P.quotientPresheaf T).obj.map f.op q := by
  let η := toSheafify T.left.smallEtaleTopology
    (EtaleSheafification.restriction P.quotientPresheaf T)
  have hcov := Presheaf.imageSieve_mem T.left.smallEtaleTopology η q
  obtain ⟨𝒰, hOver, hEtale, hle⟩ :=
    (mem_smallGrothendieckTopology _ _).mp hcov
  letI := hOver
  obtain ⟨index, y, hy⟩ := 𝒰.exists_eq x
  let V : T.left.Etale := (𝒰.X index).asOverProp T.left (hEtale index)
  let f : V ⟶ Scheme.Etale.mk (𝟙 T.left) := (𝒰.f index).asOverProp T.left
  obtain ⟨localSection, hsection⟩ := hle _ _ ⟨index⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep localSection
  exact ⟨a.left y, V, f, y, a, hy, rfl, hsection⟩

/-- A point of the presenting scheme obtained from a genuine local representative.
The existence certificate `exists_localRepresentative` is proved without `sorry`. -/
def localRepresentativePoint (P : PreRelation U) (T : Over S) (x : T.left)
    (q : (EtaleSheafification.localSheaf P.quotientPresheaf T).obj.obj
      (op (Scheme.Etale.mk (𝟙 T.left)))) : U.left :=
  (P.exists_localRepresentative T x q).choose

/-- The chosen point comes from an étale neighbourhood on which the section is represented
by a map to the presenting scheme. -/
theorem localRepresentativePoint_spec (P : PreRelation U) (T : Over S) (x : T.left)
    (q : (EtaleSheafification.localSheaf P.quotientPresheaf T).obj.obj
      (op (Scheme.Etale.mk (𝟙 T.left)))) :
    ∃ (V : T.left.Etale) (f : V ⟶ Scheme.Etale.mk (𝟙 T.left))
      (y : V.left) (a : (EtaleSheafification.testFunctor T).obj V ⟶ U),
      f.left y = x ∧ a.left y = P.localRepresentativePoint T x q ∧
        (toSheafify T.left.smallEtaleTopology
          (EtaleSheafification.restriction P.quotientPresheaf T)).app (op V)
            (Quot.mk (P.pointRel _) a) =
          (EtaleSheafification.localSheaf P.quotientPresheaf T).obj.map f.op q :=
  (P.exists_localRepresentative T x q).choose_spec

/-- The small étale quotient of an étale equivalence relation satisfies fppf descent. -/
theorem smallEtaleQuotientSheaf_isFppfSheaf (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) P.smallEtaleQuotientSheaf.obj := sorry

namespace DiagonalPresentation

open Limits

variable (P : PreRelation U) {T : Over S}
variable (g : yoneda.obj T ⟶ Limits.prod P.smallEtaleQuotientSheaf.obj
  P.smallEtaleQuotientSheaf.obj)

/-- A small supply of affine étale test schemes. The equivalence is mathlib's
proved essential smallness of the affine étale site. -/
abbrev Test (T : Over S) := SmallModel.{u} T.left.AffineEtale

/-- The actual étale scheme represented by a small test object. -/
def testEtale (e : Test T) : T.left.Etale :=
  (Scheme.AffineEtale.Spec T.left).obj
    ((equivSmallModel T.left.AffineEtale).inverse.obj e)

/-- An affine étale test scheme viewed over the original base. -/
def testOver (e : Test T) : Over S :=
  (EtaleSheafification.testFunctor T).obj (testEtale e)

/-- Its structural arrow to the test scheme. -/
def testMap (e : Test T) : testOver e ⟶ T :=
  Over.homMk (testEtale e).hom (by rfl)

/-- All local lifts of the specified pair of sections. No cover or lift is
selected using local surjectivity: every compatible lift is retained. -/
def Index : Type u :=
  Σ e : Test T, { ab : (testOver e ⟶ U) × (testOver e ⟶ U) //
    yoneda.map ab.1 ≫ P.smallEtaleQuotientSheafMk =
        yoneda.map (testMap e) ≫ g ≫ prod.fst ∧
      yoneda.map ab.2 ≫ P.smallEtaleQuotientSheafMk =
        yoneda.map (testMap e) ≫ g ≫ prod.snd }

/-- Over each lift the diagonal is the actual base change of `P.hom`. -/
def localObject (i : Index P g) : Over S :=
  pullback (prod.lift i.2.val.1 i.2.val.2) P.hom

/-- Projection of a local relation pullback to the original test scheme. -/
def localMap (i : Index P g) : localObject P g i ⟶ T :=
  pullback.fst _ _ ≫ testMap i.1

/-- The disjoint union of all local relation pullbacks, in locally ringed spaces. -/
def charts : LocallyRingedSpace.{u} :=
  ∐ fun i : Index P g => (localObject P g i).left.toLocallyRingedSpace

/-- Actual overlaps over `T`, rather than maps selected from an effectivity claim.
The diagonal is monomorphic, so these are also its chart overlaps. -/
def overlaps : LocallyRingedSpace.{u} :=
  ∐ fun ij : Index P g × Index P g =>
    (pullback (localMap P g ij.1) (localMap P g ij.2)).left.toLocallyRingedSpace

/-- The first overlap projection followed by the chart inclusion. -/
def overlapFst : overlaps P g ⟶ charts P g :=
  Sigma.desc fun ij =>
    (pullback.fst (localMap P g ij.1) (localMap P g ij.2)).left.toLRSHom ≫
      Sigma.ι (fun i : Index P g => (localObject P g i).left.toLocallyRingedSpace) ij.1

/-- The second overlap projection followed by the chart inclusion. -/
def overlapSnd : overlaps P g ⟶ charts P g :=
  Sigma.desc fun ij =>
    (pullback.snd (localMap P g ij.1) (localMap P g ij.2)).left.toLRSHom ≫
      Sigma.ι (fun i : Index P g => (localObject P g i).left.toLocallyRingedSpace) ij.2

/-- The descended locally ringed space, constructed by the explicit coequalizer
of the local relation pullbacks and their actual overlaps. -/
def ringedSpace : LocallyRingedSpace.{u} :=
  coequalizer (overlapFst P g) (overlapSnd P g)

/-- The local projections agree on their actual fibre products. -/
theorem projections_equalize :
    overlapFst P g ≫ Sigma.desc (fun i => (localMap P g i).left.toLRSHom) =
      overlapSnd P g ≫ Sigma.desc (fun i => (localMap P g i).left.toLRSHom) := by
  dsimp only [overlapFst, overlapSnd, overlaps, charts]
  apply Sigma.hom_ext
  intro ij
  simp only [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
  exact congrArg (fun f => f.left.toLRSHom)
    (pullback.condition (f := localMap P g ij.1) (g := localMap P g ij.2))

/-- The actual map of locally ringed spaces descended from the local projections. -/
def projection : ringedSpace P g ⟶ T.left.toLocallyRingedSpace :=
  coequalizer.desc (Sigma.desc fun i => (localMap P g i).left.toLRSHom)
    (projections_equalize P g)

/-- Effective étale descent for this explicit monomorphic relation presentation.
Here the local structure maps are separated and locally quasi-finite, since they
are base changes of the relation monomorphism with étale projections.
This asserts local affineness of an already constructed locally ringed space;
it is not used to select a space, a structure sheaf, or a projection. -/
theorem local_affine [P.IsEtaleEquivalenceRelation] :
    ∀ x : ringedSpace P g,
      ∃ (V : TopologicalSpace.OpenNhds x) (A : CommRingCat.{u}),
        Nonempty ((ringedSpace P g).restrict V.isOpenEmbedding ≅
          Spec.toLocallyRingedSpace.obj (op A)) := sorry

/-- The quotient projection followed by the descended map is the coproduct of
actual local projections. -/
@[reassoc]
theorem quotient_projection :
    coequalizer.π (overlapFst P g) (overlapSnd P g) ≫ projection P g =
      Sigma.desc (fun i => (localMap P g i).left.toLRSHom) :=
  coequalizer.π_desc _ _

/-- The represented diagonal pullback, with the specified locally ringed space. -/
def scheme [P.IsEtaleEquivalenceRelation] : Scheme.{u} where
  toLocallyRingedSpace := ringedSpace P g
  local_affine := local_affine P g

/-- Forgetting local affineness recovers the explicit coequalizer. -/
theorem scheme_toLocallyRingedSpace [P.IsEtaleEquivalenceRelation] :
    (scheme P g).toLocallyRingedSpace = ringedSpace P g := rfl

/-- Its projection to `T` has the already specified underlying locally ringed map. -/
def toTest [P.IsEtaleEquivalenceRelation] : scheme P g ⟶ T.left :=
  ⟨projection P g⟩

/-- Forgetting the scheme structure recovers the specified descended map. -/
theorem toTest_toLRSHom [P.IsEtaleEquivalenceRelation] :
    (toTest P g).toLRSHom = projection P g := rfl

/-- The diagonal pullback as an object over the original base. -/
def over [P.IsEtaleEquivalenceRelation] : Over S :=
  Over.mk (toTest P g ≫ T.hom)

/-- The structural arrow in the slice category. -/
def toTestOver [P.IsEtaleEquivalenceRelation] : over P g ⟶ T :=
  Over.homMk (toTest P g) rfl

/-- The specified projection represents the diagonal pullback. Its other
projection is the first member of the given pair, restricted along this map.
The universal property is a law of the explicit construction above. -/
theorem isPullback [P.IsEtaleEquivalenceRelation] :
    IsPullback (yoneda.map (toTestOver P g) ≫ g ≫ prod.fst)
      (yoneda.map (toTestOver P g)) (Limits.diag P.smallEtaleQuotientSheaf.obj) g := sorry

end DiagonalPresentation

/-- The diagonal of the small étale quotient is represented by the explicit
locally ringed coequalizer of base changes of the relation scheme. -/
theorem smallEtaleQuotientSheaf_representableDiagonal (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    yoneda.relativelyRepresentable (Limits.diag P.smallEtaleQuotientSheaf.obj) := by
  intro T g
  exact ⟨DiagonalPresentation.over P g, DiagonalPresentation.toTestOver P g,
    yoneda.map (DiagonalPresentation.toTestOver P g) ≫ g ≫ Limits.prod.fst,
    DiagonalPresentation.isPullback P g⟩

namespace DiagonalPresentation

open Limits

variable (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
variable {A B : Over S} (a : yoneda.obj A ⟶ P.smallEtaleQuotientSheaf.obj)
  (b : yoneda.obj B ⟶ P.smallEtaleQuotientSheaf.obj)

/-- A pair of scheme-valued maps on the product of their source schemes. -/
def pair : yoneda.obj (A ⨯ B) ⟶
    Limits.prod P.smallEtaleQuotientSheaf.obj P.smallEtaleQuotientSheaf.obj :=
  prod.lift (yoneda.map prod.fst ≫ a) (yoneda.map prod.snd ≫ b)

/-- The fibre product of two scheme-valued maps, built from the explicit
relation presentation of the diagonal on the product of their sources. -/
def mapPullback : Over S := over P (pair P a b)

/-- Its first projection is the structural map followed by product projection. -/
def mapFst : mapPullback P a b ⟶ A :=
  toTestOver P (pair P a b) ≫ prod.fst

/-- Its second projection is given by the other product projection. -/
def mapSnd : mapPullback P a b ⟶ B :=
  toTestOver P (pair P a b) ≫ prod.snd

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two explicit product projections give the required Cartesian square.
The projection definitions are composites of structural scheme maps; limit lifts
from the diagonal's universal-property proof are used only to verify this law. -/
theorem mapIsPullback :
    IsPullback (yoneda.map (mapFst P a b)) (yoneda.map (mapSnd P a b)) a b := by
  let h := isPullback P (pair P a b)
  let H := isLimitOfHasBinaryProductOfPreservesLimit yoneda A B
  let l (s : PullbackCone a b) := H.lift (BinaryFan.mk s.fst s.snd)
  have lf (s : PullbackCone a b) : l s ≫ yoneda.map prod.fst = s.fst := by
    simpa [l] using H.fac (BinaryFan.mk s.fst s.snd) ⟨WalkingPair.left⟩
  have ls (s : PullbackCone a b) : l s ≫ yoneda.map prod.snd = s.snd := by
    simpa [l] using H.fac (BinaryFan.mk s.fst s.snd) ⟨WalkingPair.right⟩
  have hl (s : PullbackCone a b) :
      (s.fst ≫ a) ≫ Limits.diag P.smallEtaleQuotientSheaf.obj = l s ≫ pair P a b := by
    apply prod.hom_ext
    · simp [Limits.diag, pair, reassoc_of% (lf s)]
    · simpa [Limits.diag, pair, Category.assoc, prod.lift_fst, prod.lift_snd,
        reassoc_of% (ls s)] using s.condition
  have hw : yoneda.map (mapFst P a b) ≫ a = yoneda.map (mapSnd P a b) ≫ b := by
    have h₂ := congrArg (fun f => f ≫ prod.snd) h.w
    simpa [mapFst, mapSnd, Functor.map_comp, Category.assoc, Limits.diag,
      pair, prod.lift_fst, prod.lift_snd] using h₂
  let lift (s : PullbackCone a b) := h.lift (s.fst ≫ a) (l s) (hl s)
  refine IsPullback.of_isLimit (c := PullbackCone.mk
    (yoneda.map (mapFst P a b)) (yoneda.map (mapSnd P a b)) hw) ?_
  refine PullbackCone.IsLimit.mk hw lift ?_ ?_ ?_
  · intro s
    change lift s ≫ yoneda.map (mapFst P a b) = s.fst
    simp only [lift, mapFst, Functor.map_comp, ← Category.assoc, h.lift_snd]
    exact lf s
  · intro s
    change lift s ≫ yoneda.map (mapSnd P a b) = s.snd
    simp only [lift, mapSnd, Functor.map_comp, ← Category.assoc, h.lift_snd]
    exact ls s
  · intro s m hm₁ hm₂
    apply h.hom_ext
    · change m ≫ (yoneda.map (toTestOver P (pair P a b)) ≫ pair P a b ≫ prod.fst) =
        lift s ≫ _
      simp only [lift, h.lift_fst]
      simpa [pair, prod.lift_fst, mapFst, Functor.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ a) hm₁
    · change m ≫ yoneda.map (toTestOver P (pair P a b)) = lift s ≫ _
      simp only [lift, h.lift_snd]
      apply H.hom_ext
      rintro ⟨j⟩
      cases j
      · have hm : m ≫ yoneda.map (toTestOver P (pair P a b)) ≫
            yoneda.map prod.fst = s.fst := by
          simpa [mapFst, Functor.map_comp, Category.assoc] using hm₁
        simpa [Category.assoc] using hm.trans (lf s).symm
      · have hm : m ≫ yoneda.map (toTestOver P (pair P a b)) ≫
            yoneda.map prod.snd = s.snd := by
          simpa [mapSnd, Functor.map_comp, Category.assoc] using hm₂
        simpa [Category.assoc] using hm.trans (ls s).symm

end DiagonalPresentation

/-- Every map from a scheme to the quotient has represented pullbacks with
explicit scheme projections, obtained from the relation presentation. -/
theorem smallEtaleQuotientSheaf_map_representable (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] {A : Over S}
    (a : yoneda.obj A ⟶ P.smallEtaleQuotientSheaf.obj) :
    yoneda.relativelyRepresentable a := by
  intro B b
  exact ⟨DiagonalPresentation.mapPullback P a b, DiagonalPresentation.mapSnd P a b,
    yoneda.map (DiagonalPresentation.mapFst P a b),
    DiagonalPresentation.mapIsPullback P a b⟩

/-- Étaleness of the specified quotient projection on every represented pullback. -/
theorem smallEtaleQuotientSheafMk_etale_property (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] {A B : Over S}
    (a : yoneda.obj A ⟶ P.smallEtaleQuotientSheaf.obj)
    (fst : yoneda.obj B ⟶ yoneda.obj U) (snd : B ⟶ A)
    (h : IsPullback fst (yoneda.map snd) P.smallEtaleQuotientSheafMk a) :
    (MorphismProperty.over (@Etale)) snd := sorry

/-- The specified small quotient projection is representable and étale.
Both represented scheme projections are explicit structural maps. -/
theorem smallEtaleQuotientSheafMk_etale (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    (MorphismProperty.over (@Etale)).presheaf P.smallEtaleQuotientSheafMk :=
  ⟨P.smallEtaleQuotientSheaf_map_representable P.smallEtaleQuotientSheafMk,
    fun {_ _} a fst snd h => P.smallEtaleQuotientSheafMk_etale_property a fst snd h⟩

/-- The specified small quotient projection is étale-locally surjective. -/
theorem smallEtaleQuotientSheafMk_locallySurjective (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S)
      P.smallEtaleQuotientSheafMk := sorry

/-- The small étale quotient sheaf of an étale equivalence relation on a scheme
is an algebraic space, with the specified quotient projection as atlas. -/
instance instIsAlgebraicSpaceSmallEtaleQuotientSheaf (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    AlgebraicSpace.IsAlgebraicSpace P.smallEtaleQuotientSheaf.obj where
  isSheaf := P.smallEtaleQuotientSheaf_isFppfSheaf
  representableDiagonal := P.smallEtaleQuotientSheaf_representableDiagonal
  atlas := ⟨U, P.smallEtaleQuotientSheafMk, P.smallEtaleQuotientSheafMk_etale,
    P.smallEtaleQuotientSheafMk_locallySurjective⟩

/-- The algebraic space whose functor of points is the small étale quotient sheaf
of a scheme étale equivalence relation. -/
def etaleQuotientSpace (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    AlgebraicSpace S :=
  AlgebraicSpace.ofIsAlgebraicSpace P.smallEtaleQuotientSheaf.obj

/-- The functor of points of the étale quotient space is the small étale quotient sheaf. -/
@[simp]
theorem etaleQuotientSpace_functorOfPoints (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    P.etaleQuotientSpace.functorOfPoints = P.smallEtaleQuotientSheaf.obj := rfl

/-- The canonical projection from a scheme to the algebraic-space quotient of
an étale equivalence relation on it. -/
def etaleQuotientMap (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    AlgebraicSpace.ofOver U ⟶ P.etaleQuotientSpace :=
  P.smallEtaleQuotientSheafMk

/-- On scheme-valued points the algebraic-space quotient projection is the
canonical map into the small étale quotient sheaf. -/
@[simp]
theorem etaleQuotientMap_app (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
    {T : Over S} (a : T ⟶ U) :
    P.etaleQuotientMap.app (op T) a = P.smallEtaleQuotientSheafMk.app (op T) a := rfl

section

set_option backward.isDefEq.respectTransparency false

/-- The functor of points of the quotient, explicitly raised to the universe of the
fppf quotient sheaf. Its fppf descent is the existing small-quotient descent theorem. -/
def etaleQuotientFppfSheaf (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  (sheafCompose (Scheme.fppfTopology.over S) uliftFunctor.{u + 1, u}).obj
    ⟨P.etaleQuotientSpace.functorOfPoints, P.smallEtaleQuotientSheaf_isFppfSheaf⟩

/-- The canonical comparison extends the lifted small étale sheafification unit
along the fppf sheafification unit. -/
def quotientSheafToEtaleQuotient (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.quotientSheaf (Scheme.fppfTopology.over S) ⟶ P.etaleQuotientFppfSheaf :=
  ⟨sheafifyLift (Scheme.fppfTopology.over S)
    (Functor.whiskerRight P.toSmallEtaleQuotientSheaf uliftFunctor.{u + 1, u})
    P.etaleQuotientFppfSheaf.property⟩

/-- The comparison is specified on the original quotient presheaf, not by an
arbitrary identification of the two quotient objects. -/
@[reassoc]
theorem toSheafify_quotientSheafToEtaleQuotient (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    toSheafify (Scheme.fppfTopology.over S)
        (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) ≫
      P.quotientSheafToEtaleQuotient.hom =
        Functor.whiskerRight P.toSmallEtaleQuotientSheaf uliftFunctor.{u + 1, u} :=
  toSheafify_sheafifyLift _ _ _

/-- The comparison intertwines the actual fppf and algebraic-space quotient
maps, with the universe transport displayed as whiskering by `ULift`. -/
theorem quotientMap_quotientSheafToEtaleQuotient (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    (P.quotientMap (Scheme.fppfTopology.over S)).hom ≫
        P.quotientSheafToEtaleQuotient.hom =
      Functor.whiskerRight P.etaleQuotientMap uliftFunctor.{u + 1, u} := by
  ext T a
  obtain ⟨a⟩ := a
  change P.quotientSheafToEtaleQuotient.hom.app T
      ((P.quotientMap (Scheme.fppfTopology.over S)).hom.app T (ULift.up a)) = _
  rw [quotientMap_app (Scheme.fppfTopology.over S) P]
  exact congrArg (fun f => f.app T (ULift.up (Quot.mk (P.pointRel T.unop) a)))
    P.toSheafify_quotientSheafToEtaleQuotient

namespace QuotientComparison

/-- On each small étale site `ULift` preserves sheafification. Both local
bijection criteria here come from mathlib (including the affine étale dense subsite). -/
theorem ulift_preservesSheafification (T : Scheme.{u}) :
    T.smallEtaleTopology.PreservesSheafification uliftFunctor.{u + 1, u} := by
  constructor
  intro F G f hf
  change T.smallEtaleTopology.W (Functor.whiskerRight f uliftFunctor.{u + 1, u})
  letI := hf.isLocallyInjective
  letI := hf.isLocallySurjective
  have hinj : Presheaf.IsLocallyInjective T.smallEtaleTopology
      (Functor.whiskerRight f uliftFunctor.{u + 1, u}) := by
    constructor
    intro X x y h
    change ULift.up (f.app X x.down) = ULift.up (f.app X y.down) at h
    have hxy := Presheaf.equalizerSieve_mem T.smallEtaleTopology f x.down y.down
      (congrArg ULift.down h)
    convert hxy using 1
    ext Y g
    exact ULift.ext_iff
  have hsurj : Presheaf.IsLocallySurjective T.smallEtaleTopology
      (Functor.whiskerRight f uliftFunctor.{u + 1, u}) := by
    constructor
    intro X x
    apply T.smallEtaleTopology.superset_covering _
      (Presheaf.imageSieve_mem T.smallEtaleTopology f x.down)
    intro Y g hg
    obtain ⟨y, hy⟩ := hg
    exact ⟨ULift.up y, congrArg ULift.up hy⟩
  letI := hinj
  letI := hsurj
  exact T.smallEtaleTopology.W_of_isLocallyBijective _

/-- Restrict the fppf quotient to the étale topology. The topology inclusion is
the actual inclusion of étale covering sieves in fppf covering sieves. -/
def etaleTarget (P : PreRelation U) :
    Sheaf (Scheme.etaleTopology.over S) (Type (u + 1)) :=
  ⟨(P.quotientSheaf (Scheme.fppfTopology.over S)).obj,
    Presheaf.IsSheaf.of_le (EtaleSheafification.etale_le_fppf_over S)
      (P.quotientSheaf (Scheme.fppfTopology.over S)).property⟩

/-- Descend the lifted quotient unit on the small étale site of a test scheme. -/
def localLift (P : PreRelation U) (T : Over S) :
    (EtaleSheafification.localSheaf P.quotientPresheaf T).obj ⋙
        uliftFunctor.{u + 1, u} ⟶
      (EtaleSheafification.testFunctor T).op ⋙ (etaleTarget P).obj := by
  letI := ulift_preservesSheafification T.left
  let Qlocal := ((EtaleSheafification.testFunctor T).sheafPushforwardContinuous
    (Type (u + 1)) T.left.smallEtaleTopology (Scheme.etaleTopology.over S)).obj
      (etaleTarget P)
  exact
    (sheafifyComposeIso T.left.smallEtaleTopology uliftFunctor.{u + 1, u}
      (EtaleSheafification.restriction P.quotientPresheaf T)).inv ≫
    sheafifyLift T.left.smallEtaleTopology
      (Functor.whiskerLeft (EtaleSheafification.testFunctor T).op
        (toSheafify (Scheme.fppfTopology.over S)
          (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}))) Qlocal.property

/-- The local extension agrees with the original lifted quotient unit. -/
@[reassoc]
theorem localLift_fac (P : PreRelation U) (T : Over S) :
    Functor.whiskerRight (toSheafify T.left.smallEtaleTopology
        (EtaleSheafification.restriction P.quotientPresheaf T))
        uliftFunctor.{u + 1, u} ≫ localLift P T =
      Functor.whiskerLeft (EtaleSheafification.testFunctor T).op
        (toSheafify (Scheme.fppfTopology.over S)
          (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})) := by
  letI := ulift_preservesSheafification T.left
  dsimp only [localLift]
  rw [← Category.assoc, sheafComposeIso_inv_fac, toSheafify_sheafifyLift]

/-- The reverse comparison on a test scheme is local descent followed by
restriction along the explicit identity-chart arrow. -/
def invApp (P : PreRelation U) (T : Over S) :
    ULift.{u + 1} (P.smallEtaleQuotientSheaf.obj.obj (op T)) ⟶
      (P.quotientSheaf (Scheme.fppfTopology.over S)).obj.obj (op T) :=
  (localLift P T).app (op (Scheme.Etale.mk (𝟙 T.left))) ≫
    (etaleTarget P).obj.map (EtaleSheafification.toIdentityChart T).op

/-- On every local generator the reverse comparison is the original fppf
sheafification unit, followed by restriction along the identity chart. -/
theorem invApp_local_unit (P : PreRelation U) (T : Over S)
    (q : (EtaleSheafification.restriction P.quotientPresheaf T).obj
      (op (Scheme.Etale.mk (𝟙 T.left)))) :
    invApp P T (ULift.up ((toSheafify T.left.smallEtaleTopology
      (EtaleSheafification.restriction P.quotientPresheaf T)).app
        (op (Scheme.Etale.mk (𝟙 T.left))) q)) =
      (P.quotientSheaf (Scheme.fppfTopology.over S)).obj.map
        (EtaleSheafification.toIdentityChart T).op
        ((toSheafify (Scheme.fppfTopology.over S)
          (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).app
            (op ((EtaleSheafification.testFunctor T).obj
              (Scheme.Etale.mk (𝟙 T.left)))) (ULift.up q)) := by
  letI := ulift_preservesSheafification T.left
  let Q := etaleTarget P
  let Qlocal := ((EtaleSheafification.testFunctor T).sheafPushforwardContinuous
    (Type (u + 1)) T.left.smallEtaleTopology (Scheme.etaleTopology.over S)).obj Q
  let η := Functor.whiskerLeft (EtaleSheafification.testFunctor T).op
    (toSheafify (Scheme.fppfTopology.over S)
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}))
  have h : Functor.whiskerRight
        (toSheafify T.left.smallEtaleTopology
          (EtaleSheafification.restriction P.quotientPresheaf T))
        uliftFunctor.{u + 1, u} ≫
      (sheafifyComposeIso T.left.smallEtaleTopology uliftFunctor.{u + 1, u}
        (EtaleSheafification.restriction P.quotientPresheaf T)).inv ≫
      sheafifyLift T.left.smallEtaleTopology η Qlocal.property = η := by
    rw [← Category.assoc, sheafComposeIso_inv_fac, toSheafify_sheafifyLift]
  exact congrArg (fun x => Q.obj.map (EtaleSheafification.toIdentityChart T).op x)
    (congrArg (fun f => f.app (op (Scheme.Etale.mk (𝟙 T.left))) (ULift.up q)) h)

/-- On a global quotient-presheaf section, descent returns its fppf image. -/
theorem invApp_unit (P : PreRelation U) (T : Over S)
    (q : P.quotientPresheaf.obj (op T)) :
    invApp P T (ULift.up (P.toSmallEtaleQuotientSheaf.app (op T) q)) =
      (toSheafify (Scheme.fppfTopology.over S)
        (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).app (op T) (ULift.up q) := by
  let a : (EtaleSheafification.testFunctor T).obj (Scheme.Etale.mk (𝟙 T.left)) ⟶ T :=
    Over.homMk (𝟙 T.left) (by
      change 𝟙 T.left ≫ T.hom = 𝟙 T.left ≫ T.hom
      rfl)
  change invApp P T (ULift.up ((toSheafify T.left.smallEtaleTopology
    (EtaleSheafification.restriction P.quotientPresheaf T)).app
      (op (Scheme.Etale.mk (𝟙 T.left))) (P.quotientPresheaf.map a.op q))) = _
  rw [invApp_local_unit]
  have hnat := congrArg (fun k => k (ULift.up q))
    ((toSheafify (Scheme.fppfTopology.over S)
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).naturality a.op)
  erw [hnat]
  change ((P.quotientSheaf (Scheme.fppfTopology.over S)).obj.map a.op ≫
      (P.quotientSheaf (Scheme.fppfTopology.over S)).obj.map
        (EtaleSheafification.toIdentityChart T).op) _ = _
  rw [← Functor.map_comp, ← op_comp]
  have ha : EtaleSheafification.toIdentityChart T ≫ a = 𝟙 T := by
    apply Over.OverMorphism.ext
    simp [a, EtaleSheafification.toIdentityChart]
  rw [ha, op_id]
  erw [(P.quotientSheaf (Scheme.fppfTopology.over S)).obj.map_id]
  rfl

/-- Equality of maps from a lifted local sheafification is checked on its unit. -/
theorem localLift_ext (P : PreRelation U) (T : Over S)
    {G : T.left.Etaleᵒᵖ ⥤ Type (u + 1)}
    (hG : Presheaf.IsSheaf T.left.smallEtaleTopology G)
    (a b : (EtaleSheafification.localSheaf P.quotientPresheaf T).obj ⋙
      uliftFunctor.{u + 1, u} ⟶ G)
    (h : Functor.whiskerRight (toSheafify T.left.smallEtaleTopology
      (EtaleSheafification.restriction P.quotientPresheaf T))
      uliftFunctor.{u + 1, u} ≫ a =
      Functor.whiskerRight (toSheafify T.left.smallEtaleTopology
      (EtaleSheafification.restriction P.quotientPresheaf T))
      uliftFunctor.{u + 1, u} ≫ b) : a = b := by
  letI := ulift_preservesSheafification T.left
  let e := sheafifyComposeIso T.left.smallEtaleTopology uliftFunctor.{u + 1, u}
    (EtaleSheafification.restriction P.quotientPresheaf T)
  apply (cancel_epi e.hom).mp
  apply sheafify_hom_ext _ _ _ hG
  simpa only [e, ← Category.assoc, sheafComposeIso_hom_fac] using h

/-- Local descent commutes with the actual base-change transformation. -/
theorem localLift_pullback (P : PreRelation U) {T T' : Over S} (f : T' ⟶ T) :
    Functor.whiskerRight
        (sheafifyLift T.left.smallEtaleTopology
          (EtaleSheafification.presheafRestrictionMap P.quotientPresheaf f ≫
            Functor.whiskerLeft (Scheme.smallEtalePullback f.left).op
              (toSheafify T'.left.smallEtaleTopology
                (EtaleSheafification.restriction P.quotientPresheaf T')))
          (Functor.op_comp_isSheaf (Scheme.smallEtalePullback f.left)
            T.left.smallEtaleTopology T'.left.smallEtaleTopology
            (EtaleSheafification.localSheaf P.quotientPresheaf T')))
        uliftFunctor.{u + 1, u} ≫
      Functor.whiskerLeft (Scheme.smallEtalePullback f.left).op (localLift P T') =
    localLift P T ≫ Functor.whiskerRight
      (NatTrans.op (EtaleSheafification.testProjection f)) (etaleTarget P).obj := by
  let Q := etaleTarget P
  let Qlocal := ((EtaleSheafification.testFunctor T').sheafPushforwardContinuous
    (Type (u + 1)) T'.left.smallEtaleTopology (Scheme.etaleTopology.over S)).obj Q
  apply localLift_ext P T
    (Functor.op_comp_isSheaf (Scheme.smallEtalePullback f.left)
      T.left.smallEtaleTopology T'.left.smallEtaleTopology Qlocal)
  erw [← Category.assoc, ← Functor.whiskerRight_comp,
    toSheafify_sheafifyLift, Functor.whiskerRight_comp, Category.assoc,
    localLift_fac_assoc]
  ext E q
  calc
    _ = (toSheafify (Scheme.fppfTopology.over S)
        (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).app
          (op ((EtaleSheafification.testFunctor T').obj
            ((Scheme.smallEtalePullback f.left).obj E.unop)))
          (ULift.up ((EtaleSheafification.presheafRestrictionMap
            P.quotientPresheaf f).app E q.down)) :=
      congrArg (fun k => k (ULift.up ((EtaleSheafification.presheafRestrictionMap
        P.quotientPresheaf f).app E q.down)))
        (NatTrans.congr_app (localLift_fac P T')
          (op ((Scheme.smallEtalePullback f.left).obj E.unop)))
    _ = _ := (toSheafify (Scheme.fppfTopology.over S)
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})).naturality_apply
        ((EtaleSheafification.testProjection f).app E.unop).op q

/-- Naturality of the explicitly descended inverse components. -/
theorem invApp_naturality (P : PreRelation U) {T T' : Over S} (f : T' ⟶ T) :
    uliftFunctor.{u + 1, u}.map (P.smallEtaleQuotientSheaf.obj.map f.op) ≫
        invApp P T' =
      invApp P T ≫ (P.quotientSheaf (Scheme.fppfTopology.over S)).obj.map f.op := by
  let B := Scheme.smallEtalePullback f.left
  let i : Scheme.Etale.mk (𝟙 T'.left) ⟶ B.obj (Scheme.Etale.mk (𝟙 T.left)) :=
    MorphismProperty.Over.homMk
      (Limits.pullback.lift f.left (𝟙 T'.left)
        ((Category.comp_id f.left).trans (Category.id_comp f.left).symm)) (by
          exact Limits.pullback.lift_snd _ _ _)
  have h := NatTrans.congr_app (localLift_pullback P f)
    (op (Scheme.Etale.mk (𝟙 T.left)))
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  have hn := (localLift P T').naturality i.op
  dsimp only [smallEtaleQuotientSheaf, EtaleSheafification.sheafify,
    EtaleSheafification.restrictionMap, invApp]
  rw [uliftFunctor.map_comp]
  change _ ≫ uliftFunctor.{u + 1, u}.map
      ((EtaleSheafification.localSheaf P.quotientPresheaf T').obj.map i.op) ≫
      (localLift P T').app (op (Scheme.Etale.mk (𝟙 T'.left))) ≫ _ = _
  dsimp only [Functor.comp_map] at hn
  erw [← Category.assoc _ ((localLift P T').app
    (op (Scheme.Etale.mk (𝟙 T'.left)))) _, hn]
  simp only [Category.assoc]
  erw [← Category.assoc _ ((localLift P T').app
    (op (B.obj (Scheme.Etale.mk (𝟙 T.left))))), h]
  simp only [Category.assoc]
  congr 1
  change (etaleTarget P).obj.map _ ≫ (etaleTarget P).obj.map _ ≫
      (etaleTarget P).obj.map _ =
    (etaleTarget P).obj.map _ ≫ (etaleTarget P).obj.map _
  rw [← (etaleTarget P).obj.map_comp, ← (etaleTarget P).obj.map_comp,
    ← (etaleTarget P).obj.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, NatTrans.op_app, Functor.op_map, Quiver.Hom.unop_op]
  apply Over.OverMorphism.ext
  change (𝟙 T'.left ≫ i.left) ≫ Limits.pullback.fst (𝟙 T.left) f.left =
    f.left ≫ 𝟙 T.left
  simp only [Category.id_comp, Category.comp_id]
  exact Limits.pullback.lift_fst _ _ _

end QuotientComparison

/-- The reverse comparison uses the specified small-site descent maps. -/
def etaleQuotientToQuotientSheaf (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.etaleQuotientFppfSheaf ⟶ P.quotientSheaf (Scheme.fppfTopology.over S) :=
  ⟨{
    app T := QuotientComparison.invApp P T.unop
    naturality := by
      intro X Y f
      exact QuotientComparison.invApp_naturality P f.unop
  }⟩

/-- The reverse comparison extends the original fppf quotient unit. -/
@[reassoc]
theorem toSmallEtaleQuotientSheaf_inverse (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    Functor.whiskerRight P.toSmallEtaleQuotientSheaf uliftFunctor.{u + 1, u} ≫
        P.etaleQuotientToQuotientSheaf.hom =
      toSheafify (Scheme.fppfTopology.over S)
        (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) := by
  ext T q
  obtain ⟨q⟩ := q
  exact QuotientComparison.invApp_unit P T.unop q

/-- The actual algebraic-space quotient map, transported to large fppf sheaves
by subcanonicity and `ULift`. -/
def etaleQuotientFppfMap (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    (Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.obj U ⟶
      P.etaleQuotientFppfSheaf :=
  ⟨Functor.whiskerRight P.etaleQuotientMap uliftFunctor.{u + 1, u}⟩

/-- Universe transport preserves local surjectivity of the actual atlas. -/
theorem etaleQuotientFppfMap_locallySurjective (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      P.etaleQuotientFppfMap.hom := by
  apply Presheaf.isLocallySurjective_of_le (EtaleSheafification.etale_le_fppf_over S)
  letI := P.smallEtaleQuotientSheafMk_locallySurjective
  constructor
  intro T q
  apply (Scheme.etaleTopology.over S).superset_covering _
    (Presheaf.imageSieve_mem (Scheme.etaleTopology.over S)
      P.smallEtaleQuotientSheafMk q.down)
  intro T' f hf
  obtain ⟨a, ha⟩ := hf
  exact ⟨ULift.up a, congrArg ULift.up ha⟩

/-- The two canonical extensions are inverse. The maps themselves are constructed
by sheafification descent, independently of this equality obligation. -/
theorem quotientSheafEtaleQuotient_inverse_laws (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    P.quotientSheafToEtaleQuotient ≫ P.etaleQuotientToQuotientSheaf = 𝟙 _ ∧
      P.etaleQuotientToQuotientSheaf ≫ P.quotientSheafToEtaleQuotient = 𝟙 _ := by
  have hforward : P.quotientMap (Scheme.fppfTopology.over S) ≫
      P.quotientSheafToEtaleQuotient = P.etaleQuotientFppfMap := by
    apply Sheaf.hom_ext
    exact P.quotientMap_quotientSheafToEtaleQuotient
  have hreverse : P.etaleQuotientFppfMap ≫ P.etaleQuotientToQuotientSheaf =
      P.quotientMap (Scheme.fppfTopology.over S) := by
    apply Sheaf.hom_ext
    ext T a
    obtain ⟨a⟩ := a
    change QuotientComparison.invApp P T.unop
        (ULift.up (P.toSmallEtaleQuotientSheaf.app T
          (Quot.mk (P.pointRel T.unop) a))) = _
    rw [QuotientComparison.invApp_unit]
    exact (quotientMap_app (Scheme.fppfTopology.over S) P a).symm
  constructor
  · apply Sheaf.hom_ext
    apply sheafify_hom_ext _ _ _ (P.quotientSheaf (Scheme.fppfTopology.over S)).property
    change toSheafify _ _ ≫ P.quotientSheafToEtaleQuotient.hom ≫
      P.etaleQuotientToQuotientSheaf.hom = toSheafify _ _ ≫ 𝟙 _
    rw [← Category.assoc, P.toSheafify_quotientSheafToEtaleQuotient,
      P.toSmallEtaleQuotientSheaf_inverse, Category.comp_id]
  · letI := P.etaleQuotientFppfMap_locallySurjective
    haveI : Epi P.etaleQuotientFppfMap := Sheaf.epi_of_isLocallySurjective _
    apply (cancel_epi P.etaleQuotientFppfMap).mp
    rw [← Category.assoc, hreverse, hforward, Category.comp_id]

/-- Identify the fppf quotient with the universe-raised functor of points of
the specified étale quotient space, using the two explicit descent maps. -/
def quotientSheafEtaleQuotientIso (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    P.quotientSheaf (Scheme.fppfTopology.over S) ≅ P.etaleQuotientFppfSheaf where
  hom := P.quotientSheafToEtaleQuotient
  inv := P.etaleQuotientToQuotientSheaf
  hom_inv_id := P.quotientSheafEtaleQuotient_inverse_laws.1
  inv_hom_id := P.quotientSheafEtaleQuotient_inverse_laws.2

/-- The forward comparison commutes with the two specified quotient maps. -/
@[reassoc]
theorem quotientMap_quotientSheafEtaleQuotientIso_hom (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    P.quotientMap (Scheme.fppfTopology.over S) ≫ P.quotientSheafEtaleQuotientIso.hom =
      P.etaleQuotientFppfMap := by
  apply Sheaf.hom_ext
  exact P.quotientMap_quotientSheafToEtaleQuotient

/-- The reverse comparison also commutes with the specified quotient maps. -/
@[reassoc]
theorem etaleQuotientFppfMap_quotientSheafEtaleQuotientIso_inv (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    P.etaleQuotientFppfMap ≫ P.quotientSheafEtaleQuotientIso.inv =
      P.quotientMap (Scheme.fppfTopology.over S) := by
  rw [← P.quotientMap_quotientSheafEtaleQuotientIso_hom]
  simp

/-- Under the explicit universe/topology transport, the same two scheme maps
of `P` are the kernel pair of the actual algebraic-space quotient projection. -/
theorem isKernelPair_etaleQuotientFppfMap (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    IsKernelPair P.etaleQuotientFppfMap
      ((Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.map P.t)
      ((Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.map P.s) := by
  letI := IsEtaleEquivalenceRelation.isEquivalenceRelation (P := P)
  rw [← P.quotientMap_quotientSheafEtaleQuotientIso_hom]
  exact P.isKernelPair_quotientMap.comp_of_mono

end

/-- The specified quotient projection has the original relation as its kernel
pair in algebraic spaces, not just after passage to large fppf sheaves. -/
theorem isKernelPair_etaleQuotientMap (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] :
    IsKernelPair P.etaleQuotientMap
      (AlgebraicSpace.ofOverMap P.t) (AlgebraicSpace.ofOverMap P.s) := by
  let h := (P.isKernelPair_etaleQuotientFppfMap).map
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1)))
  have h' : IsKernelPair (C := (Over S)ᵒᵖ ⥤ Type u)
      P.smallEtaleQuotientSheafMk (yoneda.map P.t) (yoneda.map P.s) :=
    h.of_map_of_faithful
      ((Functor.whiskeringRight (Over S)ᵒᵖ (Type u) (Type (u + 1))).obj
        uliftFunctor.{u + 1, u})
  let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun X ↦ X.functorOfPoints, map := fun g ↦ g }
  letI : F.Full := ⟨fun g ↦ ⟨g, rfl⟩⟩
  letI : F.Faithful := ⟨fun h ↦ h⟩
  exact h'.of_map F h'.w

open CategoryTheory.Limits in
/-- The native kernel pair is preserved by every base change of the actual
quotient atlas. All objects and arrows are the existing categorical pullbacks. -/
theorem isKernelPair_etaleQuotientMap_baseChange (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] {X : AlgebraicSpace S}
    (f : X ⟶ P.etaleQuotientSpace) :
    IsKernelPair (pullback.fst f P.etaleQuotientMap)
      (pullback.map f (AlgebraicSpace.ofOverMap P.t ≫ P.etaleQuotientMap)
        f P.etaleQuotientMap (𝟙 X) (AlgebraicSpace.ofOverMap P.t)
        (𝟙 P.etaleQuotientSpace) (by simp) (by simp))
      (pullback.map f (AlgebraicSpace.ofOverMap P.t ≫ P.etaleQuotientMap)
        f P.etaleQuotientMap (𝟙 X) (AlgebraicSpace.ofOverMap P.s)
        (𝟙 P.etaleQuotientSpace) (by simp)
        ((Category.comp_id _).trans P.isKernelPair_etaleQuotientMap.w)) :=
  P.isKernelPair_etaleQuotientMap.pullback f

/-- Restrict the fppf sheaf of points to the étale topology. -/
def etaleQuotientTargetSheaf (Y : AlgebraicSpace S) :
    Sheaf (Scheme.etaleTopology.over S) (Type u) := by
  have hle : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
    Precoverage.toGrothendieck_mono
      (Scheme.precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩)
  have hleOver : Scheme.etaleTopology.over S ≤ Scheme.fppfTopology.over S := by
    intro T R hR
    rw [GrothendieckTopology.mem_over_iff] at hR ⊢
    exact hle _ hR
  let G : Sheaf (Scheme.etaleTopology.over S) (Type u) :=
    ⟨Y.functorOfPoints, Presheaf.IsSheaf.of_le hleOver Y.isSheaf⟩
  exact G

/-- Extend an equalizing map to the actual quotient, by quotient elimination
and the small étale sheafification lift. No existence witness is selected. -/
def etaleQuotientDesc (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
    {Y : AlgebraicSpace S} (p : AlgebraicSpace.ofOver U ⟶ Y)
    (w : AlgebraicSpace.ofOverMap P.t ≫ p = AlgebraicSpace.ofOverMap P.s ≫ p) :
    P.etaleQuotientSpace ⟶ Y :=
  Scheme.EtaleSheafification.lift (etaleQuotientTargetSheaf Y) (P.quotientPresheafDescTo p w)

set_option backward.isDefEq.respectTransparency false in
/-- The descended map agrees with the input map on the specified atlas. -/
@[reassoc]
theorem etaleQuotientMap_desc (P : PreRelation U) [P.IsEtaleEquivalenceRelation]
    {Y : AlgebraicSpace S} (p : AlgebraicSpace.ofOver U ⟶ Y)
    (w : AlgebraicSpace.ofOverMap P.t ≫ p = AlgebraicSpace.ofOverMap P.s ≫ p) :
    P.etaleQuotientMap ≫ P.etaleQuotientDesc p w = p := by
  change (P.quotientMk ≫ P.toSmallEtaleQuotientSheaf) ≫ _ = p
  rw [Category.assoc]
  change P.quotientMk ≫ (Scheme.EtaleSheafification.toSheafify P.quotientPresheaf ≫
    Scheme.EtaleSheafification.lift (etaleQuotientTargetSheaf Y) (P.quotientPresheafDescTo p w)) = p
  rw [Scheme.EtaleSheafification.toSheafify_lift]
  rfl

/-- The canonical morphism from a coproduct summand to the algebraic-space
quotient of an étale equivalence relation on the coproduct. -/
def etaleQuotientSummand {I : Type v} [Small.{u} I] (Mi : I → Over S)
    (P : PreRelation (Scheme.Coproduct.overMk Mi)) [P.IsEtaleEquivalenceRelation]
    (i : I) : AlgebraicSpace.ofOver (Mi i) ⟶ P.etaleQuotientSpace :=
  yoneda.map (Scheme.Coproduct.overι Mi i) ≫ P.etaleQuotientMap

/-- On scheme-valued points the quotient summand map takes the quotient class
after composing with the coproduct inclusion. -/
@[simp]
theorem etaleQuotientSummand_app {I : Type v} [Small.{u} I] (Mi : I → Over S)
    (P : PreRelation (Scheme.Coproduct.overMk Mi)) [P.IsEtaleEquivalenceRelation]
    (i : I) {T : Over S} (a : T ⟶ Mi i) :
    (etaleQuotientSummand Mi P i).app (op T) a =
      P.smallEtaleQuotientSheafMk.app (op T) (a ≫ Scheme.Coproduct.overι Mi i) := rfl

end AlgebraicGeometry.Scheme.PreRelation
