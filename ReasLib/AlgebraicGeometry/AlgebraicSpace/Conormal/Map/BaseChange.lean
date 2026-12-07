module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.BaseChange

/-!
# Base change for total conormal algebras of immersions of algebraic spaces

The canonical comparison `f^* C_{Z'/X',*} ⟶ C_{Z/X,*}` associated to a cartesian
square of immersions of algebraic spaces is locally surjective, and is an
isomorphism when the ambient morphism is flat.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra

variable {S : Scheme.{u}}
variable {Z X Z' X' : AlgebraicSpace S}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
variable [IsImmersion i] [IsImmersion i']

/-- The canonical comparison `f^* C_{Z'/X',*} ⟶ C_{Z/X,*}` of a cartesian square of
immersions of algebraic spaces is locally surjective as a map of étale sheaves of
commutative rings. -/
instance map_isLocallySurjective_of_isPullback (sq : IsPullback f i i' g) :
    Sheaf.IsLocallySurjective (map sq.toCommSq).hom.right :=
  sorry

/-- Every homogeneous piece of the canonical conormal-algebra comparison of a cartesian
square of immersions of algebraic spaces is an epimorphism. -/
instance mapPiece_epi_of_isPullback (sq : IsPullback f i i' g) (n : ℕ) :
    Epi (mapPiece sq.toCommSq n) :=
  sorry

/-- If the ambient morphism `g` is flat, the canonical comparison of total conormal
algebras associated to a cartesian square of immersions of algebraic spaces is an
isomorphism. -/
instance map_isIso_of_isPullback_of_flat [Flat g] (sq : IsPullback f i i' g) :
    IsIso (map sq.toCommSq : pullback f i' ⟶ total i) :=
  sorry

/-- If the ambient morphism is flat, the underlying commutative-ring sheaf map of the
canonical comparison is an isomorphism. -/
instance mapSheaf_isIso_of_isPullback_of_flat [Flat g] (sq : IsPullback f i i' g) :
    IsIso (mapSheaf sq.toCommSq) :=
  sorry

/-- If the ambient morphism is flat, every homogeneous piece of the canonical comparison
is an isomorphism. -/
instance mapPiece_isIso_of_isPullback_of_flat [Flat g] (sq : IsPullback f i i' g) (n : ℕ) :
    IsIso (mapPiece sq.toCommSq n) :=
  sorry


set_option maxRecDepth 4096

/-- Étale cartesian base change identifies ideal-power sections on the same scheme. -/
theorem etalePowerSection_mem {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) (U : smallEtaleSite X)
    (s : (closedIdealPower i n).toModule.val.obj (op U)) :
    ((Hom.Conormal.subobjectSectionsIso (closedIdealPower i n) (op U)).hom s).val ∈
      LinearMap.range
        ((SheafOfModules.evaluation (structureSheaf X')
          (op ((etaleRestriction g).obj U))).map (closedIdealPower i' n).arrow).hom := sorry

/-- Keep the scalar as a section of the old ideal power on the postcomposed chart. -/
def etalePowerSection {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) (U : smallEtaleSite X)
    (s : (closedIdealPower i n).toModule.val.obj (op U)) :
    (closedIdealPower i' n).toModule.val.obj (op ((etaleRestriction g).obj U)) :=
  (Hom.Conormal.subobjectSectionsIso (closedIdealPower i' n)
      (op ((etaleRestriction g).obj U))).inv
    ⟨((Hom.Conormal.subobjectSectionsIso (closedIdealPower i n) (op U)).hom s).val,
      etalePowerSection_mem sq n U s⟩

/-- The explicit ideal-power section functions are linear and natural. -/
theorem etalePowerToPullback_laws {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    let F := (closedIdealPower i n).toModule
    let G := (Modules.pullback g).obj (closedIdealPower i' n).toModule
    let φ : ∀ U : (smallEtaleSite X)ᵒᵖ, F.val.obj U → G.val.obj U := fun U s ↦
      Hom.Conormal.pullbackSection g (closedIdealPower i' n).toModule U.unop
        (etalePowerSection sq n U.unop s)
    (∀ U x y, φ U (x + y) = φ U x + φ U y) ∧
    (∀ U (r : (structureSheaf X).obj.obj U) x, φ U (r • x) = r • φ U x) ∧
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (h : U ⟶ V) (x : F.val.obj U),
      φ V (F.val.map h x) = G.val.map h (φ U x)) := sorry

/-- Send a power section into the actual pullback of the old power module. -/
def etalePowerToPullback {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    (closedIdealPower i n).toModule ⟶
      (Modules.pullback g).obj (closedIdealPower i' n).toModule where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ Hom.Conormal.pullbackSection g (closedIdealPower i' n).toModule
            U.unop (etalePowerSection sq n U.unop s)
          map_add' := (etalePowerToPullback_laws sq n).1 U
          map_smul' := (etalePowerToPullback_laws sq n).2.1 U }
      naturality := by
        intro U V h
        ext x
        exact (etalePowerToPullback_laws sq n).2.2 h x }

/-- The next ideal power vanishes in the pulled-back old successive quotient. -/
theorem etaleQuotientPowerMap_w {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    Modules.idealAction (Hom.idealSheafSubobject i) (closedIdealPower i n).toModule ≫
      etalePowerToPullback sq n ≫ (Modules.pullback g).map
        (Modules.quotientByIdeal.π (Hom.idealSheafSubobject i')
          (closedIdealPower i' n).toModule) = 0 := sorry

/-- Reverse the closed successive-quotient comparison by actual cokernel descent. -/
def etaleClosedQuotientMapInv {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    closedQuotient i n ⟶ (Modules.pullback g).obj (closedQuotient i' n) :=
  cokernel.desc _
    (etalePowerToPullback sq n ≫ (Modules.pullback g).map
      (Modules.quotientByIdeal.π (Hom.idealSheafSubobject i')
        (closedIdealPower i' n).toModule))
    (etaleQuotientPowerMap_w sq n)

/-- The explicit closed successive-quotient comparisons are inverse. -/
theorem etaleClosedQuotientIso_laws {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    closedQuotientMap sq.toCommSq n ≫ etaleClosedQuotientMapInv sq n = 𝟙 _ ∧
      etaleClosedQuotientMapInv sq n ≫ closedQuotientMap sq.toCommSq n = 𝟙 _ := sorry

/-- The closed homogeneous étale comparison with its actual inverse. -/
def etaleClosedQuotientIso {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (n : ℕ) :
    (Modules.pullback g).obj (closedQuotient i' n) ≅ closedQuotient i n where
  hom := closedQuotientMap sq.toCommSq n
  inv := etaleClosedQuotientMapInv sq n
  hom_inv_id := by exact (etaleClosedQuotientIso_laws sq n).1
  inv_hom_id := by exact (etaleClosedQuotientIso_laws sq n).2

/-- Homogeneous étale base change, assembled from explicit quotient comparisons. -/
def mapPieceEtaleIso [Etale g] (sq : IsPullback f i i' g) (n : ℕ) :
    (Modules.pullback f).obj (piece i' n) ≅ piece i n := by
  letI := Hom.Conormal.etale_restrictToCompatibleOpen (i := i) (i' := i') (g := g)
  exact
    (Modules.pullbackCompIso f (IsImmersion.liftCoborder i')).app (coborderQuotient i' n) ≪≫
    (eqToIso (congrArg Modules.pullback (Hom.Conormal.restrictedSq sq.toCommSq).w)).app
      (coborderQuotient i' n) ≪≫
    ((Modules.pullbackCompIso (Hom.Conormal.liftToCompatibleOpen sq.toCommSq)
      (Hom.Conormal.restrictToCompatibleOpen i i' g)).app (coborderQuotient i' n)).symm ≪≫
    (Modules.pullback (Hom.Conormal.liftToCompatibleOpen sq.toCommSq)).mapIso
      (etaleClosedQuotientIso (Hom.Conormal.etaleRestrictedSq_isPullback sq) n) ≪≫
    (Modules.pullback (Hom.Conormal.liftToCompatibleOpen sq.toCommSq)).mapIso
      (compatibleOpenQuotientIso sq.toCommSq n).symm ≪≫
    (Modules.pullbackCompIso (Hom.Conormal.liftToCompatibleOpen sq.toCommSq)
      (Hom.Conormal.compatibleOpenToCoborder i i' g)).app (coborderQuotient i n) ≪≫
    (eqToIso (congrArg Modules.pullback
      (Hom.Conormal.liftToCompatibleOpen_comp_toCoborder sq.toCommSq))).app (coborderQuotient i n)

/-- The explicit homogeneous composite retains the original comparison. -/
@[simp]
theorem mapPieceEtaleIso_hom [Etale g] (sq : IsPullback f i i' g) (n : ℕ) :
    (mapPieceEtaleIso sq n).hom = mapPiece sq.toCommSq n := sorry

/-- The two kernel ideals agree on an étale postcomposed chart; this inclusion
constructs the reverse associated-graded map. -/
theorem etaleGradeKernel_le {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (U : smallEtaleSite X) :
    KernelIdeal.sectionIdeal (commStructureSheafMap i) (op U) ≤
      Ideal.comap (RingHom.id ((commStructureSheaf X).obj.obj (op U)))
        (KernelIdeal.sectionIdeal (commStructureSheafMap i')
          (op ((etaleRestriction g).obj U))) := sorry

/-- The reverse graded section map is induced by the identity on the chart ring. -/
def etaleGradeInverseApp {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) (U : smallEtaleSite X) :
    closedGradeObj i (op U) ⟶
      ((commRingInverseImage g).obj (closedGradeSheaf i')).obj.obj (op U) :=
  CommRingCat.ofHom (Ideal.AssociatedGraded.map (RingHom.id _) (etaleGradeKernel_le sq U)) ≫
    (toSheafify (smallEtaleTopology X') (closedGradePresheaf i')).app
      (op ((etaleRestriction g).obj U)) ≫
    ((commRingInverseImageAdjunction g).unit.app (closedGradeSheaf i')).hom.app
      (op ((etaleRestriction g).obj U)) ≫
    commRingPushforwardEvaluation g ((commRingInverseImage g).obj (closedGradeSheaf i'))
      (Hom.Conormal.restrictionGraph g U)

/-- The specified reverse graded section maps commute with restriction. -/
theorem etaleGradeInverseApp_naturality {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) {U V : (smallEtaleSite X)ᵒᵖ} (h : U ⟶ V) :
    (closedGradePresheaf i).map h ≫ etaleGradeInverseApp sq V.unop =
      etaleGradeInverseApp sq U.unop ≫
        ((commRingInverseImage g).obj (closedGradeSheaf i')).obj.map h := sorry

/-- Reverse graded étale base change by sheafification of actual graded maps. -/
def etaleClosedGradeMapInv {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    closedGradeSheaf i ⟶ (commRingInverseImage g).obj (closedGradeSheaf i') :=
  ⟨sheafifyLift _
    { app := fun U ↦ etaleGradeInverseApp sq U.unop
      naturality := fun _ _ h ↦ etaleGradeInverseApp_naturality sq h }
    (((commRingInverseImage g).obj (closedGradeSheaf i')).property)⟩

/-- The associated-graded leg of reverse closed total-algebra base change. -/
def etaleClosedTotalGradeLeg {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    (commRingInverseImage i).obj (closedGradeSheaf i) ⟶ closedPullbackSheaf f i' :=
  (commRingInverseImage i).map (etaleClosedGradeMapInv sq) ≫
    (commRingInverseImageCompIso i g).hom.app (closedGradeSheaf i') ≫
    (eqToIso (congrArg commRingInverseImage sq.w.symm)).hom.app (closedGradeSheaf i') ≫
    (commRingInverseImageCompIso f i').inv.app (closedGradeSheaf i') ≫
    (commRingInverseImage f).map (closedTotalInr i') ≫
    pushout.inr (inverseImageStructureSheafHom f)
      ((commRingInverseImage f).map (closedStructureMap i'))

/-- The structure and graded legs of the reverse scalar extension agree. -/
theorem etaleClosedTotalGradeLeg_w {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    inverseImageStructureSheafHom i ≫ closedPullbackStructureMap f i' =
      (commRingInverseImage i).map (closedGradeStructureMap i) ≫
        etaleClosedTotalGradeLeg sq := sorry

/-- Reverse closed total-algebra base change by pushout descent. -/
def etaleClosedSheafMapInv {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    closedTotalSheaf i ⟶ closedPullbackSheaf f i' :=
  pushout.desc (closedPullbackStructureMap f i') (etaleClosedTotalGradeLeg sq)
    (etaleClosedTotalGradeLeg_w sq)

/-- The explicit closed total-algebra comparisons are inverse. -/
theorem etaleClosedSheafIso_laws {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    mapClosedSheaf sq.toCommSq ≫ etaleClosedSheafMapInv sq = 𝟙 _ ∧
      etaleClosedSheafMapInv sq ≫ mapClosedSheaf sq.toCommSq = 𝟙 _ := sorry

/-- The closed total-algebra comparison with its pushout-descent inverse. -/
def etaleClosedSheafIso {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale g]
    (sq : IsPullback f i i' g) :
    closedPullbackSheaf f i' ≅ closedTotalSheaf i where
  hom := mapClosedSheaf sq.toCommSq
  inv := etaleClosedSheafMapInv sq
  hom_inv_id := by exact (etaleClosedSheafIso_laws sq).1
  inv_hom_id := by exact (etaleClosedSheafIso_laws sq).2

/-- Étale base change of total conormal algebras as a composite of explicit
closed comparisons and coborder identifications. -/
def mapEtaleIso [Etale g] (sq : IsPullback f i i' g) :
    pullback f i' ≅ total i := by
  letI := Hom.Conormal.etale_restrictToCompatibleOpen (i := i) (i' := i') (g := g)
  exact ObjectProperty.isoMk _ (Under.isoMk
    (pullbackSheafIsoClosed f i' ≪≫
      etaleClosedSheafIso (Hom.Conormal.etaleRestrictedSq_isPullback sq) ≪≫
      (compatibleOpenTotalIso sq.toCommSq).symm ≪≫ (totalSheafIsoClosed i).symm)
    (mapSheaf_comp sq.toCommSq))

/-- The explicit total-algebra composite retains the original comparison. -/
@[simp]
theorem mapEtaleIso_hom [Etale g] (sq : IsPullback f i i' g) :
    (mapEtaleIso sq).hom = map sq.toCommSq := rfl

end AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra
