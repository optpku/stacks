module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf

/-!
# Representability of quotient sheaves of algebraic-space pre-relations

An equalizing morphism induces a comparison from the quotient sheaf to the sheaf of
points of its target. Local surjectivity of this morphism and of the induced kernel-pair
map makes the comparison an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- Composing with an equalizing morphism identifies scheme-valued points related by a
pre-relation. -/
theorem quotientDesc_respects {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) {T : Over S}
    {x y : U.left.functorOfPoints.obj (op T)} (hxy : P.schemePointRel T x y) :
    q.app (op T) x = q.app (op T) y := by
  obtain ⟨r, rfl, rfl⟩ := hxy
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h_equalizes (op T)) r

/-- The canonical map from the quotient presheaf to the functor of points of `M` induced by
an equalizing morphism `q : U.left ⟶ M`. -/
def quotientPresheafDesc {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.quotientPresheaf ⟶ M.functorOfPoints where
  app T :=
    TypeCat.ofHom <|
      Quot.lift (fun point ↦ q.app T point) fun _ _ h_related ↦
        P.quotientDesc_respects q h_equalizes h_related
  naturality := by
    intro T T' f
    apply ConcreteCategory.ext_apply
    intro x
    induction x using Quot.inductionOn with
    | h x => exact ConcreteCategory.congr_hom (q.naturality f) x

/-- The presheaf descent map sends the quotient class represented by `x` to `q.app (op T) x`. -/
theorem quotientPresheafDesc_mk {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) {T : Over S}
    (x : U.left.functorOfPoints.obj (op T)) :
    (P.quotientPresheafDesc q h_equalizes).app (op T) (Quot.mk (P.schemePointRel T) x) =
      q.app (op T) x := rfl

/-- The map `(t, s) : R ⟶ U ×_M U` induced by an equalizing morphism. -/
noncomputable def kernelPairLift {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.left.left ⟶ pullback q q :=
  pullback.lift P.t.left P.s.left h_equalizes

/-- The first projection of `kernelPairLift` is `P.t.left`. -/
theorem kernelPairLift_fst {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.kernelPairLift q h_equalizes ≫ pullback.fst q q = P.t.left := by
  exact pullback.lift_fst _ _ _

/-- The second projection of `kernelPairLift` is `P.s.left`. -/
theorem kernelPairLift_snd {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.kernelPairLift q h_equalizes ≫ pullback.snd q q = P.s.left := by
  exact pullback.lift_snd _ _ _

/-- The canonical comparison from the quotient sheaf `U/R` to the sheaf of points of `M`
induced by an equalizing morphism `q : U.left ⟶ M`. -/
noncomputable def quotientSheafDesc {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.quotientSheaf ⟶ toSheaf.obj M :=
  ((sheafificationAdjunction (Scheme.fppfTopology.over S) (Type (u + 1))).homEquiv
    (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) (toSheaf.obj M)).symm
      (Functor.whiskerRight (P.quotientPresheafDesc q h_equalizes) uliftFunctor.{u + 1, u})

/-- The quotient comparison factors the sheaf morphism induced by `q`. -/
theorem quotientSheafDesc_quotientMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.quotientMap ≫ P.quotientSheafDesc q h_equalizes = toSheaf.map q := by
  have h : toSheafify (Scheme.fppfTopology.over S)
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) ≫
      (P.quotientSheafDesc q h_equalizes).hom =
        Functor.whiskerRight (P.quotientPresheafDesc q h_equalizes)
          uliftFunctor.{u + 1, u} :=
    ((sheafificationAdjunction (Scheme.fppfTopology.over S) (Type (u + 1))).homEquiv
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) (toSheaf.obj M)).apply_symm_apply _
  apply Sheaf.hom_ext
  change (Functor.whiskerRight P.quotientMk uliftFunctor.{u + 1, u} ≫
    toSheafify (Scheme.fppfTopology.over S)
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})) ≫ _ = _
  rw [Category.assoc, h]
  rfl

/-- An equalizing morphism whose sheaf map and induced kernel-pair map are fppf-locally
surjective identifies the quotient sheaf with the sheaf of points of its target. -/
theorem quotientSheafDesc_isIso_of_locallySurjective {S : Scheme.{u}}
    {B : AlgebraicSpace S} {U : Over B} (P : PreRelation U) {M : AlgebraicSpace S}
    (q : U.left ⟶ M) (h_equalizes : P.t.left ≫ q = P.s.left ≫ q)
    (h_q : Sheaf.IsLocallySurjective (toSheaf.map q))
    (h_kernel : Sheaf.IsLocallySurjective (toSheaf.map (P.kernelPairLift q h_equalizes))) :
    IsIso (P.quotientSheafDesc q h_equalizes) := by
  letI := h_q
  letI := h_kernel
  let J := Scheme.fppfTopology.over S
  letI : J.PreservesSheafification (forget (Type (u + 1))) := by
    constructor
    intro F G f hf
    exact hf
  let η := Functor.whiskerRight (P.quotientPresheafDesc q h_equalizes)
    uliftFunctor.{u + 1, u}
  have hη : toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) ≫
      (P.quotientSheafDesc q h_equalizes).hom = η :=
    ((sheafificationAdjunction J (Type (u + 1))).homEquiv
      (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) (toSheaf.obj M)).apply_symm_apply _
  have hη_inj : Presheaf.IsLocallyInjective (CD := fun X : Type (u + 1) ↦ X) J η := by
    constructor
    intro T x y hxy
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    induction x using Quot.inductionOn with
    | h x =>
      induction y using Quot.inductionOn with
      | h y =>
        have hqxy : q.app T x = q.app T y := congrArg ULift.down hxy
        obtain ⟨z, hzx, hzy⟩ := Types.exists_of_isPullback
          (((IsPullback.of_hasPullback q q).map forgetToPresheaf).map
            ((evaluation _ _).obj T)) x y hqxy
        refine J.superset_covering ?_
          (Presheaf.imageSieve_mem (CA := fun X : Type (u + 1) ↦ X) J
            (toSheaf.map (P.kernelPairLift q h_equalizes)).hom (U := T) (ULift.up z))
        intro V f hf
        obtain ⟨r, hr⟩ := hf
        have ht := congrArg (fun a ↦ (pullback.fst q q).app (op V) a.down) hr
        have hs := congrArg (fun a ↦ (pullback.snd q q).app (op V) a.down) hr
        have htx : P.t.left.app (op V) r.down =
            U.left.functorOfPoints.map f.op x := by
          calc
            _ = (pullback.fst q q).app (op V)
                ((P.kernelPairLift q h_equalizes).app (op V) r.down) :=
              (ConcreteCategory.congr_hom
                (NatTrans.congr_app (P.kernelPairLift_fst q h_equalizes) (op V))
                  r.down).symm
            _ = _ := ht.trans
              (((pullback.fst q q).naturality_apply f.op z).trans
                (congrArg (U.left.functorOfPoints.map f.op) hzx))
        have hsy : P.s.left.app (op V) r.down =
            U.left.functorOfPoints.map f.op y := by
          calc
            _ = (pullback.snd q q).app (op V)
                ((P.kernelPairLift q h_equalizes).app (op V) r.down) :=
              (ConcreteCategory.congr_hom
                (NatTrans.congr_app (P.kernelPairLift_snd q h_equalizes) (op V))
                  r.down).symm
            _ = _ := hs.trans
              (((pullback.snd q q).naturality_apply f.op z).trans
                (congrArg (U.left.functorOfPoints.map f.op) hzy))
        change ULift.up (Quot.mk (P.schemePointRel V)
            (U.left.functorOfPoints.map f.op x)) =
          ULift.up (Quot.mk (P.schemePointRel V)
            (U.left.functorOfPoints.map f.op y))
        exact congrArg ULift.up (Quot.sound ⟨r.down, htx, hsy⟩)
  have hunit_surj : Presheaf.IsLocallySurjective (CA := fun X : Type (u + 1) ↦ X) J
      (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})) :=
    Presheaf.isLocallySurjective_toSheafify' (CD := fun X : Type (u + 1) ↦ X) J _
  haveI : Sheaf.IsLocallyInjective (P.quotientSheafDesc q h_equalizes) :=
    @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
      _ _ J _ _ _ (fun X : Type (u + 1) ↦ X) _ _ _ _ _ _ _ η hη hη_inj hunit_surj
  haveI : Sheaf.IsLocallySurjective (P.quotientSheafDesc q h_equalizes) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac
      (CA := fun X : Type (u + 1) ↦ X) J
      (congrArg (fun f ↦ f.hom) (P.quotientSheafDesc_quotientMap q h_equalizes))
  exact (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨inferInstance, inferInstance⟩

/-- Locally surjective equalizing morphisms make the quotient-sheaf comparison an
isomorphism. -/
instance quotientSheafDesc_isIso {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q)
    [h_q : Sheaf.IsLocallySurjective (toSheaf.map q)]
    [h_kernel : Sheaf.IsLocallySurjective (toSheaf.map (P.kernelPairLift q h_equalizes))] :
    IsIso (P.quotientSheafDesc q h_equalizes) :=
  quotientSheafDesc_isIso_of_locallySurjective P q h_equalizes h_q h_kernel

end AlgebraicGeometry.AlgebraicSpace.PreRelation
