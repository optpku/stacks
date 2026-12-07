module

public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.BaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Sigma.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization

/-!
# Chosen models of relative spectra

Relative-spectrum representability is proposition-valued. This leaf therefore
uses explicit chosen models rather than extracting a scheme noncomputably from
a representability proof.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open RingedSpace
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- An explicit candidate model for the relative spectrum of a quasi-coherent algebra sheaf.
The scheme, structure morphism, and universal map are data. Its representability and
affine-local realization are kept in the separate proposition `IsRelativeSpectrumOver`. -/
structure RelativeSpectrumOver (A : S.QcAlgebraUnder) where
  /-- The scheme underlying the chosen relative spectrum. -/
  scheme : Scheme.{u}
  /-- The structural morphism to the base scheme. -/
  π : scheme ⟶ S
  /-- The universal algebra map to the pushforward of the chosen structure sheaf. -/
  universalMap : A.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap π.toShHom)

namespace RelativeSpectrumOver

/-- Construct a relative-spectrum candidate from explicit point data. -/
def ofPoint (A : S.QcAlgebraUnder) {X : Scheme.{u}} (π : X ⟶ S)
    (universalMap : A.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap π.toShHom)) :
    RelativeSpectrumOver A :=
  { scheme := X
    π
    universalMap }

/-- The universal relative-spectrum point carried by a chosen model. -/
def point (P : RelativeSpectrumOver A) : relativeSpectrumPair A P.scheme :=
  ⟨P.π, P.universalMap⟩

end RelativeSpectrumOver

section SpecPoints

variable {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder)

/-- The point determined by a global ring map, using native Gamma–Spec and actual localization lifts. -/
def relativeSpectrumSpecPointOfSection (T : Scheme.{u})
    (b : qcAlgebraSectionRing A ⊤ ⟶ Γ(T, ⊤)) : relativeSpectrumPair A T :=
  let f : T ⟶ Spec R :=
    (ΓSpec.adjunction.homEquiv T (op R)) (qcAlgebraSpecBaseMap A ⊤ ≫ b).op
  ⟨f, qcAlgebraSpecHom A f b (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _).symm⟩

/-- The constructed point has the specified map on global sections. -/
theorem relativeSpectrumSpecPointOfSection_top (T : Scheme.{u})
    (b : qcAlgebraSectionRing A ⊤ ⟶ Γ(T, ⊤)) :
    (relativeSpectrumSpecPointOfSection A T b).2.right.hom.app (op ⊤) = b :=
  qcAlgebraSpecHomSheaf_top _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- On a spectrum base, a relative-spectrum point is determined by its global algebra map. -/
theorem relativeSpectrumPair_ext_of_spec {T : Scheme.{u}} {p q : relativeSpectrumPair A T}
    (h : p.2.right.hom.app (op ⊤) = q.2.right.hom.app (op ⊤)) : p = q := by
  rcases p with ⟨f, α⟩
  rcases q with ⟨g, β⟩
  have hf : qcAlgebraStructureMap A ⊤ ≫ α.right.hom.app (op ⊤) = f.app ⊤ :=
    congrArg (fun k ↦ k.hom.app (op ⊤)) (Under.w α)
  have hg : qcAlgebraStructureMap A ⊤ ≫ β.right.hom.app (op ⊤) = g.app ⊤ :=
    congrArg (fun k ↦ k.hom.app (op ⊤)) (Under.w β)
  have hfg : f = g := by
    apply ext_to_Spec
    change (ΓSpecIso R).inv ≫ f.app ⊤ = (ΓSpecIso R).inv ≫ g.app ⊤
    rw [← hf, ← hg, h]
  subst g
  have hαβ : α = β := by
    apply Under.UnderMorphism.ext
    exact qcAlgebraSpec_hom_ext A h
  subst β
  rfl

/-- The explicit correspondence between points over a spectrum and ring maps from the global section algebra. -/
def relativeSpectrumSpecSectionEquiv (T : Scheme.{u}) :
    relativeSpectrumPair A T ≃ (qcAlgebraSectionRing A ⊤ ⟶ Γ(T, ⊤)) where
  toFun p := p.2.right.hom.app (op ⊤)
  invFun := relativeSpectrumSpecPointOfSection A T
  left_inv _ := relativeSpectrumPair_ext_of_spec A (relativeSpectrumSpecPointOfSection_top A T _)
  right_inv := relativeSpectrumSpecPointOfSection_top A T

set_option backward.isDefEq.respectTransparency false in
/-- A representing point over a spectrum makes its native Gamma–Spec comparison invertible. -/
theorem relativeSpectrumSpecComparison_isIso {X : Scheme.{u}} (x : relativeSpectrumPair A X)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    IsIso ((ΓSpec.adjunction.homEquiv X (op (qcAlgebraSectionRing A ⊤)))
      (x.2.right.hom.app (op ⊤)).op) := by
  let B := qcAlgebraSectionRing A ⊤
  let k : X ⟶ Spec B :=
    (ΓSpec.adjunction.homEquiv X (op B)) (x.2.right.hom.app (op ⊤)).op
  change IsIso k
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (ΓSpec.adjunction.homEquiv T (op B)).symm.trans (opEquiv _ _)
  have h : (fun t : T ⟶ X ↦ e (t ≫ k)) =
      (fun t : T ⟶ X ↦ relativeSpectrumSpecSectionEquiv A T
        ((relativeSpectrumFunctor A).map t.op x)) := by
    funext t
    change (ΓSpecIso B).inv ≫ (t ≫ k).appTop =
      x.2.right.hom.app (op ⊤) ≫ t.appTop
    simp only [Hom.appTop, Hom.comp_app, Opens.map_top]
    rw [← Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  have hb : Function.Bijective (fun t : T ⟶ X ↦ e (t ≫ k)) := by
    rw [h]
    exact (relativeSpectrumSpecSectionEquiv A T).bijective.comp hx.map_bijective
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp hb

set_option backward.isDefEq.respectTransparency false in
/-- For a representing point over a spectrum, the specified universal algebra map is an isomorphism. -/
theorem relativeSpectrumUniversalMap_isIso_of_spec {X : Scheme.{u}} (x : relativeSpectrumPair A X)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) : IsIso x.2 := by
  let B := qcAlgebraSectionRing A ⊤
  let b : B ⟶ Γ(X, ⊤) := x.2.right.hom.app (op ⊤)
  let k : X ⟶ Spec B := (ΓSpec.adjunction.homEquiv X (op B)) b.op
  haveI : IsIso k := relativeSpectrumSpecComparison_isIso A x hx
  letI : IsAffine X := IsAffine.of_isIso k
  have hk : (ΓSpecIso B).inv ≫ k.appTop = b :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv b
  haveI : IsIso b := by
    rw [← hk]
    infer_instance
  have hb : qcAlgebraSpecBaseMap A ⊤ ≫ b = (ΓSpecIso R).inv ≫ x.1.appTop := by
    have hw := congrArg (fun k ↦ k.hom.app (op ⊤)) (Under.w x.2)
    change (ΓSpecIso R).inv ≫
      ((Spec R).presheaf.map (𝟙 (op (⊤ : (Spec R).Opens))) ≫
        qcAlgebraStructureMap A ⊤) ≫ b = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg (fun k ↦ (ΓSpecIso R).inv ≫ k) hw

  haveI : IsIso (qcAlgebraSpecHomSheaf A x.1 b hb) :=
    qcAlgebraSpecHomSheaf_isIso A x.1 b hb
  have hm : qcAlgebraSpecHomSheaf A x.1 b hb = x.2.right :=
    qcAlgebraSpec_hom_ext A (qcAlgebraSpecHomSheaf_top A x.1 b hb)
  have hiso : IsIso x.2.right := hm ▸ inferInstance
  letI : IsIso ((Under.forget (schemeCommRingSheaf (Spec R))).map x.2) := hiso
  exact isIso_of_reflects_iso x.2 (Under.forget _)


end SpecPoints


namespace QcAlgebraUnder

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The open restriction correspondence commutes with precomposition of test schemes. -/
theorem restrictAlgebraMapEquiv_naturality (A : Y.QcAlgebraUnder)
    {T T' : Scheme.{u}} (g : T' ⟶ X) (a : T ⟶ T')
    (α : (restrict j A).obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap g.toShHom)) :
    restrictAlgebraMapEquiv j A (a ≫ g) (α ≫ relativeSpectrumPairTargetMap g a) =
      restrictAlgebraMapEquiv j A g α ≫ relativeSpectrumPairTargetMap (g ≫ j) a := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  rfl

end QcAlgebraUnder

section BaseChange
open CategoryTheory.Limits
variable {S S' : Scheme.{u}} (A : S.QcAlgebraUnder) (g : S' ⟶ S)
  (A' : S'.QcAlgebraUnder) (D : RelativeSpectrumPullback g A A')

/-- Transporting the base morphism of a point does not change the point. -/
theorem relativeSpectrumPair_transport {T : Scheme.{u}} (p : relativeSpectrumPair A T)
    (f : T ⟶ S) (h : p.1 = f) :
    (⟨f, relativeSpectrumUniversalMapOver A f p h⟩ : relativeSpectrumPair A T) = p := by
  rcases p with ⟨f', α⟩
  subst f
  rfl

/-- Base change the displayed point using the given algebra pullback correspondence and scheme pullback. -/
def relativeSpectrumPointBaseChange {X : Scheme.{u}} (x : relativeSpectrumPair A X) :
    relativeSpectrumPair A' (pullback x.1 g) :=
  ⟨pullback.snd x.1 g, (D.homEquiv (pullback.snd x.1 g)).symm
    (relativeSpectrumUniversalMapOver A (pullback.snd x.1 g ≫ g)
      (relativeSpectrumPairPullbackMap A (pullback.fst x.1 g) x) pullback.condition)⟩

/-- The base-changed point extends to the pullback of the original point. -/
theorem relativeSpectrumPointBaseChange_over {X : Scheme.{u}} (x : relativeSpectrumPair A X) :
    (⟨(relativeSpectrumPointBaseChange A g A' D x).1 ≫ g,
      D.homEquiv (relativeSpectrumPointBaseChange A g A' D x).1
        (relativeSpectrumPointBaseChange A g A' D x).2⟩ : relativeSpectrumPair A (pullback x.1 g)) =
      relativeSpectrumPairPullbackMap A (pullback.fst x.1 g) x := by
  let xp := relativeSpectrumPairPullbackMap A (pullback.fst x.1 g) x
  let α := relativeSpectrumUniversalMapOver A (pullback.snd x.1 g ≫ g) xp pullback.condition
  have he := (D.homEquiv (pullback.snd x.1 g)).apply_symm_apply α
  have hσ := congrArg (fun β : A.obj ⟶ Under.mk
      (RingedSpace.Hom.commRingSheafPushforwardMap (pullback.snd x.1 g ≫ g).toShHom) ↦
        (⟨pullback.snd x.1 g ≫ g, β⟩ : relativeSpectrumPair A (pullback x.1 g))) he
  exact hσ.trans (relativeSpectrumPair_transport A xp (pullback.snd x.1 g ≫ g) pullback.condition)

/-- Extending a point through the base-change correspondence commutes with pullback along a test morphism. -/
theorem relativeSpectrumPointBaseChange_forget_naturality {T T' : Scheme.{u}}
    (a : T ⟶ T') (p : relativeSpectrumPair A' T') :
    (⟨(a ≫ p.1) ≫ g, D.homEquiv (a ≫ p.1)
      (p.2 ≫ relativeSpectrumPairTargetMap p.1 a)⟩ : relativeSpectrumPair A T) =
      relativeSpectrumPairPullbackMap A a ⟨p.1 ≫ g, D.homEquiv p.1 p.2⟩ := by
  apply Sigma.ext (Category.assoc a p.1 g)
  apply heq_of_eq
  exact D.homEquiv_naturality p.1 a p.2

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representing point represents the pulled-back algebra point functor. -/
theorem relativeSpectrumPointBaseChange_isRepresentedBy {X : Scheme.{u}}
    (x : relativeSpectrumPair A X) (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (relativeSpectrumFunctor A').IsRepresentedBy (relativeSpectrumPointBaseChange A g A' D x) := by
  refine ⟨?_⟩
  intro T
  let E : relativeSpectrumPair A' T ≃
      Σ f : T ⟶ S', {p : relativeSpectrumPair A T // p.1 = f ≫ g} :=
    (Equiv.sigmaCongrRight fun f ↦ D.homEquiv f).trans
      (Equiv.sigmaCongrRight fun f ↦ (Equiv.sigmaSubtype (β := fun f : T ⟶ S ↦
        A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)) (f ≫ g)).symm)
  let F : (Σ f : T ⟶ S', {t : T ⟶ X // t ≫ x.1 = f ≫ g}) ≃
      Σ f : T ⟶ S', {p : relativeSpectrumPair A T // p.1 = f ≫ g} :=
    Equiv.sigmaCongrRight fun f ↦ hx.representableBy.homEquiv.subtypeEquiv (fun t ↦ Iff.rfl)
  let G : (T ⟶ pullback x.1 g) ≃
      Σ f : T ⟶ S', {t : T ⟶ X // t ≫ x.1 = f ≫ g} :=
    { toFun u := ⟨u ≫ pullback.snd x.1 g,
        ⟨u ≫ pullback.fst x.1 g, by simp only [Category.assoc, pullback.condition]⟩⟩
      invFun p := pullback.lift p.2.val p.1 p.2.property
      left_inv u := by apply pullback.hom_ext <;> simp
      right_inv := by
        rintro ⟨f, ⟨t, ht⟩⟩
        apply Sigma.subtype_ext
        · exact pullback.lift_snd _ _ _
        · exact pullback.lift_fst _ _ _ }
  have h : (fun u : T ⟶ pullback x.1 g ↦
      E ((relativeSpectrumFunctor A').map u.op (relativeSpectrumPointBaseChange A g A' D x))) =
      (fun u : T ⟶ pullback x.1 g ↦ F (G u)) := by
    funext u
    apply Sigma.ext (show
      (E ((relativeSpectrumFunctor A').map u.op (relativeSpectrumPointBaseChange A g A' D x))).1 =
        (F (G u)).1 from rfl)
    apply heq_of_eq
    apply Subtype.ext
    change (⟨(u ≫ (relativeSpectrumPointBaseChange A g A' D x).1) ≫ g,
      D.homEquiv (u ≫ (relativeSpectrumPointBaseChange A g A' D x).1)
        ((relativeSpectrumPointBaseChange A g A' D x).2 ≫
          relativeSpectrumPairTargetMap (relativeSpectrumPointBaseChange A g A' D x).1 u)⟩ :
        relativeSpectrumPair A T) =
      relativeSpectrumPairPullbackMap A (u ≫ pullback.fst x.1 g) x
    rw [relativeSpectrumPointBaseChange_forget_naturality, relativeSpectrumPointBaseChange_over]
    change (relativeSpectrumFunctor A).map u.op
        ((relativeSpectrumFunctor A).map (pullback.fst x.1 g).op x) =
      (relativeSpectrumFunctor A).map (u ≫ pullback.fst x.1 g).op x
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  have hb : Function.Bijective (fun u : T ⟶ pullback x.1 g ↦
      E ((relativeSpectrumFunctor A').map u.op (relativeSpectrumPointBaseChange A g A' D x))) := by
    rw [h]
    exact F.bijective.comp G.bijective
  exact (Function.Bijective.of_comp_iff' E.bijective _).mp hb

end BaseChange

section GeneralPoint
open CategoryTheory.Limits

/-- The canonical algebra restriction realizes the existing relative-spectrum pullback interface. -/
def relativeSpectrumRestrictionData {S S' : Scheme.{u}} (j : S' ⟶ S)
    [IsOpenImmersion j] (A : S.QcAlgebraUnder) :
    RelativeSpectrumPullback j A (QcAlgebraUnder.restrict j A) where
  homEquiv := QcAlgebraUnder.restrictAlgebraMapEquiv j A
  homEquiv_naturality := QcAlgebraUnder.restrictAlgebraMapEquiv_naturality j A

/-- Transport of a point base preserves invertibility of each algebra-map component. -/
theorem relativeSpectrumUniversalMapOver_isIso_app_iff {S T : Scheme.{u}} (A : S.QcAlgebraUnder)
    (p : relativeSpectrumPair A T) (f : T ⟶ S) (h : p.1 = f) (U : S.Opens) :
    IsIso ((relativeSpectrumUniversalMapOver A f p h).right.hom.app (op U)) ↔
      IsIso (p.2.right.hom.app (op U)) := by
  rcases p with ⟨f', α⟩
  subst f
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The universal algebra map of a representing point is invertible on every affine chart image. -/
theorem relativeSpectrumUniversalMap_isIso_app_image {S : Scheme.{u}} {R : CommRingCat.{u}}
    (A : S.QcAlgebraUnder) (j : Spec R ⟶ S) [IsOpenImmersion j]
    {X : Scheme.{u}} (x : relativeSpectrumPair A X)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    IsIso (x.2.right.hom.app (op (j ''ᵁ ⊤))) := by
  let A' := QcAlgebraUnder.restrict j A
  let D := relativeSpectrumRestrictionData j A
  let q := relativeSpectrumPointBaseChange A j A' D x
  have hq : (relativeSpectrumFunctor A').IsRepresentedBy q :=
    relativeSpectrumPointBaseChange_isRepresentedBy A j A' D x hx
  haveI : IsIso q.2 := relativeSpectrumUniversalMap_isIso_of_spec A' q hq
  haveI : IsIso q.2.right :=
    inferInstanceAs (IsIso ((Under.forget _).map q.2))
  let xp := relativeSpectrumPairPullbackMap A (pullback.fst x.1 j) x
  let β := relativeSpectrumUniversalMapOver A (pullback.snd x.1 j ≫ j) xp pullback.condition
  haveI : IsIso (QcAlgebraUnder.restrictAlgebraMap j A (pullback.snd x.1 j) β).right :=
    inferInstanceAs (IsIso q.2.right)
  have hβ : IsIso (β.right.hom.app (op (j ''ᵁ ⊤))) :=
    QcAlgebraUnder.restrictAlgebraMap_isIso_on_image j A (pullback.snd x.1 j) β ⊤
  have hxp : IsIso (xp.2.right.hom.app (op (j ''ᵁ ⊤))) :=
    (relativeSpectrumUniversalMapOver_isIso_app_iff A xp _ pullback.condition (j ''ᵁ ⊤)).mp hβ
  haveI : IsIso ((pullback.fst x.1 j).app (x.1 ⁻¹ᵁ (j ''ᵁ ⊤))) :=
    (pullback.fst x.1 j).isIso_app _ (by
      rw [Hom.opensRange_pullbackFst, Hom.image_top_eq_opensRange])
  haveI : IsIso (x.2.right.hom.app (op (j ''ᵁ ⊤)) ≫
      (pullback.fst x.1 j).app (x.1 ⁻¹ᵁ (j ''ᵁ ⊤))) := hxp
  exact IsIso.of_isIso_comp_right
    (x.2.right.hom.app (op (j ''ᵁ ⊤)))
    ((pullback.fst x.1 j).app (x.1 ⁻¹ᵁ (j ''ᵁ ⊤)))

set_option backward.isDefEq.respectTransparency false in
/-- For any base scheme, a representing point has an invertible specified universal algebra map. -/
theorem relativeSpectrumUniversalMap_isIso {S X : Scheme.{u}} (A : S.QcAlgebraUnder)
    (x : relativeSpectrumPair A X) (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    IsIso x.2 := by
  have hiso : IsIso x.2.right := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis
      (B := fun U : S.affineOpens ↦ (U : S.Opens))
      (by simpa only [Subtype.range_coe] using S.isBasis_affineOpens)
    intro U
    let j : Spec Γ(S, (U : S.Opens)) ⟶ S := U.2.isoSpec.inv ≫ (U : S.Opens).ι
    have hj : j ''ᵁ ⊤ = (U : S.Opens) := by
      dsimp only [j]
      rw [Hom.image_top_eq_opensRange, Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
    have h := relativeSpectrumUniversalMap_isIso_app_image A j x hx
    exact Eq.mp (congrArg (fun V : S.Opens ↦
      IsIso (x.2.right.hom.app (op V))) hj) h
  letI : IsIso ((Under.forget (schemeCommRingSheaf S)).map x.2) := hiso
  exact isIso_of_reflects_iso x.2 (Under.forget _)

end GeneralPoint

section

variable {A : S.QcAlgebraUnder}

/-- A relative-spectrum candidate has the expected universal property and affine-local
realization. Keeping this condition proposition-valued prevents the underlying scheme and
universal map from depending on a deferred proof. -/
class IsRelativeSpectrumOver (P : RelativeSpectrumOver A) : Prop where
  /-- The universal point represents the relative-spectrum functor. -/
  isRepresentedBy :
    (relativeSpectrumFunctor A).IsRepresentedBy (P.point : relativeSpectrumPair A P.scheme)
  /-- The structural morphism has the expected affine-local realization. -/
  realizes : realizesRelativeSpectrum A P.π

/-- The scheme underlying an explicit chosen relative-spectrum model. -/
abbrev relativeSpec (P : RelativeSpectrumOver A) : Scheme.{u} :=
  P.scheme

/-- The universal point of an explicit chosen relative-spectrum model. -/
abbrev relativeSpecPoint (P : RelativeSpectrumOver A) : relativeSpectrumPair A (relativeSpec P) :=
  P.point

/-- The structural morphism of an explicit chosen relative-spectrum model. -/
abbrev relativeSpecπ (P : RelativeSpectrumOver A) : P.scheme ⟶ S :=
  P.π

/-- The universal algebra map of an explicit chosen relative-spectrum model. -/
abbrev relativeSpecUniversalFamily (P : RelativeSpectrumOver A) :
    A.obj ⟶ Under.mk (Hom.commRingSheafPushforwardMap P.π.toShHom) :=
  P.universalMap

/-- The universal point of a relative-spectrum model represents the relative-spectrum functor. -/
theorem relativeSpecPoint_isRepresentedBy (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    (relativeSpectrumFunctor A).IsRepresentedBy (relativeSpecPoint P) :=
  IsRelativeSpectrumOver.isRepresentedBy

/-- The structural morphism of a relative-spectrum model realizes the relative spectrum. -/
theorem relativeSpecπ_realizesRelativeSpectrum (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    realizesRelativeSpectrum A (relativeSpecπ P) :=
  IsRelativeSpectrumOver.realizes

/-- The specified universal algebra map identifies the input algebra with the
pushforward structure algebra. This is a certificate for a fixed map, rather
than an existence assertion from which a spectrum model is selected. -/
theorem RelativeSpectrumOver.universalMap_isIso
    (P : RelativeSpectrumOver A) [IsRelativeSpectrumOver P] :
    IsIso P.universalMap :=
  relativeSpectrumUniversalMap_isIso A P.point (relativeSpecPoint_isRepresentedBy P)

end

end AlgebraicGeometry.Scheme
