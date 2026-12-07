module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Category.Ring.Instances
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Sections of quasi-coherent algebra sheaves

This leaf supplies the section-ring and restriction maps used by affine-local
constructions on quasi-coherent algebra sheaves.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The ring of sections of a quasi-coherent `𝒪_S`-algebra on an open subset of `S`. -/
abbrev qcAlgebraSectionRing (A : S.QcAlgebraUnder) (U : S.Opens) : CommRingCat :=
  A.obj.right.1.obj (op U)

/-- The restriction map on the section rings of a quasi-coherent `𝒪_S`-algebra. -/
abbrev qcAlgebraSectionRestrict (A : S.QcAlgebraUnder) {U U' : S.Opens} (h : U ≤ U') :
    qcAlgebraSectionRing A U' ⟶ qcAlgebraSectionRing A U :=
  A.obj.right.1.map (homOfLE h).op

/-- The structure map from sections of `𝒪_S` to sections of a quasi-coherent algebra. -/
abbrev qcAlgebraStructureMap (A : S.QcAlgebraUnder) (U : S.Opens) :
    S.presheaf.obj (op U) ⟶ qcAlgebraSectionRing A U :=
  (InducedCategory.Hom.hom A.obj.hom).app (op U)

/-- Quasi-coherence gives the localization property on each principal open of an affine spectrum. -/
theorem qcAlgebraSpecModule_isLocalizing {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder) :
    IsLocalizing (modulesSpecToSheaf.obj (QcAlgebraUnder.underlyingModule _ A)) := by
  letI : (QcAlgebraUnder.underlyingModule _ A).IsQuasicoherent := A.property
  exact (isIso_fromTildeΓ_iff_isLocalizing _).mp inferInstance

/-- The scalar map from the presenting ring to the sections of an algebra on a spectrum. -/
def qcAlgebraSpecBaseMap {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder)
    (V : (Spec R).Opens) : R ⟶ qcAlgebraSectionRing A V :=
  (ΓSpecIso R).inv ≫ (Spec R).presheaf.map V.leTop.op ≫ qcAlgebraStructureMap A V

set_option backward.isDefEq.respectTransparency false in
/-- Scalar maps commute with restriction to smaller opens. -/
theorem qcAlgebraSpecBaseMap_restrict {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder)
    {U V : (Spec R).Opens} (h : U ≤ V) :
    qcAlgebraSpecBaseMap A V ≫ qcAlgebraSectionRestrict A h = qcAlgebraSpecBaseMap A U := by
  dsimp only [qcAlgebraSpecBaseMap, qcAlgebraSectionRestrict, qcAlgebraStructureMap]
  simp only [Category.assoc]
  rw [← A.obj.hom.hom.naturality]
  erw [← Functor.map_comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Algebra sections on a principal open are the localization of the global section algebra.
The algebra structure is exactly the sheaf restriction map. -/
theorem qcAlgebraSpecSection_isLocalization {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder) (f : R) :
    @IsLocalization (qcAlgebraSectionRing A ⊤) _
      (.powers ((qcAlgebraSpecBaseMap A ⊤).hom f))
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f)) _
      (qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen f ≤ ⊤ from le_top)).hom.toAlgebra := by
  letI : Algebra R (qcAlgebraSectionRing A ⊤) := (qcAlgebraSpecBaseMap A ⊤).hom.toAlgebra
  letI : Algebra (qcAlgebraSectionRing A ⊤)
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f)) :=
    (qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen f ≤ ⊤ from le_top)).hom.toAlgebra
  letI : Algebra R (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f)) :=
    (qcAlgebraSpecBaseMap A (PrimeSpectrum.basicOpen f)).hom.toAlgebra
  letI : IsScalarTower R (qcAlgebraSectionRing A ⊤)
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (congrArg (fun k : R ⟶ qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f) ↦ k.hom r)
        (qcAlgebraSpecBaseMap_restrict A (show PrimeSpectrum.basicOpen f ≤ ⊤ from le_top))).symm
  have hl := qcAlgebraSpecModule_isLocalizing A f
  have hl' : IsLocalizedModule (.powers f)
      (IsScalarTower.toAlgHom R (qcAlgebraSectionRing A ⊤)
        (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen f))).toLinearMap := hl
  have hh := isLocalizedModule_iff_isLocalization.mp hl'
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers,
    RingHom.algebraMap_toAlgebra] using hh

/-- Restriction to a principal open is an epimorphism of section rings. -/
theorem qcAlgebraSpecSectionRestrict_epi {R : CommRingCat.{u}}
    (A : (Spec R).QcAlgebraUnder) (r : R) :
    Epi (qcAlgebraSectionRestrict A
      (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)) := by
  letI := (qcAlgebraSectionRestrict A (PrimeSpectrum.basicOpen r).leTop.le).hom.toAlgebra
  letI : IsLocalization (.powers ((qcAlgebraSpecBaseMap A ⊤).hom r))
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r)) :=
    qcAlgebraSpecSection_isLocalization A r
  exact IsLocalization.epi (.powers ((qcAlgebraSpecBaseMap A ⊤).hom r)) _

namespace QcAlgebraUnder

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (A : Y.QcAlgebraUnder)

/-- The ring sheaf restricted along an open immersion. -/
def restrictSheaf : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} :=
  (f.opensFunctor.sheafPushforwardContinuous _ _ _).obj A.obj.right

set_option backward.isDefEq.respectTransparency false in
/-- The scalar map on the restriction, using the inverse structure map of the open immersion. -/
def restrictStructure : X.sheaf ⟶ restrictSheaf f A := by
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
    { app V := (f.appIso V.unop).inv }
  exact ⟨α ≫ Functor.whiskerLeft f.opensFunctor.op A.obj.hom.hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a quasi-coherent algebra along an open immersion, using the existing
module restriction owner for its quasi-coherence certificate. -/
def restrict : X.QcAlgebraUnder :=
  ⟨Under.mk (restrictStructure f A), by
    letI : (QcAlgebraUnder.underlyingModule Y A).IsQuasicoherent := A.property
    change ((QcAlgebraUnder.underlyingModule Y A).restrict f).IsQuasicoherent
    infer_instance⟩


end QcAlgebraUnder

namespace QcAlgebraUnder

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The existing sheaf restriction–pushforward adjunction for an open immersion. -/
def restrictSheafAdjunction :
    j.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) ⊣
        TopCat.Sheaf.pushforward CommRingCat.{u} j.base := by
  let adj : j.opensFunctor ⊣ Opens.map j.base := j.isOpenEmbedding.isOpenMap.adjunction
  exact adj.sheafPushforwardContinuous _ _

/-- The adjunct extends a restricted sheaf map by the ordinary section restriction maps. -/
theorem restrictSheafAdjunction_homEquiv_app
    (A : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u})
    (B : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (α : (j.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj A ⟶ B) (W : Y.Opens) :
    (((restrictSheafAdjunction j).homEquiv A B α).hom.app (op W)) =
      A.obj.map (homOfLE (j.image_preimage_le W)).op ≫
        α.hom.app (op (j ⁻¹ᵁ W)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extend an algebra map on an open subscheme using the ring-sheaf adjunction. -/
def extendAlgebraMap (A : Y.QcAlgebraUnder)
    {T : Scheme.{u}} (g : T ⟶ X)
    (α : (restrict j A).obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap g.toShHom)) :
    A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap (g ≫ j).toShHom) := by
  refine Under.homMk
    ((restrictSheafAdjunction j).homEquiv A.obj.right
      ((TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf) α.right) ?_
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  rcases W with ⟨W⟩
  change qcAlgebraStructureMap A W ≫
      (((restrictSheafAdjunction j).homEquiv A.obj.right
        ((TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf) α.right).hom.app (op W)) =
      (g ≫ j).app W
  rw [restrictSheafAdjunction_homEquiv_app, ← Category.assoc,
    ← A.obj.hom.hom.naturality, Category.assoc]
  have hα := congrArg (fun k : X.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf ↦
        k.hom.app (op (j ⁻¹ᵁ W))) (Under.w α)
  change (j.appIso (j ⁻¹ᵁ W)).inv ≫
      qcAlgebraStructureMap A (j ''ᵁ j ⁻¹ᵁ W) ≫
        α.right.hom.app (op (j ⁻¹ᵁ W)) = g.app (j ⁻¹ᵁ W) at hα
  erw [← j.app_appIso_inv W]
  simp only [Category.assoc]
  rw [hα]
  rfl

/-- The structure sheaf of the open subscheme is the restricted structure sheaf. -/
def restrictStructureSheafIso :
    (j.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj Y.sheaf ≅ X.sheaf :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun W ↦ j.appIso W.unop)
    (fun i ↦ j.appIso_hom_naturality i))

set_option backward.isDefEq.respectTransparency false in
/-- The structure-sheaf restriction is adjoint to the given open immersion structure map. -/
theorem restrictStructureSheafIso_mate :
    (restrictSheafAdjunction j).homEquiv Y.sheaf X.sheaf
      (restrictStructureSheafIso j).hom =
        RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  rw [restrictSheafAdjunction_homEquiv_app]
  change Y.presheaf.map (homOfLE (j.image_preimage_le W.unop)).op ≫
      (j.appIso (j ⁻¹ᵁ W.unop)).hom = j.app W.unop
  erw [← j.app_appIso_inv W.unop]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The restricted scalar map is the restriction of the original scalar map. -/
theorem restrict_hom (A : Y.QcAlgebraUnder) :
    (restrict j A).obj.hom = (restrictStructureSheafIso j).inv ≫
      (j.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).map A.obj.hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict an algebra map whose test scheme maps into the given open subscheme. -/
def restrictAlgebraMap (A : Y.QcAlgebraUnder)
    {T : Scheme.{u}} (g : T ⟶ X)
    (β : A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap (g ≫ j).toShHom)) :
    (restrict j A).obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap g.toShHom) := by
  let B := (TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf
  let adj := restrictSheafAdjunction j
  let δ := restrictStructureSheafIso j
  let q := (adj.homEquiv A.obj.right B).symm β.right
  refine Under.homMk q ?_
  rw [restrict_hom]
  apply (cancel_epi δ.hom).1
  change δ.hom ≫ (δ.inv ≫ _ ≫ q) = δ.hom ≫ _
  simp only [Iso.hom_inv_id_assoc]
  apply (adj.homEquiv Y.sheaf B).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  simp only [q, Equiv.apply_symm_apply]
  rw [restrictStructureSheafIso_mate]
  exact Under.w β

set_option backward.isDefEq.respectTransparency false in
/-- The actual algebra-map correspondence under restriction to an open subscheme. -/
def restrictAlgebraMapEquiv (A : Y.QcAlgebraUnder)
    {T : Scheme.{u}} (g : T ⟶ X) :
    ((restrict j A).obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap g.toShHom)) ≃
      (A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap (g ≫ j).toShHom)) where
  toFun := extendAlgebraMap j A g
  invFun := restrictAlgebraMap j A g
  left_inv α := by
    apply Under.UnderMorphism.ext
    exact ((restrictSheafAdjunction j).homEquiv A.obj.right
      ((TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf)).symm_apply_apply α.right
  right_inv β := by
    apply Under.UnderMorphism.ext
    exact ((restrictSheafAdjunction j).homEquiv A.obj.right
      ((TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf)).apply_symm_apply β.right

/-- The restriction counit is the canonical identification on inverse images of open images. -/
theorem restrictSheafAdjunction_counit_app
    (B : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (V : X.Opens) :
    ((restrictSheafAdjunction j).counit.app B).hom.app (op V) =
      B.obj.map (eqToHom (j.preimage_image_eq V).symm).op := rfl

/-- Restricting a sheaf pushed forward from an open subscheme recovers that sheaf. -/
theorem restrictSheafAdjunction_counit_isIso
    (B : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :
    IsIso ((restrictSheafAdjunction j).counit.app B) := by
  letI : ∀ V, IsIso (((restrictSheafAdjunction j).counit.app B).hom.app V) := by
    intro V
    change IsIso (((restrictSheafAdjunction j).counit.app B).hom.app (op V.unop))
    rw [restrictSheafAdjunction_counit_app]
    exact (B.obj.mapIso (eqToIso (j.preimage_image_eq V.unop).symm).op).isIso_hom
  have hiso : IsIso (((restrictSheafAdjunction j).counit.app B).hom) :=
    NatIso.isIso_of_isIso_app _
  letI : IsIso ((sheafToPresheaf _ _).map ((restrictSheafAdjunction j).counit.app B)) := hiso
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility after restriction implies invertibility of the original map on open images. -/
theorem restrictAlgebraMap_isIso_on_image (A : Y.QcAlgebraUnder)
    {T : Scheme.{u}} (g : T ⟶ X)
    (β : A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap (g ≫ j).toShHom))
    [IsIso (restrictAlgebraMap j A g β).right] (V : X.Opens) :
    IsIso (β.right.hom.app (op (j ''ᵁ V))) := by
  let B := (TopCat.Sheaf.pushforward CommRingCat.{u} g.base).obj T.sheaf
  let adj := restrictSheafAdjunction j
  let L := j.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  letI : IsIso (adj.counit.app B) := restrictSheafAdjunction_counit_isIso j B
  haveI : IsIso ((adj.homEquiv A.obj.right B).symm β.right) := by
    change IsIso (restrictAlgebraMap j A g β).right
    infer_instance
  haveI : IsIso (L.map β.right) :=
    IsIso.of_isIso_fac_right (adj.homEquiv_counit A.obj.right B β.right).symm
  exact (inferInstance : IsIso
    (((CategoryTheory.evaluation X.Opensᵒᵖ CommRingCat.{u}).obj (op V)).map
      ((sheafToPresheaf _ _).map (L.map β.right))))



end QcAlgebraUnder

section Extend

variable {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder)
  {T : Scheme.{u}} (f : T ⟶ Spec R)
  (b : qcAlgebraSectionRing A ⊤ ⟶ T.presheaf.obj (op (f ⁻¹ᵁ ⊤)))
  (hb : qcAlgebraSpecBaseMap A ⊤ ≫ b = (ΓSpecIso R).inv ≫ f.app ⊤)

include hb

set_option backward.isDefEq.respectTransparency false in
/-- The image of the inverted scalar is a unit on its inverse-image principal open. -/
theorem qcAlgebraSpecHom_unit (r : R) :
    IsUnit (((b ≫ T.presheaf.map
      (homOfLE (f.preimage_mono (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).op).hom)
        ((qcAlgebraSpecBaseMap A ⊤).hom r)) := by
  have h : qcAlgebraSpecBaseMap A ⊤ ≫ b ≫ T.presheaf.map
      (homOfLE (f.preimage_mono (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).op =
      (ΓSpecIso R).inv ≫ (Spec R).presheaf.map (PrimeSpectrum.basicOpen r).leTop.op ≫
        f.app (PrimeSpectrum.basicOpen r) := by
    rw [← Category.assoc, hb, Category.assoc]
    exact congrArg (fun k ↦ (ΓSpecIso R).inv ≫ k)
      (f.naturality (U := PrimeSpectrum.basicOpen r) (U' := ⊤)
        (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).symm
  change IsUnit ((qcAlgebraSpecBaseMap A ⊤ ≫ b ≫ T.presheaf.map
    (homOfLE (f.preimage_mono (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).op).hom r)
  rw [h]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, PrimeSpectrum.basicOpen r)) r).map (f.app (PrimeSpectrum.basicOpen r)).hom

/-- Extend the specified global section map to a principal open by the localization universal property. -/
def qcAlgebraSpecHomBasic (r : R) :
    qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r) ⟶
      T.presheaf.obj (op (f ⁻¹ᵁ PrimeSpectrum.basicOpen r)) := by
  letI := (qcAlgebraSectionRestrict A (PrimeSpectrum.basicOpen r).leTop.le).hom.toAlgebra
  letI : IsLocalization (.powers ((qcAlgebraSpecBaseMap A ⊤).hom r))
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r)) :=
    qcAlgebraSpecSection_isLocalization A r
  refine CommRingCat.ofHom (IsLocalization.lift (M := .powers ((qcAlgebraSpecBaseMap A ⊤).hom r))
    (S := qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r))
    (g := (b ≫ T.presheaf.map
      (homOfLE (f.preimage_mono (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).op).hom) ?_)
  rintro ⟨_, n, rfl⟩
  simpa only [map_pow] using (qcAlgebraSpecHom_unit A f b hb r).pow n

set_option backward.isDefEq.respectTransparency false in
/-- The localization lift has the prescribed composite with global restriction. -/
theorem qcAlgebraSpecHomBasic_top (r : R) :
    qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top) ≫
        qcAlgebraSpecHomBasic A f b hb r =
      b ≫ T.presheaf.map
        (homOfLE (f.preimage_mono (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).op := by
  letI := (qcAlgebraSectionRestrict A (PrimeSpectrum.basicOpen r).leTop.le).hom.toAlgebra
  letI : IsLocalization (.powers ((qcAlgebraSpecBaseMap A ⊤).hom r))
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r)) :=
    qcAlgebraSpecSection_isLocalization A r
  apply CommRingCat.hom_ext
  exact IsLocalization.lift_comp _

set_option backward.isDefEq.respectTransparency false in
/-- The localization lifts commute with restriction between principal opens. -/
theorem qcAlgebraSpecHomBasic_naturality {r s : R}
    (h : PrimeSpectrum.basicOpen r ≤ PrimeSpectrum.basicOpen s) :
    qcAlgebraSectionRestrict A h ≫ qcAlgebraSpecHomBasic A f b hb r =
      qcAlgebraSpecHomBasic A f b hb s ≫
        T.presheaf.map (homOfLE (f.preimage_mono h)).op := by
  letI := (qcAlgebraSectionRestrict A (PrimeSpectrum.basicOpen s).leTop.le).hom.toAlgebra
  letI : IsLocalization (.powers ((qcAlgebraSpecBaseMap A ⊤).hom s))
      (qcAlgebraSectionRing A (PrimeSpectrum.basicOpen s)) :=
    qcAlgebraSpecSection_isLocalization A s
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (.powers ((qcAlgebraSpecBaseMap A ⊤).hom s))
  change ((qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen s ≤ ⊤ from le_top) ≫
      qcAlgebraSectionRestrict A h) ≫ qcAlgebraSpecHomBasic A f b hb r).hom =
    ((qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen s ≤ ⊤ from le_top) ≫
      qcAlgebraSpecHomBasic A f b hb s) ≫
        T.presheaf.map (homOfLE (f.preimage_mono h)).op).hom
  rw [qcAlgebraSpecHomBasic_top]
  have hres : qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen s ≤ ⊤ from le_top) ≫
      qcAlgebraSectionRestrict A h =
      qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top) := by
    exact (A.obj.right.obj.map_comp _ _).symm
  rw [hres, qcAlgebraSpecHomBasic_top, Category.assoc, ← Functor.map_comp]
  rfl

/-- The compatible localization lifts on the principal-open basis. -/
def qcAlgebraSpecHomBasis :
    (inducedFunctor (fun r : R ↦ PrimeSpectrum.basicOpen r)).op ⋙ A.obj.right.obj ⟶
      (inducedFunctor (fun r : R ↦ PrimeSpectrum.basicOpen r)).op ⋙
        ((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj T.sheaf).obj where
  app r := qcAlgebraSpecHomBasic A f b hb r.unop
  naturality _ _ h := qcAlgebraSpecHomBasic_naturality A f b hb h.unop.hom.le

/-- Extend the actual basis maps to the algebra sheaf by sheaf gluing. -/
def qcAlgebraSpecHomSheaf :
    A.obj.right ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj T.sheaf :=
  ⟨TopCat.Sheaf.restrictHomEquivHom A.obj.right.obj
    ((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj T.sheaf)
    PrimeSpectrum.isBasis_basic_opens (qcAlgebraSpecHomBasis A f b hb)⟩

/-- The glued ring-sheaf map has its prescribed principal-open components. -/
theorem qcAlgebraSpecHomSheaf_basic (r : R) :
    (qcAlgebraSpecHomSheaf A f b hb).hom.app (op (PrimeSpectrum.basicOpen r)) =
      qcAlgebraSpecHomBasic A f b hb r :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ r

set_option backward.isDefEq.respectTransparency false in
/-- The glued map recovers the specified global section map. -/
theorem qcAlgebraSpecHomSheaf_top :
    (qcAlgebraSpecHomSheaf A f b hb).hom.app (op ⊤) = b := by
  have h := qcAlgebraSpecHomBasic_top A f b hb (1 : R)
  rw [← qcAlgebraSpecHomSheaf_basic] at h
  have hd : (PrimeSpectrum.basicOpen (1 : R) : (Spec R).Opens) = ⊤ :=
    PrimeSpectrum.basicOpen_one
  let i : (PrimeSpectrum.basicOpen (1 : R) : (Spec R).Opens) ⟶ ⊤ := homOfLE le_top
  letI : IsIso i :=
    ⟨⟨homOfLE hd.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  apply (cancel_mono
    (((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj T.sheaf).obj.map i.op)).1
  exact ((qcAlgebraSpecHomSheaf A f b hb).hom.naturality i.op).symm.trans h

set_option backward.isDefEq.respectTransparency false in
/-- The glued map respects the scalar structure map. -/
theorem qcAlgebraSpecHomSheaf_over :
    A.obj.hom ≫ qcAlgebraSpecHomSheaf A f b hb =
      RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro r
  change qcAlgebraStructureMap A (PrimeSpectrum.basicOpen r) ≫
      (qcAlgebraSpecHomSheaf A f b hb).hom.app (op (PrimeSpectrum.basicOpen r)) =
    f.app (PrimeSpectrum.basicOpen r)
  rw [qcAlgebraSpecHomSheaf_basic]
  letI : Epi ((ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (PrimeSpectrum.basicOpen r).leTop.op) :=
    IsLocalization.epi (.powers r) Γ(Spec R, PrimeSpectrum.basicOpen r)
  apply (cancel_epi ((ΓSpecIso R).inv ≫
    (Spec R).presheaf.map (PrimeSpectrum.basicOpen r).leTop.op)).1
  change qcAlgebraSpecBaseMap A (PrimeSpectrum.basicOpen r) ≫
      qcAlgebraSpecHomBasic A f b hb r = _
  rw [← qcAlgebraSpecBaseMap_restrict A (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top),
    Category.assoc, qcAlgebraSpecHomBasic_top, ← Category.assoc, hb]
  simp only [Category.assoc]
  exact congrArg (fun k ↦ (ΓSpecIso R).inv ≫ k)
    (f.naturality (U := PrimeSpectrum.basicOpen r) (U' := ⊤)
      (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).symm

/-- The algebra morphism extending a specified compatible global section ring map. -/
def qcAlgebraSpecHom :
    A.obj ⟶ Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) :=
  Under.homMk (qcAlgebraSpecHomSheaf A f b hb) (qcAlgebraSpecHomSheaf_over A f b hb)



end Extend


set_option backward.isDefEq.respectTransparency false in
/-- Morphisms from a quasi-coherent algebra on a spectrum are determined by their global sections. -/
theorem qcAlgebraSpec_hom_ext {R : CommRingCat.{u}} (A : (Spec R).QcAlgebraUnder)
    {B : Sheaf (Opens.grothendieckTopology (Spec R)) CommRingCat.{u}}
    {φ ψ : A.obj.right ⟶ B} (h : φ.hom.app (op ⊤) = ψ.hom.app (op ⊤)) : φ = ψ := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro r
  letI := qcAlgebraSpecSectionRestrict_epi A r
  apply (cancel_epi (qcAlgebraSectionRestrict A
    (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).1
  rw [φ.hom.naturality, ψ.hom.naturality, h]


set_option backward.isDefEq.respectTransparency false in
/-- Over an affine scheme, inverse images of principal spectrum opens localize the global section ring. -/
theorem qcAlgebraSpecPreimage_isLocalization {R : CommRingCat.{u}}
    {T : Scheme.{u}} [IsAffine T] (f : T ⟶ Spec R) (r : R) :
    @IsLocalization Γ(T, ⊤) _
      (.powers (((ΓSpecIso R).inv ≫ f.appTop).hom r))
      Γ(T, f ⁻¹ᵁ PrimeSpectrum.basicOpen r) _
      (T.presheaf.map (homOfLE (show f ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom.toAlgebra := by
  apply (isAffineOpen_top T).isLocalization_of_eq_basicOpen
    (((ΓSpecIso R).inv ≫ f.appTop).hom r)
  rw [← basicOpen_eq_of_affine r, Scheme.preimage_basicOpen]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on global sections gives an isomorphism of algebra sheaves when the test scheme is affine. -/
theorem qcAlgebraSpecHomSheaf_isIso {R : CommRingCat.{u}}
    (A : (Spec R).QcAlgebraUnder) {T : Scheme.{u}} [IsAffine T] (f : T ⟶ Spec R)
    (b : qcAlgebraSectionRing A ⊤ ⟶ Γ(T, ⊤)) [IsIso b]
    (hb : qcAlgebraSpecBaseMap A ⊤ ≫ b = (ΓSpecIso R).inv ≫ f.appTop) :
    IsIso (qcAlgebraSpecHomSheaf A f b hb) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
  intro r
  rw [qcAlgebraSpecHomSheaf_basic]
  let B := qcAlgebraSectionRing A ⊤
  let Br := qcAlgebraSectionRing A (PrimeSpectrum.basicOpen r)
  let Cr := Γ(T, f ⁻¹ᵁ PrimeSpectrum.basicOpen r)
  let a := (qcAlgebraSpecBaseMap A ⊤).hom r
  letI : Algebra B Br :=
    (qcAlgebraSectionRestrict A (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).hom.toAlgebra
  letI : IsLocalization (.powers a) Br := qcAlgebraSpecSection_isLocalization A r
  letI : Algebra Γ(T, ⊤) Cr :=
    (T.presheaf.map (homOfLE (show f ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)).op).hom.toAlgebra
  have hscalar : b.hom a = ((ΓSpecIso R).inv ≫ f.appTop).hom r :=
    congrArg (fun k ↦ k.hom r) hb
  letI : IsLocalization (.powers (b.hom a)) Cr := by
    rw [hscalar]
    exact qcAlgebraSpecPreimage_isLocalization f r
  let e : B ≃+* Γ(T, ⊤) := (asIso b).commRingCatIsoToRingEquiv
  have hm : (Submonoid.powers a).map e.toMonoidHom = .powers (b.hom a) := by
    rw [Submonoid.map_powers]
    rfl
  let e' : Br ≃+* Cr :=
    IsLocalization.ringEquivOfRingEquiv Br Cr e hm
  have he : qcAlgebraSpecHomBasic A f b hb r = e'.toCommRingCatIso.hom := by
    letI := qcAlgebraSpecSectionRestrict_epi A r
    apply (cancel_epi (qcAlgebraSectionRestrict A
      (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top))).1
    rw [qcAlgebraSpecHomBasic_top]
    ext t
    exact (IsLocalization.ringEquivOfRingEquiv_eq hm t).symm
  rw [he]
  infer_instance



/-- The affine spectra of the section rings over nested affine opens form a pullback square. -/
theorem isPullback_specMap_qcAlgebraSectionRestrict
    (A : S.QcAlgebraUnder) {U U' : S.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U ≤ U') :
    IsPullback
      (Spec.map (qcAlgebraSectionRestrict A h))
      (Spec.map (qcAlgebraStructureMap A U) ≫ hU.isoSpec.inv)
      (Spec.map (qcAlgebraStructureMap A U') ≫ hU'.isoSpec.inv)
      (S.homOfLE h) := sorry

/-- Affine-spectrum maps induced by successive section restrictions compose as expected. -/
theorem specMap_qcAlgebraSectionRestrict_comp
    (A : S.QcAlgebraUnder) {U U' U'' : S.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
    (h : U ≤ U') (h' : U' ≤ U'') :
    Spec.map (qcAlgebraSectionRestrict A h) ≫
        Spec.map (qcAlgebraSectionRestrict A h') =
      Spec.map (qcAlgebraSectionRestrict A (h.trans h')) := by
  rw [← Spec.map_comp]
  congr 1
  exact (A.obj.right.obj.map_comp (homOfLE h').op (homOfLE h).op).symm

end AlgebraicGeometry.Scheme
