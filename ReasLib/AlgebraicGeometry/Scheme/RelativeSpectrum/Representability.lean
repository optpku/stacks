module

public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.PointMap

/-!
# Representability of the relative-spectrum functor

This leaf records affine-local and global representability of the
relative-spectrum functor, together with the canonical comparison from the
explicitly glued model.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- On a section spectrum, use the supplied map from the actual pushforward algebra,
then the inverse Γ–Spec identification of the affine preimage. -/
def relativeSpectrumAffineComparisonChart (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (f : Y ⟶ S) [IsAffineHom f]
    (β : Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) ⟶ A.obj)
    (U : S.affineOpens) : Spec (qcAlgebraSectionRing A U) ⟶ Y :=
  Spec.map ((InducedCategory.Hom.hom β.right).app (op (U : S.Opens))) ≫
    (U.2.preimage f).isoSpec.inv ≫ (f ⁻¹ᵁ (U : S.Opens)).ι

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the supplied sheaf map makes these actual affine maps compatible. -/
theorem relativeSpectrumAffineComparisonChart_compatible (A : S.QcAlgebraUnder)
    {Y : Scheme.{u}} (f : Y ⟶ S) [IsAffineHom f]
    (β : Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) ⟶ A.obj)
    {U V : S.affineOpens} (h : U ⟶ V) :
    (relativeSpectrumNativeGluingData A).functor.map h ≫
        relativeSpectrumAffineComparisonChart A f β V =
      relativeSpectrumAffineComparisonChart A f β U := by
  let hUV : (U : S.Opens) ≤ (V : S.Opens) := leOfHom h
  have hn := (InducedCategory.Hom.hom β.right).naturality (homOfLE hUV).op
  change Y.presheaf.map (homOfLE (f.preimage_mono hUV)).op ≫
      (InducedCategory.Hom.hom β.right).app (op (U : S.Opens)) =
    (InducedCategory.Hom.hom β.right).app (op (V : S.Opens)) ≫
      qcAlgebraSectionRestrict A hUV at hn
  change Spec.map (qcAlgebraSectionRestrict A hUV) ≫
      Spec.map ((InducedCategory.Hom.hom β.right).app (op (V : S.Opens))) ≫
        (V.2.preimage f).fromSpec =
    Spec.map ((InducedCategory.Hom.hom β.right).app (op (U : S.Opens))) ≫
      (U.2.preimage f).fromSpec
  rw [← Spec.map_comp_assoc, ← hn, Spec.map_comp_assoc,
    IsAffineOpen.map_fromSpec (V.2.preimage f) (U.2.preimage f) (homOfLE (f.preimage_mono hUV)).op]

/-- A map to an affine scheme over the base, descended from explicit section-ring maps.
Only compatibility is a proof field; no inverse or morphism is chosen from a proposition. -/
def relativeSpectrumAffineComparison (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (f : Y ⟶ S) [IsAffineHom f]
    (β : Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) ⟶ A.obj) :
    (relativeSpectrumOver A).scheme ⟶ Y :=
  colimit.desc (relativeSpectrumNativeGluingData A).functor
    { pt := Y
      ι :=
        { app := fun U ↦ relativeSpectrumAffineComparisonChart A f β U
          naturality := fun _ _ h ↦ by
            exact (relativeSpectrumAffineComparisonChart_compatible A f β h).trans
              (Category.comp_id _).symm } }

/-- The descended morphism computes by the supplied ring map on every affine chart. -/
@[reassoc]
theorem relativeSpectrumAffineComparison_ι (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (f : Y ⟶ S) [IsAffineHom f]
    (β : Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) ⟶ A.obj)
    (U : S.affineOpens) :
    colimit.ι (relativeSpectrumNativeGluingData A).functor U ≫
        relativeSpectrumAffineComparison A f β =
      relativeSpectrumAffineComparisonChart A f β U := by
  exact colimit.ι_desc (F := (relativeSpectrumNativeGluingData A).functor) _ U

set_option backward.isDefEq.respectTransparency false in
/-- The structure-map equation for the explicitly descended comparison. -/
theorem relativeSpectrumAffineComparison_toBase (A : S.QcAlgebraUnder)
    {Y : Scheme.{u}} (f : Y ⟶ S) [IsAffineHom f]
    (β : Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) ⟶ A.obj) :
    relativeSpectrumAffineComparison A f β ≫ f = (relativeSpectrumOver A).π := by
  apply colimit.hom_ext
  intro U
  change S.affineOpens at U
  rw [relativeSpectrumAffineComparison_ι_assoc]
  have hw := NatTrans.congr_app (congrArg InducedCategory.Hom.hom β.w)
    (op (U : S.Opens))
  change f.app (U : S.Opens) ≫
    (InducedCategory.Hom.hom β.right).app (op (U : S.Opens)) =
      qcAlgebraStructureMap A U at hw
  change Spec.map ((InducedCategory.Hom.hom β.right).app (op (U : S.Opens))) ≫
      (U.2.preimage f).fromSpec ≫ f = _
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f U.2 (U.2.preimage f) le_rfl]
  rw [← Spec.map_comp_assoc, ← Scheme.Hom.app_eq_appLE, hw]
  exact ((relativeSpectrumNativeGluingData A).ι_toBase U).symm

/-- Over an affine base, the relative-spectrum functor is represented by the spectrum of the
global section ring of the algebra sheaf. -/
theorem relativeSpectrumFunctor_isRepresentedBySpecGlobalSections [IsAffine S]
    (A : S.QcAlgebraUnder) :
    ∃ x : (relativeSpectrumFunctor A).obj (op (Spec (qcAlgebraSectionRing A ⊤))),
      (relativeSpectrumFunctor A).IsRepresentedBy x := sorry

/-- The relative-spectrum functor is representable when the base scheme is affine. -/
instance relativeSpectrumFunctor.instIsRepresentableOfIsAffine [IsAffine S]
    (A : S.QcAlgebraUnder) :
    (relativeSpectrumFunctor A).IsRepresentable := sorry

/-- The relative-spectrum functor of a quasi-coherent algebra sheaf is representable. -/
instance relativeSpectrumFunctor.instIsRepresentable (A : S.QcAlgebraUnder) :
    (relativeSpectrumFunctor A).IsRepresentable := sorry

/-- The explicit glued relative-spectrum model represents the relative-spectrum functor via its
universal point. -/
theorem relativeSpectrumFunctor_isRepresentedBy_relativeSpectrumOver (A : S.QcAlgebraUnder) :
    (relativeSpectrumFunctor A).IsRepresentedBy (relativeSpectrumOver A).point := by
  refine ⟨?_⟩
  intro T
  exact (relativeSpectrumHomEquiv A T).bijective

/-- The explicit hom correspondence of the glued model, as representation data.
In particular its inverse is the affine-glued `relativeSpectrumPointMap`, rather than
an inverse selected from a deferred representability proof. -/
def relativeSpectrumRepresentableBy (A : S.QcAlgebraUnder) :
    (relativeSpectrumFunctor A).RepresentableBy (relativeSpectrumOver A).scheme where
  homEquiv := relativeSpectrumHomEquiv A _
  homEquiv_comp f g := by
    exact (relativeSpectrumFunctor A).map_comp_apply g.op f.op (relativeSpectrumOver A).point

/-- The explicit affine-glued inverse map classifies the target point. -/
@[simp]
theorem relativeSpectrumPointMap_point (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y) :
    relativeSpectrumPairPullbackMap A (relativeSpectrumPointMap A x)
      (relativeSpectrumOver A).point = x :=
  (relativeSpectrumHomEquiv A Y).apply_symm_apply x

/-- The specified affine-glued point map to the constructed model is invertible when
its source point represents the relative-spectrum functor. -/
theorem relativeSpectrumPointMap_isIso (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    IsIso (relativeSpectrumPointMap A x) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  apply (Function.Bijective.of_comp_iff' (relativeSpectrumHomEquiv A T).bijective
    (fun g : T ⟶ Y ↦ g ≫ relativeSpectrumPointMap A x)).mp
  have h : (fun g : T ⟶ Y ↦
      relativeSpectrumHomEquiv A T (g ≫ relativeSpectrumPointMap A x)) =
      (fun g : T ⟶ Y ↦ (relativeSpectrumFunctor A).map g.op x) := by
    funext g
    change (relativeSpectrumFunctor A).map (g ≫ relativeSpectrumPointMap A x).op
      (relativeSpectrumOver A).point = _
    rw [op_comp, Functor.map_comp_apply]
    change (relativeSpectrumFunctor A).map g.op
      (relativeSpectrumPairPullbackMap A (relativeSpectrumPointMap A x)
        (relativeSpectrumOver A).point) = _
    rw [relativeSpectrumPointMap_point]
  change Function.Bijective (fun g : T ⟶ Y ↦
    relativeSpectrumHomEquiv A T (g ≫ relativeSpectrumPointMap A x))
  rw [h]
  exact hx.map_bijective

/-- The canonical comparison is the unique inverse of the specified affine-glued point map.
No morphism is extracted from the target's representing certificate. -/
def relativeSpectrumComparison (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (relativeSpectrumOver A).scheme ⟶ Y :=
  letI := relativeSpectrumPointMap_isIso A x hx
  inv (relativeSpectrumPointMap A x)

/-- Pulling back the target universal point gives the constructed universal point. -/
@[simp]
theorem relativeSpectrumComparison_point (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    relativeSpectrumPairPullbackMap A (relativeSpectrumComparison A x hx) x =
      (relativeSpectrumOver A).point := by
  letI := relativeSpectrumPointMap_isIso A x hx
  let F := relativeSpectrumFunctor A
  have hm : F.map (relativeSpectrumPointMap A x).op
      (relativeSpectrumOver A).point = x := relativeSpectrumPointMap_point A x
  have h := congrArg (F.map (inv (relativeSpectrumPointMap A x)).op) hm
  change F.map (inv (relativeSpectrumPointMap A x)).op x = _
  simpa only [← Functor.map_comp_apply, ← op_comp, IsIso.inv_hom_id,
    op_id, Functor.map_id_apply] using h.symm

/-- The canonical comparison preserves the structure morphisms. -/
theorem relativeSpectrumComparison_toBase (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    relativeSpectrumComparison A x hx ≫ x.1 = (relativeSpectrumOver A).π :=
  congrArg Sigma.fst (relativeSpectrumComparison_point A x hx)

/-- The universal point uniquely characterizes the comparison morphism. -/
theorem relativeSpectrumComparison_unique (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x)
    (f : (relativeSpectrumOver A).scheme ⟶ Y)
    (hf : relativeSpectrumPairPullbackMap A f x = (relativeSpectrumOver A).point) :
    f = relativeSpectrumComparison A x hx := by
  apply hx.map_bijective.injective
  exact hf.trans (relativeSpectrumComparison_point A x hx).symm

/-- The constructed relative spectrum and a scheme with a specified representing point
are canonically isomorphic. Both components are specified, using the explicit source
hom correspondence and the supplied target universal property. -/
def relativeSpectrumRealizationComparisonIso (A : S.QcAlgebraUnder) {Y : Scheme.{u}}
    (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (relativeSpectrumOver A).scheme ≅ Y where
  hom := relativeSpectrumComparison A x hx
  inv := relativeSpectrumPointMap A x
  hom_inv_id := by
    apply (relativeSpectrumHomEquiv A _).injective
    change (relativeSpectrumFunctor A).map
        (relativeSpectrumComparison A x hx ≫ relativeSpectrumPointMap A x).op
        (relativeSpectrumOver A).point =
      (relativeSpectrumFunctor A).map (𝟙 _).op (relativeSpectrumOver A).point
    simp only [op_comp, op_id, Functor.map_comp_apply, Functor.map_id_apply]
    change relativeSpectrumPairPullbackMap A (relativeSpectrumComparison A x hx)
        (relativeSpectrumPairPullbackMap A (relativeSpectrumPointMap A x)
          (relativeSpectrumOver A).point) = (relativeSpectrumOver A).point
    rw [relativeSpectrumPointMap_point, relativeSpectrumComparison_point]
  inv_hom_id := by
    apply hx.map_bijective.injective
    change (relativeSpectrumFunctor A).map
        (relativeSpectrumPointMap A x ≫ relativeSpectrumComparison A x hx).op x =
      (relativeSpectrumFunctor A).map (𝟙 _).op x
    simp only [op_comp, op_id, Functor.map_comp_apply, Functor.map_id_apply]
    change relativeSpectrumPairPullbackMap A (relativeSpectrumPointMap A x)
        (relativeSpectrumPairPullbackMap A (relativeSpectrumComparison A x hx) x) = x
    rw [relativeSpectrumComparison_point, relativeSpectrumPointMap_point]

/-- The forward component is precisely the point-classified canonical comparison. -/
@[simp]
theorem relativeSpectrumRealizationComparisonIso_hom (A : S.QcAlgebraUnder)
    {Y : Scheme.{u}} (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (relativeSpectrumRealizationComparisonIso A x hx).hom =
      relativeSpectrumComparison A x hx := rfl

/-- The inverse component is the explicit affine-glued map classified by the target point. -/
@[simp]
theorem relativeSpectrumRealizationComparisonIso_inv (A : S.QcAlgebraUnder)
    {Y : Scheme.{u}} (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (relativeSpectrumRealizationComparisonIso A x hx).inv =
      relativeSpectrumPointMap A x := rfl

/-- The source-facing comparison is over the base. Its source is the constructed model:
a bare existential `realizesRelativeSpectrum` certificate carries no chosen universal point. -/
def nonempty_iso_over_of_realizesRelativeSpectrum_and_isRepresentedBy
    (A : S.QcAlgebraUnder) {Y : Scheme.{u}} (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    Over.mk (relativeSpectrumOver A).π ≅ Over.mk x.1 :=
  Over.isoMk (relativeSpectrumRealizationComparisonIso A x hx)
    (relativeSpectrumComparison_toBase A x hx)

@[simp]
theorem nonempty_iso_over_of_realizesRelativeSpectrum_and_isRepresentedBy_hom
    (A : S.QcAlgebraUnder) {Y : Scheme.{u}} (x : relativeSpectrumPair A Y)
    (hx : (relativeSpectrumFunctor A).IsRepresentedBy x) :
    (nonempty_iso_over_of_realizesRelativeSpectrum_and_isRepresentedBy A x hx).hom.left =
      (relativeSpectrumRealizationComparisonIso A x hx).hom := rfl

end AlgebraicGeometry.Scheme
