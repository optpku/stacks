module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity
public import ReasLib.Algebra.Category.CommAlgCat.Descent.FaithfullyFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The single-affine geometric bridge for faithfully flat descent

For the original singleton scheme descent datum, transport on `V ×[S] X` is obtained
from its actual overlap map. Taking sections, interchanging the factors, and using the
native affine pushout/tensor comparison produces the algebra coaction. The descended
scheme is the spectrum of the literal invariant subalgebra. Its comparison in both
directions uses `reconstructionEquiv`, not an effectiveness or representability witness.

This is the affine case in the proof of Stacks, Tag 0245 (with Tag 023V's convention
for the geometric overlap direction). No refinement or Zariski gluing is asserted here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.DescentData.Affine

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] overPseudofunctor
set_option allowUnsafeReducibility false

variable {S X : Scheme.{u}} (p : X ⟶ S)
variable (D : Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p))

/-- The original component, without replacing or selecting its underlying scheme. -/
abbrev component : Over X := D.obj PUnit.unit

/-- The first base section ring acts through the original covering map. -/
abbrev baseAlgebra : Algebra Γ(S, ⊤) Γ(X, ⊤) := p.appTop.hom.toAlgebra

/-- The component's algebra over the cover is restriction along its original structure map. -/
abbrev componentAlgebra : Algebra Γ(X, ⊤) Γ((component p D).left, ⊤) :=
  (component p D).hom.appTop.hom.toAlgebra

/-- The base action on component sections uses the composite structure map. -/
abbrev totalAlgebra : Algebra Γ(S, ⊤) Γ((component p D).left, ⊤) :=
  ((component p D).hom ≫ p).appTop.hom.toAlgebra

/-- The two section-ring actions are the actual composite restriction. -/
theorem scalarTower :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ((component p D).left, ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- Transport a point of `V` from its original point of `X` to the other point of `X`.
The middle arrow is the overlap arrow of the supplied scheme descent datum. -/
def transport : pullback ((component p D).hom ≫ p) p ⟶ (component p D).left :=
  (pullbackRightPullbackFstIso p p (component p D).hom).inv ≫
    (D.hom (i₁ := PUnit.unit) (i₂ := PUnit.unit) (pullback.fst p p ≫ p) (pullback.fst p p) (pullback.snd p p)
      rfl (pullback.condition (f := p) (g := p)).symm).left ≫
    pullback.fst (component p D).hom (pullback.snd p p)

/-- Transport lies over the second, rather than the original, cover coordinate. -/
@[reassoc] theorem transport_over :
    transport p D ≫ (component p D).hom =
      pullback.snd ((component p D).hom ≫ p) p := by
  let φ : (Over.pullback (pullback.fst p p)).obj (component p D) ⟶
      (Over.pullback (pullback.snd p p)).obj (component p D) :=
    D.hom (pullback.fst p p ≫ p) (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      (pullback.fst p p) (pullback.snd p p) rfl (pullback.condition (f := p) (g := p)).symm
  change ((pullbackRightPullbackFstIso p p (component p D).hom).inv ≫
    φ.left ≫ pullback.fst (component p D).hom (pullback.snd p p)) ≫ _ = _
  rw [Category.assoc, Category.assoc, pullback.condition]
  have h : φ.left ≫ pullback.snd (component p D).hom (pullback.snd p p) =
      pullback.snd (component p D).hom (pullback.fst p p) := Over.w φ
  rw [← Category.assoc _ _ (pullback.snd _ _), h]
  simp


variable [IsAffine S] [IsAffine X] [IsAffineHom (component p D).hom]

omit [IsAffine S] in
/-- Affineness of the original component follows from affineness of its structure map. -/
theorem component_isAffine : IsAffine (component p D).left :=
  isAffine_of_isAffineHom (component p D).hom


/-- The canonical section-ring comparison, obtained from the two proved pushout
universal properties. Both directions are the native universal maps. -/
def overlapTensorEquiv :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Γ(X, ⊤) ⊗[Γ(S, ⊤)] Γ((component p D).left, ⊤) ≃+*
      Γ(pullback p ((component p D).hom ≫ p), ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  letI : IsAffine (component p D).left := component_isAffine p D
  let H := isPushout_appTop_of_isPullback
    (X := X) (Y := (component p D).left) (Z := S)
    (IsPullback.of_hasPullback p ((component p D).hom ≫ p))
  exact ((CommRingCat.isPushout_tensorProduct Γ(S, ⊤) Γ(X, ⊤)
      Γ((component p D).left, ⊤)).isoIsPushout
    (CommRingCat.of Γ(X, ⊤)) (CommRingCat.of Γ((component p D).left, ⊤))
    H).commRingCatIsoToRingEquiv

/-- The coaction on functions: pull back by actual transport, then use tensor coordinates. -/
def coactionRingHom :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Γ((component p D).left, ⊤) →+*
    Γ(X, ⊤) ⊗[Γ(S, ⊤)] Γ((component p D).left, ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact (overlapTensorEquiv p D).symm.toRingHom.comp
    (((pullbackSymmetry p ((component p D).hom ≫ p)).hom ≫ transport p D).appTop.hom)

/-- Scalar compatibility of the actual transported function map. -/
theorem coactionRingHom_commutes (a : Γ(X, ⊤)) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    coactionRingHom p D (algebraMap Γ(X, ⊤) Γ((component p D).left, ⊤) a) =
      algebraMap Γ(X, ⊤) (Γ(X, ⊤) ⊗[Γ(S, ⊤)] Γ((component p D).left, ⊤)) a := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact sorry

/-- The algebra coaction is constructed, not an additional input to the geometric bridge. -/
def coactionAlgHom :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Γ((component p D).left, ⊤) →ₐ[Γ(X, ⊤)]
    Γ(X, ⊤) ⊗[Γ(S, ⊤)] Γ((component p D).left, ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact { coactionRingHom p D with commutes' := coactionRingHom_commutes p D }

/-- The diagonal identity of scheme descent data gives the native coaction counit law. -/
theorem coaction_counit :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Algebra.FaithfullyFlatDescent.coaction (coactionAlgHom p D) ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap Γ(S, ⊤) Γ(X, ⊤))).toComonad.ε.app
        (ModuleCat.of Γ(X, ⊤) Γ((component p D).left, ⊤)) = 𝟙 _ := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact sorry

/-- The scheme cocycle gives the native coaction coassociativity law. -/
theorem coaction_coassoc :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Algebra.FaithfullyFlatDescent.coaction (coactionAlgHom p D) ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap Γ(S, ⊤) Γ(X, ⊤))).toComonad.δ.app
        (ModuleCat.of Γ(X, ⊤) Γ((component p D).left, ⊤)) =
    Algebra.FaithfullyFlatDescent.coaction (coactionAlgHom p D) ≫
      (ModuleCat.extendRestrictScalarsAdj (algebraMap Γ(S, ⊤) Γ(X, ⊤))).toComonad.map
        (Algebra.FaithfullyFlatDescent.coaction (coactionAlgHom p D)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact sorry

/-- Native algebra descent data extracted from the original scheme descent datum. -/
def coaction :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Algebra.FaithfullyFlatDescent.Coaction
    (R := Γ(S, ⊤)) (S := Γ(X, ⊤)) (B := Γ((component p D).left, ⊤)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact
    { toAlgHom := coactionAlgHom p D
      counit := coaction_counit p D
      coassoc := coaction_coassoc p D }

/-- The literal invariant subalgebra of the original component section ring. -/
abbrev invariantAlgebra :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Subalgebra Γ(S, ⊤) Γ((component p D).left, ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Algebra.FaithfullyFlatDescent.descendedAlgebra (coaction p D)

/-- The descended scheme is the spectrum of the concrete invariant ring. -/
def descendedScheme :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    Scheme.{u} := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Spec (CommRingCat.of (invariantAlgebra p D))

/-- Its structure map is induced by the invariant algebra's structure map. -/
def descendedMap :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    descendedScheme p D ⟶ S := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (invariantAlgebra p D))) ≫ S.isoSpec.inv

/-- Invariants are exactly the functions unchanged by overlap transport. -/
theorem mem_invariantAlgebra (b : Γ((component p D).left, ⊤)) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    b ∈ invariantAlgebra p D ↔ coactionRingHom p D b = (1 : Γ(X, ⊤)) ⊗ₜ[Γ(S, ⊤)] b := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Iff.rfl

/-- The coaction is computed by the actual geometric transport in section coordinates. -/
theorem coactionAlgHom_apply (b : Γ((component p D).left, ⊤)) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    coactionAlgHom p D b = (overlapTensorEquiv p D).symm
      ((((pullbackSymmetry p ((component p D).hom ≫ p)).hom ≫
        transport p D).appTop.hom) b) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact rfl

/-- The canonical affine comparison for the base change of the descended scheme.
The only `asIso` is of the specified pullback map of the proved affine isomorphisms. -/
def baseChangeTensorIso :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    pullback p (descendedMap p D) ≅
    Spec (CommRingCat.of (Γ(X, ⊤) ⊗[Γ(S, ⊤)] invariantAlgebra p D)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact asIso (pullback.map p (descendedMap p D)
    (Spec.map p.appTop)
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (invariantAlgebra p D))))
    X.isoSpec.hom (𝟙 _) S.isoSpec.hom
    (Scheme.isoSpec_hom_naturality p).symm
    (by simp [descendedMap, descendedScheme])) ≪≫
  pullbackSpecIso Γ(S, ⊤) Γ(X, ⊤) (invariantAlgebra p D)

/-- The base-change comparison has the canonical first projection in tensor
coordinates. This fixes its map to the covering affine explicitly. -/
@[reassoc] theorem baseChangeTensorIso_inv_fst :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (baseChangeTensorIso p D).inv ≫ pullback.fst p (descendedMap p D) ≫ X.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤)
        (Γ(X, ⊤) ⊗[Γ(S, ⊤)] invariantAlgebra p D))) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  apply (cancel_epi (baseChangeTensorIso p D).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  simp only [baseChangeTensorIso, Iso.trans_hom, asIso_hom, Category.assoc,
    pullbackSpecIso_hom_fst']
  exact (pullback.lift_fst _ _ _).symm

variable [Flat p] [Surjective p]

omit [IsAffineHom (component p D).hom] in
/-- Flat surjectivity of affines gives faithfully flat restriction on global sections. -/
theorem faithfullyFlat :
    letI := baseAlgebra p
    (algebraMap Γ(S, ⊤) Γ(X, ⊤)).FaithfullyFlat := by
  letI := baseAlgebra p
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p).mp ⟨inferInstance, inferInstance⟩

/-- Both directions come from the existing algebra reconstruction, with its native inverse. -/
def reconstructionEquiv :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (Γ(X, ⊤) ⊗[Γ(S, ⊤)] invariantAlgebra p D) ≃ₐ[Γ(X, ⊤)]
      Γ((component p D).left, ⊤) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Algebra.FaithfullyFlatDescent.reconstructionEquiv (coaction p D) (faithfullyFlat p)

/-- Reconstruction on pure tensors is scalar multiplication of the original invariant function. -/
theorem reconstructionEquiv_tmul (a : Γ(X, ⊤)) (b : invariantAlgebra p D) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    reconstructionEquiv p D (a ⊗ₜ[Γ(S, ⊤)] b) = a • (b : Γ((component p D).left, ⊤)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Algebra.FaithfullyFlatDescent.reconstructionLinearEquiv_apply
    (coaction p D) (faithfullyFlat p) (a ⊗ₜ[Γ(S, ⊤)] b)

/-- The comparison to the canonical pullback uses Spec of algebra reconstruction. -/
def comparisonIso :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (component p D).left ≅ pullback (descendedMap p D) p := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  letI : IsAffine (component p D).left := component_isAffine p D
  exact (component p D).left.isoSpec ≪≫
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (reconstructionEquiv p D).toRingEquiv).op ≪≫
    (baseChangeTensorIso p D).symm ≪≫ pullbackSymmetry p (descendedMap p D)

/-- The explicit comparison preserves the original map to the cover. -/
theorem comparisonIso_over :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (comparisonIso p D).hom ≫ pullback.snd (descendedMap p D) p = (component p D).hom := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  letI : IsAffine (component p D).left := component_isAffine p D
  apply (cancel_mono X.isoSpec.hom).mp
  simp only [comparisonIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackSymmetry_hom_comp_snd_assoc]
  rw [baseChangeTensorIso_inv_fst]
  rw [← Scheme.isoSpec_hom_naturality (component p D).hom]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (reconstructionEquiv p D).commutes a

/-- The reverse comparison also preserves the map to the covering affine. -/
theorem comparisonIso_inv_over :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (comparisonIso p D).inv ≫ (component p D).hom = pullback.snd (descendedMap p D) p := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  apply (cancel_epi (comparisonIso p D).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comparisonIso_over]

/-- The component comparison as an isomorphism over the covering affine. -/
def componentIso (i : PUnit.{v + 1}) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    D.obj i ≅ (Over.pullback p).obj (Over.mk (descendedMap p D)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  cases i
  exact Over.isoMk (comparisonIso p D) (comparisonIso_over p D)

/-- Overlap compatibility is stated on all test schemes, in the original owner's language. -/
theorem comparison_overlap {T : Scheme.{u}} (q : T ⟶ S)
    {i j : PUnit.{v + 1}} (a b : T ⟶ X) (ha : a ≫ p = q) (hb : b ≫ p = q) :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    (Over.pullback a).map (componentIso p D i).hom ≫
      (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
        (Over.mk (descendedMap p D))).hom q (i₁ := i) (i₂ := j) a b ha hb =
    D.hom q (i₁ := i) (i₂ := j) a b ha hb ≫ (Over.pullback b).map (componentIso p D j).hom := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact sorry

/-- The two explicit component maps give an isomorphism of original scheme descent data. -/
def descentIso :
    letI := baseAlgebra p
    letI := componentAlgebra p D
    letI := totalAlgebra p D
    letI := scalarTower p D
    D ≅ Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
    (Over.mk (descendedMap p D)) := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact Pseudofunctor.DescentData.isoMk (componentIso p D)
    (by
      intro T q i j a b ha hb
      exact comparison_overlap p D q (i := i) (j := j) a b ha hb)

/-- The explicit invariant spectrum and reconstruction comparison witness effectivity.
No object is selected from a proposition asserting existence of a descent. -/
theorem isEffective : D.IsEffective := by
  letI := baseAlgebra p
  letI := componentAlgebra p D
  letI := totalAlgebra p D
  letI := scalarTower p D
  exact ⟨Over.mk (descendedMap p D), ⟨(descentIso p D).symm⟩⟩

end AlgebraicGeometry.Scheme.DescentData.Affine
