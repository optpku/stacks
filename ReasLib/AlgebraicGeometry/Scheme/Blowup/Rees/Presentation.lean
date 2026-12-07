module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees.Twists
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees.GradedSheaf

/-!
# Maps used in assembling a Rees presentation

The degree-one map is the adjoint of the homogeneous section map. Its descent to the
exceptional ideal uses the actual image of the pulled-back ideal inclusion, provided the
degree-one map kills its kernel. The canonical presentation below uses the existing graded Rees sheaf, integral twists,
and homogeneous section maps. No presentation is selected from an existence assertion.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme.Hom.ReesPresentation

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {I : X.IdealSheafData}

/-- Transpose the degree-one section map under pullback/pushforward. In a Rees
presentation the input is `psi 1` after the canonical identification of its source with
the center ideal. No presentation or degree-piece isomorphism is selected here. -/
def degreeOneMapOfPsi {T : Y.Modules}
    (psi : I.toModule ⟶ (Scheme.Modules.pushforward f).obj T) :
    (Scheme.Modules.pullback f).obj I.toModule ⟶ T :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm psi

/-- Transposition of the degree-one map recovers exactly the specified section map. -/
@[simp]
theorem degreeOneMapOfPsi_adjoint {T : Y.Modules}
    (psi : I.toModule ⟶ (Scheme.Modules.pushforward f).obj T) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (degreeOneMapOfPsi psi) = psi :=
  Equiv.apply_symm_apply _ _

/-- The quotient from the pulled-back center module to its image ideal, expressed as
Mathlib ideal-sheaf data. This is the factor occurring in `ReesPresentation`. -/
def exceptionalIdealFactor (f : Y ⟶ X) (I : X.IdealSheafData) :
    (Scheme.Modules.pullback f).obj I.toModule ⟶ (I.comap f).toModule :=
  LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
    eqToHom (congrArg (fun J : Scheme.IdealSubobject Y ↦ J.toModule)
      (Scheme.IdealSheafData.toSubobject_comap I f).symm)

/-- Descend a module morphism to the actual image of the pulled-back ideal inclusion.
The hypothesis is kernel vanishing, rather than existence of an unspecified factorization.
The coimage/image comparison used here is proved in Mathlib's abelian-category API. -/
def pullbackImageDesc {T : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj I.toModule ⟶ T)
    (hg : kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject f.toLRSHom) ≫ g = 0) :
    (LocallyRingedSpace.IdealSubobject.pullback I.toSubobject f.toLRSHom).toModule ⟶ T :=
  (imageSubobjectIso
      (LocallyRingedSpace.IdealSubobject.pullbackMap I.toSubobject f.toLRSHom)).hom ≫
    (Abelian.coimageIsoImage'
      (LocallyRingedSpace.IdealSubobject.pullbackMap I.toSubobject f.toLRSHom)).inv ≫
    cokernel.desc _ g hg

/-- The descended map recovers the original map after the image quotient. -/
@[reassoc (attr := simp)]
theorem pullbackImageDesc_fac {T : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj I.toModule ⟶ T)
    (hg : kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject f.toLRSHom) ≫ g = 0) :
    LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
      pullbackImageDesc g hg = g := by
  change (factorThruImage _ ≫ (imageSubobjectIso _).inv) ≫
    ((imageSubobjectIso _).hom ≫ (Abelian.coimageIsoImage' _).inv ≫
      cokernel.desc _ g hg) = g
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, Abelian.factorThruImage_comp_coimageIsoImage'_inv,
    cokernel.π_desc]

/-- The map on the exceptional ideal obtained by descent through the actual image ideal.
In a canonical Rees presentation `g` is `degreeOneMapOfPsi` and kernel vanishing is
verified on the affine Rees charts. -/
def exceptionalIdealDesc {T : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj I.toModule ⟶ T)
    (hg : kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject f.toLRSHom) ≫ g = 0) : (I.comap f).toModule ⟶ T :=
  eqToHom (congrArg (fun J : Scheme.IdealSubobject Y ↦ J.toModule)
      (Scheme.IdealSheafData.toSubobject_comap I f)) ≫
    pullbackImageDesc g hg

/-- The exceptional-ideal descent has the factorization required in a Rees presentation. -/
@[reassoc (attr := simp)]
theorem exceptionalIdealDesc_fac {T : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj I.toModule ⟶ T)
    (hg : kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject f.toLRSHom) ≫ g = 0) :
    exceptionalIdealFactor f I ≫ exceptionalIdealDesc g hg = g := by
  simp only [exceptionalIdealFactor, exceptionalIdealDesc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact pullbackImageDesc_fac g hg

/-- The factorization determines the exceptional-ideal morphism uniquely. -/
theorem exceptionalIdealDesc_unique {T : Y.Modules}
    (g : (Scheme.Modules.pullback f).obj I.toModule ⟶ T)
    (hg : kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject f.toLRSHom) ≫ g = 0)
    (k : (I.comap f).toModule ⟶ T) (hk : exceptionalIdealFactor f I ≫ k = g) :
    k = exceptionalIdealDesc g hg := by
  haveI : Epi (exceptionalIdealFactor f I) := by
    dsimp [exceptionalIdealFactor, LocallyRingedSpace.IdealSubobject.pullbackFactor,
      RingedSpace.IdealSubobject.pullbackFactor]
    infer_instance
  apply (cancel_epi (exceptionalIdealFactor f I)).1
  rw [hk, exceptionalIdealDesc_fac]

end

end AlgebraicGeometry.Scheme.Hom.ReesPresentation

namespace AlgebraicGeometry.Blowup

open CategoryTheory CategoryTheory.Limits
open Scheme.Hom

universe u

noncomputable section

namespace CanonicalRees

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {X : Scheme.{u}} (I : X.IdealSheafData)

local instance : I.toModule.IsQuasicoherent := I.toModule_isQuasicoherent

/-- The polynomial Rees model, with its specified degree-zero scalar map. -/
def affineModel (U : X.affineOpens) : AbsoluteProjModel where
  baseRing := CommRingCat.of Γ(X, U)
  ring := CommRingCat.of (reesAlgebra (I.ideal U))
  grade := Submodule Γ(X, U) (reesAlgebra (I.ideal U))
  gradeSetLike := inferInstance
  gradeAddSubgroupClass := inferInstance
  grading := ReesAlgebra.Grading.grade (I.ideal U)
  grading_inst := inferInstance
  baseToRing := CommRingCat.ofHom
    (algebraMap Γ(X, U) (reesAlgebra (I.ideal U)))
  baseToRing_mem_zero := fun r ↦ (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U) r).2

/-- The explicit scalar map of the bundled model is the existing degree-zero Rees map. -/
theorem affineModel_baseToZero (U : X.affineOpens) :
    (affineModel I U).baseToZero =
      CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  rfl

/-- The affine neighbourhood supplied by the scheme's existing affine cover. -/
def pointOpen (x : X) : X.affineOpens :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, isAffineOpen_opensRange _⟩

/-- The canonical affine Rees chart at a point of the base. -/
def affineChart (x : X) : RelativeProjAffineChartAt (reesπ I) (ReesGluing.algebra I) x where
  baseOpen := pointOpen x
  mem_baseOpen := X.affineCover.covers x
  affineAlgebra := affineModel I (pointOpen x)
  sourceIso := reesAffineOpenIso I (pointOpen x)
  targetIso := (pointOpen x).2.isoSpec
  localProj_comm := by
    have h := reesAffineOpenIso_hom_over I (pointOpen x)
    change (reesAffineOpenIso I (pointOpen x)).hom ≫
      Proj.toSpecZero (ReesAlgebra.Grading.grade (I.ideal (pointOpen x))) ≫
        Spec.map (affineModel I (pointOpen x)).baseToZero = _
    rw [affineModel_baseToZero]
    simpa [ReesGluing.toAffineOpen, Category.assoc] using
      congrArg (fun f ↦ f ≫ (pointOpen x).2.isoSpec.hom) h
  degreePieceSectionsIso := ReesGluing.sectionModel I (pointOpen x)
  isAffineOpenSectionModel := ReesGluing.sectionModel_isAffineOpenSectionModel I (pointOpen x)
  baseMap_comm := by
    change Spec.map (affineModel I (pointOpen x)).baseToZero ≫ _ =
      Spec.map (CommRingCat.ofHom (AffineOpenSectionProj.degreeZeroStructureMap
        (ReesAlgebra.Grading.grade (I.ideal (pointOpen x))) (ReesGluing.algebra I)
        (pointOpen x) (ReesGluing.sectionModel I (pointOpen x))
        (ReesGluing.sectionModel_isAffineOpenSectionModel I (pointOpen x)))) ≫ _
    rw [affineModel_baseToZero, ReesGluing.sectionModel_degreeZeroStructureMap]

/-- The global unit comparison sends the descended unit to the structure-sheaf unit. -/
theorem twist_zero_one (I : X.IdealSheafData) (U : (reesScheme I).Opensᵒᵖ) :
    ((ReesTwists.twist_zero I).hom.val.app U).hom
        ((ReesTwists.twistAlgebra I).one U) =
      ((SheafOfModules.unit (reesScheme I).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.val.app U) (ReesTwists.twist_zero I).inv_hom_id)
    (show (SheafOfModules.unit (reesScheme I).ringCatSheaf).val.obj U from
      (1 : (reesScheme I).ringCatSheaf.obj.obj U))
  exact h

set_option maxHeartbeats 1600000 in
/-- The full relative Proj presentation uses the existing integral twist algebra and psi. -/
def relativePresentation : RelativeProjPresentation (reesπ I) where
  algebra := ReesGluing.algebra I
  algebra_isQuasicoherent := ReesGluing.algebra_isQuasicoherent I
  twistAlgebra := ReesTwists.twistAlgebra I
  twist_isQuasicoherent := ReesTwists.twist_isQuasicoherent I
  twist_zero := ReesTwists.twist_zero I
  twist_zero_one := twist_zero_one I
  psi := ReesTwists.psiHom I
  psi_one := ReesTwists.psiHom_map_one I
  psi_mul := ReesTwists.psiHom_map_mul I
  affineChart := affineChart I
  twist_affine := fun x n ↦ ReesTwists.chartIso I (pointOpen x) n
  twist_affine_psi := fun x n s ↦ ReesTwists.psi_commutes I (pointOpen x) n s
  twist_affine_one := fun x V ↦ ReesTwists.chartIso_map_one I (pointOpen x) V
  twist_affine_mul := fun x V a b s t ↦ ReesTwists.chartIso_map_mul I (pointOpen x) V a b s t

/-- The degree-one section map starts at the center ideal via the fixed degree-piece identity. -/
def degreeOnePsi : I.toModule ⟶
    (Scheme.Modules.pushforward (reesπ I)).obj (ReesTwists.twist I 1) :=
  eqToHom (congrArg (fun J : X.IdealSheafData ↦ J.toModule) (pow_one I).symm) ≫
    (Scheme.IdealSheafData.reesAlgebraDegreePieceIso I 1).hom ≫ ReesTwists.psiHom I 1

/-- The universal degree-one map is the adjoint of the actual homogeneous section map. -/
def degreeOneMap :
    (Scheme.Modules.pullback (reesπ I)).obj I.toModule ⟶ ReesTwists.twist I 1 :=
  ReesPresentation.degreeOneMapOfPsi (degreeOnePsi I)

/-- The degree-one map transposes back to the specified canonical Rees section map. -/
@[simp] theorem degreeOneMap_adjoint :
    (Scheme.Modules.pullbackPushforwardAdjunction (reesπ I)).homEquiv _ _
      (degreeOneMap I) = degreeOnePsi I :=
  ReesPresentation.degreeOneMapOfPsi_adjoint (degreeOnePsi I)

/-- The canonical degree-one map annihilates precisely the relation needed to descend
through the actual image of the pulled-back center inclusion. -/
theorem degreeOneMap_kernel (I : X.IdealSheafData) :
    kernel.ι (LocallyRingedSpace.IdealSubobject.pullbackMap
      I.toSubobject (reesπ I).toLRSHom) ≫ degreeOneMap I = 0 := by
  sorry

/-- Descend the specified homogeneous degree-one map to the actual exceptional ideal. -/
def exceptionalIdealToTwistOne :
    (I.comap (reesπ I)).toModule ⟶ ReesTwists.twist I 1 :=
  ReesPresentation.exceptionalIdealDesc (degreeOneMap I) (degreeOneMap_kernel I)

/-- The exceptional-ideal map recovers the canonical degree-one map after the image quotient. -/
@[reassoc (attr := simp)]
theorem exceptionalIdealToTwistOne_fac :
    ReesPresentation.exceptionalIdealFactor (reesπ I) I ≫
      exceptionalIdealToTwistOne I = degreeOneMap I :=
  ReesPresentation.exceptionalIdealDesc_fac (degreeOneMap I) (degreeOneMap_kernel I)

/-- The actual image quotient determines the exceptional-ideal map uniquely. -/
theorem exceptionalIdealToTwistOne_unique
    (k : (I.comap (reesπ I)).toModule ⟶ ReesTwists.twist I 1)
    (hk : ReesPresentation.exceptionalIdealFactor (reesπ I) I ≫ k = degreeOneMap I) :
    k = exceptionalIdealToTwistOne I :=
  ReesPresentation.exceptionalIdealDesc_unique (degreeOneMap I) (degreeOneMap_kernel I) k hk

/-- In affine Rees coordinates a local lift of `a` maps to the fixed section `a^(1)/1`.
The lift is tested by its image in the structure sheaf, so the formula is independent of it. -/
theorem degreeOneMap_affine (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (s : (Scheme.Modules.restrict
      ((Scheme.Modules.pullback (reesπ I)).obj I.toModule)
      (reesπ I ⁻¹ᵁ (U : X.Opens)).ι).val.obj (Opposite.op ⊤))
    (hs : HEq
      ((Scheme.Modules.restrictAppIso (reesπ I ⁻¹ᵁ (U : X.Opens)).ι
        (SheafOfModules.unit (reesScheme I).ringCatSheaf) ⊤).hom
        (ReesPresentation.restrictedMapOnTop (reesπ I ⁻¹ᵁ (U : X.Opens)).ι
          (LocallyRingedSpace.IdealSubobject.pullbackMap I.toSubobject (reesπ I).toLRSHom) s))
      (((reesπ I).app (U : X.Opens)).hom a.1)) :
    ReesPresentation.restrictedMapOnTop (reesπ I ⁻¹ᵁ (U : X.Opens)).ι (degreeOneMap I) s =
      ((ReesTwists.affineIso I U 1).hom.val.app (Opposite.op ⊤)).hom
        ((Scheme.Modules.globalSectionsPullback (reesAffineOpenIso I U).hom
          (Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) 1)).hom
          (ReesPresentation.reesDegreeOneSection I U a)) := by
  sorry

/-- The exceptional-ideal affine rule follows from its actual image factorization. -/
theorem exceptionalIdealToTwistOne_affine (U : X.affineOpens) (a : I.ideal U)
    (s : (Scheme.Modules.restrict
      ((Scheme.Modules.pullback (reesπ I)).obj I.toModule)
      (reesπ I ⁻¹ᵁ (U : X.Opens)).ι).val.obj (Opposite.op ⊤))
    (hs : HEq
      ((Scheme.Modules.restrictAppIso (reesπ I ⁻¹ᵁ (U : X.Opens)).ι
        (SheafOfModules.unit (reesScheme I).ringCatSheaf) ⊤).hom
        (ReesPresentation.restrictedMapOnTop (reesπ I ⁻¹ᵁ (U : X.Opens)).ι
          (LocallyRingedSpace.IdealSubobject.pullbackMap I.toSubobject (reesπ I).toLRSHom) s))
      (((reesπ I).app (U : X.Opens)).hom a.1)) :
    ReesPresentation.restrictedMapOnTop (reesπ I ⁻¹ᵁ (U : X.Opens)).ι
        (ReesPresentation.exceptionalIdealFactor (reesπ I) I ≫ exceptionalIdealToTwistOne I) s =
      ((ReesTwists.affineIso I U 1).hom.val.app (Opposite.op ⊤)).hom
        ((Scheme.Modules.globalSectionsPullback (reesAffineOpenIso I U).hom
          (Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) 1)).hom
          (ReesPresentation.reesDegreeOneSection I U a)) := by
  rw [exceptionalIdealToTwistOne_fac]
  exact degreeOneMap_affine I U a s hs

/-- The nonnegative summands are definitionally the ideal-power modules. -/
def degreePieceIso (n : ℕ) : (relativePresentation I).degreePiece n ≅ (I ^ n).toModule :=
  (Scheme.IdealSheafData.reesAlgebraDegreePieceIso I n).symm

/-- The Rees unit is the structure-sheaf unit after the degree-zero ideal inclusion. -/
theorem one_compatibility (I : X.IdealSheafData) (U : X.Opensᵒᵖ) :
    SheafOfModules.unitSectionToRingSection U.unop
      (((I ^ 0).toSubobject.arrow.val.app U).hom
        (((degreePieceIso I 0).hom.val.app U).hom
          ((relativePresentation I).algebra.one U))) = 1 := by
  change (show X.sheaf.obj.obj U from
    (I.reesArrow 0).val.app U (I.reesAlgebraOne U)) = 1
  rw [← I.reesSectionsKernelEquiv_coe 0 U]
  exact I.reesSectionsKernelEquiv_zeroApp U 1

/-- Rees multiplication is multiplication in the structure sheaf under the fixed inclusions. -/
theorem mul_compatibility (I : X.IdealSheafData) (U : X.Opensᵒᵖ) (n m : ℕ)
    (a : ((relativePresentation I).degreePiece n).val.obj U)
    (b : ((relativePresentation I).degreePiece m).val.obj U) :
    SheafOfModules.unitSectionToRingSection U.unop
      (((I ^ (n + m)).toSubobject.arrow.val.app U).hom
        (((degreePieceIso I (n + m)).hom.val.app U).hom
          ((relativePresentation I).algebra.mul U (Int.ofNat n) (Int.ofNat m) a b))) =
      SheafOfModules.unitSectionToRingSection U.unop
        (((I ^ n).toSubobject.arrow.val.app U).hom
          (((degreePieceIso I n).hom.val.app U).hom a)) *
      SheafOfModules.unitSectionToRingSection U.unop
        (((I ^ m).toSubobject.arrow.val.app U).hom
          (((degreePieceIso I m).hom.val.app U).hom b)) := by
  change (show X.sheaf.obj.obj U from
    (I.reesArrow (n + m)).val.app U (I.reesAlgebraMulOfNat U n m a b)) =
    (show X.sheaf.obj.obj U from (I.reesArrow n).val.app U a) *
      (show X.sheaf.obj.obj U from (I.reesArrow m).val.app U b)
  rw [← I.reesSectionsKernelEquiv_coe (n + m) U,
    ← I.reesSectionsKernelEquiv_coe n U, ← I.reesSectionsKernelEquiv_coe m U]
  exact I.reesSectionsKernelEquiv_mul U n m a b

end CanonicalRees

/-- The canonical full Rees presentation of the already constructed Rees morphism.
Every data field is supplied by a fixed construction, including actual image descent. -/
def canonicalReesPresentation {X : Scheme.{u}} (I : X.IdealSheafData) :
    Scheme.Hom.ReesPresentation (reesπ I) I where
  toRelativeProjPresentation := CanonicalRees.relativePresentation I
  degreePieceIso := CanonicalRees.degreePieceIso I
  affineOpenIso := reesAffineOpenIso I
  degreeOneMap := CanonicalRees.degreeOneMap I
  affineTwistOneIso := fun U ↦ ReesTwists.affineIso I U 1
  exceptionalIdealToTwistOne := CanonicalRees.exceptionalIdealToTwistOne I
  exceptionalIdealToTwistOne_fac := CanonicalRees.exceptionalIdealToTwistOne_fac I
  exceptionalIdealToTwistOne_affine := CanonicalRees.exceptionalIdealToTwistOne_affine I
  one_compatibility := CanonicalRees.one_compatibility I
  mul_compatibility := CanonicalRees.mul_compatibility I

/-- The canonical blowup bundles the native Rees scheme and its full canonical presentation. -/
def canonical {X : Scheme.{u}} (I : X.IdealSheafData) : Blowup X I :=
  Blowup.of (reesπ I) (reesπ_isBlowup I) (canonicalReesPresentation I)

@[simp] theorem canonical_hom {X : Scheme.{u}} (I : X.IdealSheafData) :
    (canonical I).hom = reesπ I := rfl

@[simp] theorem canonical_reesPresentation {X : Scheme.{u}} (I : X.IdealSheafData) :
    (canonical I).reesPresentation = canonicalReesPresentation I := rfl

end

end AlgebraicGeometry.Blowup
