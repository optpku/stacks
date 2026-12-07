module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Rees
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.MathlibComparison
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization
public import ReasLib.RingTheory.ReesAlgebra.Grading.Decomposition
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Blowups as relative projective spectra

This file packages the Rees graded-algebra presentation of a blowup.  Besides identifying the
nonnegative graded pieces with powers of the center ideal sheaf, the presentation records that
the graded unit and multiplication are the canonical operations after inclusion in the
structure sheaf.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {X X' : Scheme.{u}} {I : X.IdealSheafData}

namespace Scheme.Hom

namespace ReesPresentation

/-- The map induced on top sections after restricting a module morphism along an open
immersion. -/
noncomputable abbrev restrictedMapOnTop
    {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    {M N : Z.Modules} (g : M ⟶ N) :
    Γ(Scheme.Modules.restrict M j, ⊤) → Γ(Scheme.Modules.restrict N j, ⊤) :=
  fun s ↦ (((Scheme.Modules.restrictFunctor j).map g).val.app (Opposite.op ⊤)).hom s

/-- The canonical first-twist section associated to a degree-one element of an affine Rees
algebra. -/
noncomputable def reesDegreeOneSection
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    Γ(Proj.AssociatedModule.twistingSheaf
      (ReesAlgebra.Grading.grade (I.ideal U)) 1, ⊤) :=
  Proj.AssociatedModule.degreeZeroToGlobalSections
    (ReesAlgebra.Grading.grade (I.ideal U))
    (GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading
        (ReesAlgebra.Grading.grade (I.ideal U))) 1)
    ⟨ReesAlgebra.Grading.degreeOne (I.ideal U) a, by
      simpa using ReesAlgebra.Grading.degreeOne_mem (I.ideal U) a⟩

end ReesPresentation

/-- A Rees presentation of a morphism consists of a relative projective-spectrum presentation
whose nonnegative degree pieces are the powers of an ideal sheaf, with unit and multiplication
agreeing with those of the structure sheaf after the canonical ideal inclusions. -/
structure ReesPresentation (f : X' ⟶ X) (I : X.IdealSheafData) where
  /-- The underlying presentation as a relative projective spectrum. -/
  toRelativeProjPresentation : RelativeProjPresentation f
  /-- The degree-`n` piece is canonically identified with the module represented by `I ^ n`. -/
  degreePieceIso : ∀ n : ℕ,
    toRelativeProjPresentation.degreePiece n ≅ (I ^ n).toModule
  /-- Over every affine open, the inverse image is canonically the projective spectrum of the
  Rees algebra of the corresponding ideal of sections. -/
  affineOpenIso : ∀ U : X.affineOpens,
    (f ⁻¹ᵁ (U : X.Opens)).toScheme ≅ Proj (ReesAlgebra.Grading.grade (I.ideal U))
  /-- The universal degree-one morphism from the pullback of the center ideal to the first
  relative twist. -/
  degreeOneMap :
    (Scheme.Modules.pullback f).obj I.toModule ⟶ toRelativeProjPresentation.twist 1
  /-- On an affine base open, the relative first twist agrees with the pullback of the canonical
  first twisting sheaf on the projective spectrum of the Rees algebra. -/
  affineTwistOneIso : ∀ U : X.affineOpens,
    (Scheme.Modules.pullback (affineOpenIso U).hom).obj
        (Proj.AssociatedModule.twistingSheaf
          (ReesAlgebra.Grading.grade (I.ideal U)) 1) ≅
      Scheme.Modules.restrict (toRelativeProjPresentation.twist 1)
        (f ⁻¹ᵁ (U : X.Opens)).ι
  /-- The canonical morphism from the inverse-image center ideal to the first relative twist. -/
  exceptionalIdealToTwistOne :
    (I.comap f).toModule ⟶ toRelativeProjPresentation.twist 1
  /-- Factoring the pulled-back center ideal through its image and then mapping to the first
  twist recovers the universal degree-one morphism. -/
  exceptionalIdealToTwistOne_fac :
    LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
        eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
          (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
      exceptionalIdealToTwistOne = degreeOneMap
  /-- On every affine Rees chart, the exceptional-ideal morphism sends a local lift of a center
  element to its canonical degree-one twisting-sheaf section. -/
  exceptionalIdealToTwistOne_affine :
    ∀ (U : X.affineOpens) (a : I.ideal U)
      (s : (Scheme.Modules.restrict
        ((Scheme.Modules.pullback f).obj I.toModule)
        (f ⁻¹ᵁ (U : X.Opens)).ι).val.obj (Opposite.op ⊤)),
      HEq
          ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : X.Opens)).ι
            (SheafOfModules.unit X'.ringCatSheaf) ⊤).hom
            (ReesPresentation.restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
              (LocallyRingedSpace.IdealSubobject.pullbackMap
                I.toSubobject f.toLRSHom) s))
          ((f.app (U : X.Opens)).hom a.1) →
        (ReesPresentation.restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
          (LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
            eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
              (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
            exceptionalIdealToTwistOne) s =
          ((affineTwistOneIso U).hom.val.app (Opposite.op ⊤)).hom
            ((Scheme.Modules.globalSectionsPullback (affineOpenIso U).hom
              (Proj.AssociatedModule.twistingSheaf
                (ReesAlgebra.Grading.grade (I.ideal U)) 1)).hom
              (ReesPresentation.reesDegreeOneSection I U a)))
  /-- The degree-zero unit becomes `1` after transport to `I ^ 0` and inclusion in the
  structure sheaf. -/
  one_compatibility :
    ∀ U : X.Opensᵒᵖ,
      SheafOfModules.unitSectionToRingSection U.unop
        (((I ^ 0).toSubobject.arrow.val.app U).hom
          (((degreePieceIso 0).hom.val.app U).hom
            (toRelativeProjPresentation.algebra.one U))) = 1
  /-- Homogeneous multiplication becomes multiplication in the structure sheaf after transport
  to ideal powers and the canonical ideal inclusions. -/
  mul_compatibility :
    ∀ (U : X.Opensᵒᵖ) (n m : ℕ)
      (a : (toRelativeProjPresentation.degreePiece n).val.obj U)
      (b : (toRelativeProjPresentation.degreePiece m).val.obj U),
      SheafOfModules.unitSectionToRingSection U.unop
          (((I ^ (n + m)).toSubobject.arrow.val.app U).hom
            (((degreePieceIso (n + m)).hom.val.app U).hom
              (toRelativeProjPresentation.algebra.mul
                U (Int.ofNat n) (Int.ofNat m) a b))) =
        SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ n).toSubobject.arrow.val.app U).hom
              (((degreePieceIso n).hom.val.app U).hom a)) *
          SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ m).toSubobject.arrow.val.app U).hom
              (((degreePieceIso m).hom.val.app U).hom b))

namespace ReesPresentation

/-- Construct a Rees presentation from a relative projective-spectrum presentation, its
degree-piece and affine-open identifications, and the compatibility of the graded unit and
multiplication. -/
def of (P : RelativeProjPresentation (X := X') (S := X) f)
    (e : ∀ n : ℕ, P.degreePiece n ≅ (I ^ n).toModule)
    (affineOpenIso : ∀ U : X.affineOpens,
      (f ⁻¹ᵁ (U : X.Opens)).toScheme ≅ Proj (ReesAlgebra.Grading.grade (I.ideal U)))
    (degreeOneMap : (Scheme.Modules.pullback f).obj I.toModule ⟶ P.twist 1)
    (affineTwistOneIso : ∀ U : X.affineOpens,
      (Scheme.Modules.pullback (affineOpenIso U).hom).obj
          (Proj.AssociatedModule.twistingSheaf
            (ReesAlgebra.Grading.grade (I.ideal U)) 1) ≅
        Scheme.Modules.restrict (P.twist 1) (f ⁻¹ᵁ (U : X.Opens)).ι)
    (exceptionalIdealToTwistOne : (I.comap f).toModule ⟶ P.twist 1)
    (exceptionalIdealToTwistOne_fac :
      LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
          eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
            (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
        exceptionalIdealToTwistOne = degreeOneMap)
    (exceptionalIdealToTwistOne_affine :
      ∀ (U : X.affineOpens) (a : I.ideal U)
        (s : (Scheme.Modules.restrict ((Scheme.Modules.pullback f).obj I.toModule)
          (f ⁻¹ᵁ (U : X.Opens)).ι).val.obj (Opposite.op ⊤)),
        HEq
            ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : X.Opens)).ι
              (SheafOfModules.unit X'.ringCatSheaf) ⊤).hom
              (restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
                (LocallyRingedSpace.IdealSubobject.pullbackMap
                  I.toSubobject f.toLRSHom) s))
            ((f.app (U : X.Opens)).hom a.1) →
          (restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
            (LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
              eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
                (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
              exceptionalIdealToTwistOne) s =
            ((affineTwistOneIso U).hom.val.app (Opposite.op ⊤)).hom
              ((Scheme.Modules.globalSectionsPullback (affineOpenIso U).hom
                (Proj.AssociatedModule.twistingSheaf
                  (ReesAlgebra.Grading.grade (I.ideal U)) 1)).hom
                (reesDegreeOneSection I U a))))
    (h_one : ∀ U : X.Opensᵒᵖ,
      SheafOfModules.unitSectionToRingSection U.unop
        (((I ^ 0).toSubobject.arrow.val.app U).hom
          (((e 0).hom.val.app U).hom (P.algebra.one U))) = 1)
    (h_mul : ∀ (U : X.Opensᵒᵖ) (n m : ℕ)
      (a : (P.degreePiece n).val.obj U) (b : (P.degreePiece m).val.obj U),
      SheafOfModules.unitSectionToRingSection U.unop
          (((I ^ (n + m)).toSubobject.arrow.val.app U).hom
            (((e (n + m)).hom.val.app U).hom
              (P.algebra.mul U (Int.ofNat n) (Int.ofNat m) a b))) =
        SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ n).toSubobject.arrow.val.app U).hom (((e n).hom.val.app U).hom a)) *
          SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ m).toSubobject.arrow.val.app U).hom (((e m).hom.val.app U).hom b))) :
    ReesPresentation f I where
  toRelativeProjPresentation := P
  degreePieceIso := e
  affineOpenIso := affineOpenIso
  degreeOneMap := degreeOneMap
  affineTwistOneIso := affineTwistOneIso
  exceptionalIdealToTwistOne := exceptionalIdealToTwistOne
  exceptionalIdealToTwistOne_fac := exceptionalIdealToTwistOne_fac
  exceptionalIdealToTwistOne_affine := exceptionalIdealToTwistOne_affine
  one_compatibility := h_one
  mul_compatibility := h_mul

/-- The unit, multiplication, exceptional-ideal factorization, and affine degree-one laws of a
Rees presentation hold simultaneously. -/
theorem spec (P : ReesPresentation f I) :
    (∀ U : X.Opensᵒᵖ,
      SheafOfModules.unitSectionToRingSection U.unop
        (((I ^ 0).toSubobject.arrow.val.app U).hom
          (((P.degreePieceIso 0).hom.val.app U).hom
            (P.toRelativeProjPresentation.algebra.one U))) = 1) ∧
    (∀ (U : X.Opensᵒᵖ) (n m : ℕ)
      (a : (P.toRelativeProjPresentation.degreePiece n).val.obj U)
      (b : (P.toRelativeProjPresentation.degreePiece m).val.obj U),
      SheafOfModules.unitSectionToRingSection U.unop
          (((I ^ (n + m)).toSubobject.arrow.val.app U).hom
            (((P.degreePieceIso (n + m)).hom.val.app U).hom
              (P.toRelativeProjPresentation.algebra.mul
                U (Int.ofNat n) (Int.ofNat m) a b))) =
        SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ n).toSubobject.arrow.val.app U).hom
              (((P.degreePieceIso n).hom.val.app U).hom a)) *
          SheafOfModules.unitSectionToRingSection U.unop
            (((I ^ m).toSubobject.arrow.val.app U).hom
              (((P.degreePieceIso m).hom.val.app U).hom b))) ∧
    (LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
          eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
            (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
        P.exceptionalIdealToTwistOne = P.degreeOneMap) ∧
    (∀ (U : X.affineOpens) (a : I.ideal U)
      (s : (Scheme.Modules.restrict ((Scheme.Modules.pullback f).obj I.toModule)
        (f ⁻¹ᵁ (U : X.Opens)).ι).val.obj (Opposite.op ⊤)),
      HEq
          ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : X.Opens)).ι
            (SheafOfModules.unit X'.ringCatSheaf) ⊤).hom
            (restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
              (LocallyRingedSpace.IdealSubobject.pullbackMap
                I.toSubobject f.toLRSHom) s))
          ((f.app (U : X.Opens)).hom a.1) →
        (restrictedMapOnTop (f ⁻¹ᵁ (U : X.Opens)).ι
          (LocallyRingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toLRSHom ≫
            eqToHom (congrArg (fun J : Scheme.IdealSubobject X' ↦ J.toModule)
              (Scheme.IdealSheafData.toSubobject_comap I f).symm) ≫
            P.exceptionalIdealToTwistOne) s =
          ((P.affineTwistOneIso U).hom.val.app (Opposite.op ⊤)).hom
            ((Scheme.Modules.globalSectionsPullback (P.affineOpenIso U).hom
              (Proj.AssociatedModule.twistingSheaf
                (ReesAlgebra.Grading.grade (I.ideal U)) 1)).hom
              (reesDegreeOneSection I U a)))) :=
  ⟨P.one_compatibility, P.mul_compatibility,
    P.exceptionalIdealToTwistOne_fac, P.exceptionalIdealToTwistOne_affine⟩

/-- A Rees presentation is the structure that supplies the blowup universal property.

This is kept as a named proposition so that constructions of a relative Proj/Rees presentation
can be connected explicitly to the `IsBlowup` interface without making a non-canonical
presentation a global instance.
-/
theorem isBlowup (P : ReesPresentation f I) : IsBlowup f I := sorry

end ReesPresentation

end Scheme.Hom

/-- A chosen blowup of `X` in the ideal sheaf `I`, carrying both its universal property and an
explicit Rees relative projective-spectrum presentation. -/
structure Blowup (X : Scheme.{u}) (I : X.IdealSheafData) extends Over X where
  /-- The structural morphism satisfies the blowup universal property for the center `I`. -/
  isBlowup : IsBlowup hom I
  /-- The structural morphism is explicitly presented by the Rees algebra of `I`. -/
  reesPresentation : Scheme.Hom.ReesPresentation hom I

namespace Blowup

/-! The explicit Rees schemes and their restrictions, before adding twisting-sheaf data.
This construction works for arbitrary quasi-coherent centers; finite type is unnecessary. -/
namespace ReesGluing

set_option backward.isDefEq.respectTransparency false

/-- The graded Rees algebra sheaf of the center. Its sections and products are the
kernel-section construction of ideal powers; quasi-coherence is a property of
`IdealSheafData`, rather than additional input to the blowup construction. -/
def algebra (I : X.IdealSheafData) :
    SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf :=
  letI := I.toModule_isQuasicoherent
  I.reesAlgebra

/-- The Rees algebra is ordinarily commutative, including its zero negative degrees. -/
instance algebra_isCommutative (I : X.IdealSheafData) : (algebra I).IsCommutative where
  mul_comm U n m a b := by
    cases n with
    | ofNat i =>
      cases m with
      | ofNat j =>
        have ext (p q : ℕ) (hpq : p = q)
            (x : (I.reesAlgebraObj p).val.obj U)
            (y : (I.reesAlgebraObj q).val.obj U)
            (hxy : (I.reesSectionsKernelEquiv p U x).1 =
              (I.reesSectionsKernelEquiv q U y).1) : HEq x y := by
          subst q
          apply heq_of_eq
          apply (I.reesSectionsKernelEquiv p U).injective
          exact Subtype.ext hxy
        exact ext (i + j) (j + i) (Nat.add_comm i j) _ _ (by
          rw (config := { transparency := .all }) [I.reesSectionsKernelEquiv_mul U i j a b,
            I.reesSectionsKernelEquiv_mul U j i b a]
          exact mul_comm _ _)
      | negSucc j =>
        change HEq (0 : (I.reesAlgebraObj _).val.obj U)
          (0 : (I.reesAlgebraObj _).val.obj U)
        exact (congr_arg_heq (fun k : ℤ ↦ (0 : (I.reesAlgebraObj k).val.obj U))
          (Int.add_comm _ _))
    | negSucc i =>
      cases m <;>
        exact (congr_arg_heq (fun k : ℤ ↦ (0 : (I.reesAlgebraObj k).val.obj U))
          (Int.add_comm _ _))

/-- All pieces of the actual Rees algebra are quasi-coherent. -/
theorem algebra_isQuasicoherent (I : X.IdealSheafData) : (algebra I).IsQuasicoherent := by
  letI := I.toModule_isQuasicoherent
  intro n
  exact I.reesAlgebra_obj_isQuasicoherent n

/-- The degreewise affine section model sends a section of `I^n` to its
monomial in the actual polynomial Rees algebra. Both directions are explicit. -/
def sectionModel (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) :
    ((algebra I) n).val.obj (Opposite.op (U : X.Opens)) ≃+
      ReesAlgebra.Grading.grade (I.ideal U) n :=
  ((I.reesSectionsEquiv n U).trans
    (ReesAlgebra.Grading.coefficientEquiv (I.ideal U) n).symm).toAddEquiv

/-- The polynomial represented by a homogeneous section is its coefficient monomial. -/
theorem sectionModel_coe (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (a : ((algebra I) n).val.obj (Opposite.op (U : X.Opens))) :
    ((sectionModel I U n a).1 : Polynomial Γ(X, (U : X.Opens))) =
      Polynomial.monomial n (I.reesSectionsEquiv n U a).1 := rfl

/-- The affine section model preserves the unit and every nonnegative homogeneous
product, so these are models of the Rees algebra sheaf, not arbitrary graded rings. -/
theorem sectionModel_isAffineOpenSectionModel (I : X.IdealSheafData)
    (U : X.affineOpens) :
    AffineOpenSectionProj.IsAffineOpenSectionModel
      (ReesAlgebra.Grading.grade (I.ideal U)) (algebra I) U (sectionModel I U) := by
  constructor
  · apply Subtype.ext
    apply Subtype.ext
    change Polynomial.monomial 0
      (I.reesSectionsEquiv 0 U (I.reesAlgebraOne (Opposite.op U.1))).1 = 1
    rw [I.reesSectionsEquiv_one U]
    exact Polynomial.monomial_zero_one
  · intro n m a b
    apply heq_of_eq
    apply (sectionModel I U (n + m)).injective
    rw (config := { transparency := .all }) [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.monomial (n + m)
      (I.reesSectionsEquiv (n + m) U (I.reesAlgebraMulOfNat _ n m a b)).1 =
        Polynomial.monomial n (I.reesSectionsEquiv n U a).1 *
          Polynomial.monomial m (I.reesSectionsEquiv m U b).1
    rw [I.reesSectionsEquiv_mul U n m a b]
    exact (Polynomial.monomial_mul_monomial n m _ _).symm

/-- Restriction acts on a Rees polynomial by restricting each coefficient. -/
def sectionRestrict (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) :
    ReesAlgebra.Grading.grade (I.ideal V) →+*ᵍ ReesAlgebra.Grading.grade (I.ideal U) :=
  ReesAlgebra.Grading.gradedMap (X.presheaf.map (homOfLE h).op).hom
    (I.ideal V) (I.ideal U) (I.ideal_le_comap_ideal h)

/-- The coefficient restriction used for gluing is exactly restriction in the
Rees algebra sheaf under the specified affine section identifications. -/
theorem sectionModel_restrict (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (n : ℕ)
    (a : ((algebra I) n).val.obj (Opposite.op (V : X.Opens))) :
    sectionModel I U n ((((algebra I) n).val.map (homOfLE (show (U : X.Opens) ≤ (V : X.Opens) from h)).op).hom a) =
      (sectionRestrict I h).gradedAddHom n (sectionModel I V n a) := by
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.monomial n
    (I.reesSectionsEquiv n U
      ((((algebra I) n).val.map (homOfLE (show (U : X.Opens) ≤ (V : X.Opens) from h)).op).hom a)).1 =
    Polynomial.map (X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (V : X.Opens) from h)).op).hom
      (Polynomial.monomial n (I.reesSectionsEquiv n V a).1)
  rw (config := { transparency := .all }) [I.reesSectionsEquiv_map n (homOfLE (show (U : X.Opens) ≤ (V : X.Opens) from h)).op a, Polynomial.map_monomial]

/-- Restriction compatibility in the form consumed by the general relative-Proj owner. -/
theorem sectionRestrict_spec (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (n : ℕ) (a : ReesAlgebra.Grading.grade (I.ideal V) n) :
    sectionModel I U n
        ((((algebra I) n).val.map (homOfLE (show (U : X.Opens) ≤ (V : X.Opens) from h)).op).hom ((sectionModel I V n).symm a)) =
      (sectionRestrict I h).gradedAddHom n a := by
  rw [sectionModel_restrict, AddEquiv.apply_symm_apply]

open Polynomial ReesAlgebra.Grading in
/-- Restriction to an affine open generates the target irrelevant ideal.
This is the localization property of the powers of a quasi-coherent ideal. -/
theorem irrelevant_le_map_sectionRestrict (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal U)) ≤
      (HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal V))).map
        (sectionRestrict I h) := by
  let uv : (U : X.Opens) ⟶ (V : X.Opens) := homOfLE h
  let f := (X.presheaf.map uv.op).hom
  let A := I.ideal V
  let B := I.ideal U
  have hAB : A ≤ Ideal.comap f B := I.ideal_le_comap_ideal h
  have hB : A.map f = B := I.map_ideal h
  change HomogeneousIdeal.irrelevant (grade B) ≤
    (HomogeneousIdeal.irrelevant (grade A)).map (gradedMap f A B hAB)
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn x hx
  obtain ⟨a, rfl⟩ := hx
  have ha : a.1 ∈ (A ^ n).map f := by
    rw [Ideal.map_pow, hB]
    exact a.2
  let K := ((HomogeneousIdeal.irrelevant (grade A)).map (gradedMap f A B hAB)).toIdeal
  suffices h : ∀ (c : Γ(X, (U : X.Opens))) (hc : c ∈ (A ^ n).map f),
      ∀ (hcJ : c ∈ B ^ n), linear B n ⟨c, hcJ⟩ ∈ K from
    h a.1 ha a.2
  intro c hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
      obtain ⟨b, hb, rfl⟩ := hc
      intro hcJ
      have he : linear B n ⟨f b, hcJ⟩ =
          gradedMap f A B hAB (linear A n ⟨b, hb⟩) := by
        apply Subtype.ext
        exact (Polynomial.map_monomial f).symm
      rw [he]
      exact Ideal.mem_map_of_mem (gradedMap f A B hAB).toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem (grade A) hn (grade_monomial A n ⟨b, hb⟩))
  | zero =>
      intro hcJ
      have he : linear B n ⟨0, hcJ⟩ = 0 := by
        apply Subtype.ext
        exact map_zero (monomial n)
      rw [he]
      exact K.zero_mem
  | add c d hc hd ihc ihd =>
      intro hcJ
      have hcJ' : c ∈ B ^ n := by
        change c ∈ (A ^ n).map f at hc
        simpa [Ideal.map_pow, hB] using hc
      have hdJ' : d ∈ B ^ n := by
        change d ∈ (A ^ n).map f at hd
        simpa [Ideal.map_pow, hB] using hd
      have he : linear B n ⟨c + d, hcJ⟩ =
          linear B n ⟨c, hcJ'⟩ + linear B n ⟨d, hdJ'⟩ := by
        apply Subtype.ext
        exact map_add (monomial n) c d
      rw [he]
      exact K.add_mem (ihc hcJ') (ihd hdJ')
  | smul r c hc ih =>
      intro hcJ
      have hcJ' : c ∈ B ^ n := by
        change c ∈ (A ^ n).map f at hc
        simpa [Ideal.map_pow, hB] using hc
      have he : linear B n ⟨r • c, hcJ⟩ =
          algebraMap (Γ(X, (U : X.Opens))) (reesAlgebra B) r * linear B n ⟨c, hcJ'⟩ := by
        apply Subtype.ext
        change monomial n (r * c) = C r * monomial n c
        simp
      rw [he]
      exact K.mul_mem_left _ (ih hcJ')

/-- The actual morphism of projective spectra induced by coefficient restriction. -/
def transition (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) :
    Proj (ReesAlgebra.Grading.grade (I.ideal U)) ⟶
      Proj (ReesAlgebra.Grading.grade (I.ideal V)) :=
  Proj.map (sectionRestrict I h) (irrelevant_le_map_sectionRestrict I h)

/-- On homogeneous affine charts, transition maps are the Spec maps of homogeneous
localization of the coefficient restriction. -/
theorem awayι_transition (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V)
    {n : ℕ} (hn : 0 < n) (a : reesAlgebra (I.ideal V))
    (ha : a ∈ ReesAlgebra.Grading.grade (I.ideal V) n) :
    Proj.awayι (ReesAlgebra.Grading.grade (I.ideal U)) (sectionRestrict I h a)
        ((sectionRestrict I h).2 ha) hn ≫ transition I h =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (sectionRestrict I h) a)) ≫
        Proj.awayι (ReesAlgebra.Grading.grade (I.ideal V)) a ha hn :=
  Proj.awayι_comp_map (sectionRestrict I h) (irrelevant_le_map_sectionRestrict I h) hn a ha

/-- The structural map of the affine Rees model comes from its degree-zero scalars. -/
def toAffineOpen (I : X.IdealSheafData) (U : X.affineOpens) :
    Proj (ReesAlgebra.Grading.grade (I.ideal U)) ⟶ (U : X.Opens).toScheme :=
  Proj.toSpecZero (ReesAlgebra.Grading.grade (I.ideal U)) ≫
    Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) ≫
      U.2.isoSpec.inv

/-- The standard degree-one affine chart of an affine Rees model. -/
def standardChartι (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    Spec (.of (affineBlowupChart (I.ideal U) a)) ⟶
      Proj (ReesAlgebra.Grading.grade (I.ideal U)) :=
  Proj.awayι _ _ (ReesAlgebra.Grading.degreeOne_mem (I.ideal U) a) Nat.zero_lt_one

/-- The standard chart lies over the base via the actual coefficient homomorphism. -/
theorem standardChartι_over (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    standardChartι I U a ≫ toAffineOpen I U =
      Spec.map (CommRingCat.ofHom (AffineBlowupChart.algebraMap (I.ideal U) a)) ≫
        U.2.isoSpec.inv := by
  simp only [standardChartι, toAffineOpen, ← Category.assoc, Proj.awayι_toSpecZero]
  rw [← Spec.map_comp]
  rfl

/-- The specified lift to the standard affine chart when the extended center is
principal with the indicated regular generator. -/
def standardChartLift {B : Type u} [CommRing B]
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (f : Γ(X, (U : X.Opens)) →+* B)
    (hI : Ideal.map f (I.ideal U) = Ideal.span {f a.1})
    (ha : IsRegular (f a.1)) :
    Spec (.of B) ⟶ Spec (.of (affineBlowupChart (I.ideal U) a)) :=
  Spec.map (CommRingCat.ofHom (AffineBlowupChart.liftOfPrincipal (I.ideal U) a f hI ha))

/-- The specified affine-chart lift lies over the given morphism to the base. -/
theorem standardChartLift_over {B : Type u} [CommRing B]
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (f : Γ(X, (U : X.Opens)) →+* B)
    (hI : Ideal.map f (I.ideal U) = Ideal.span {f a.1})
    (ha : IsRegular (f a.1)) :
    standardChartLift I U a f hI ha ≫ standardChartι I U a ≫ toAffineOpen I U =
      Spec.map (CommRingCat.ofHom f) ≫ U.2.isoSpec.inv := by
  rw [standardChartι_over]
  unfold standardChartLift
  rw [← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (AffineBlowupChart.algebraMap (I.ideal U) a) ≫
      CommRingCat.ofHom (AffineBlowupChart.liftOfPrincipal (I.ideal U) a f hI ha) =
        CommRingCat.ofHom f := by
    ext r
    exact AffineBlowupChart.liftOfPrincipal_algebraMap (I.ideal U) a f hI ha r
  rw [h]

/-- Coordinate certificate for the inverse-image center on a standard Rees chart:
the extended ideal has the displayed generator, and multiplication by it is injective.
Together with `standardChartι_over`, this uses the structural map of the actual Proj chart. -/
theorem standardChart_centerEquations (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    Ideal.map (AffineBlowupChart.algebraMap (I.ideal U) a) (I.ideal U) =
        Ideal.span {AffineBlowupChart.algebraMap (I.ideal U) a a.1} ∧
      Function.Injective (fun x : affineBlowupChart (I.ideal U) a ↦
        AffineBlowupChart.algebraMap (I.ideal U) a a.1 * x) :=
  ⟨AffineBlowupChart.map_ideal_eq_span_parameter (I.ideal U) a,
    (AffineBlowupChart.parameter_isRegular (I.ideal U) a).left⟩

/-- The principal regular-parameter certificate on the coordinate ring of a standard Rees
chart. The inverse-image ideal-sheaf identification is a separate assertion. -/
theorem standardChart_center_isEffectiveCartier (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    Ideal.map (AffineBlowupChart.algebraMap (I.ideal U) a) (I.ideal U) =
        Ideal.span {AffineBlowupChart.algebraMap (I.ideal U) a a.1} ∧
      IsRegular (AffineBlowupChart.algebraMap (I.ideal U) a a.1) :=
  AffineBlowupChart.extendedCenter_isEffectiveCartier (I.ideal U) a

/-- On affine schemes, inverse-image ideal sheaves give the extension of the ideal of global
sections. This follows from the pullback/pushforward Galois connection. -/
theorem affineComap_ideal_top {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (D : T.IdealSheafData)
    (f : S ⟶ T) :
    (D.comap f).ideal ⟨⊤, isAffineOpen_top S⟩ =
      Ideal.map f.appTop.hom (D.ideal ⟨⊤, isAffineOpen_top T⟩) := by
  apply le_antisymm
  · let E : S.IdealSheafData := Scheme.IdealSheafData.ofIdealTop
      (Ideal.map f.appTop.hom (D.ideal ⟨⊤, isAffineOpen_top T⟩))
    have he : D.comap f ≤ E := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      simpa [E, Scheme.Hom.appTop] using
        (Ideal.le_comap_map : D.ideal ⟨⊤, isAffineOpen_top T⟩ ≤
          Ideal.comap f.appTop.hom (Ideal.map f.appTop.hom (D.ideal ⟨⊤, isAffineOpen_top T⟩)))
    simpa [E] using he ⟨⊤, isAffineOpen_top S⟩
  · rw [Ideal.map_le_iff_le_comap]
    have he := (D.le_map_comap f) ⟨⊤, isAffineOpen_top T⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at he
    simpa [Scheme.Hom.appTop] using he
/-- Restricting the center to an affine base open transports its ideal by the canonical
global-section isomorphism of that open subscheme. -/
theorem restrictCenter_ideal_top {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    (I.comap (U : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.comap (U : X.Opens).topIso.hom.hom (I.ideal U) := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  change I.ideal ⟨(U : X.Opens).ι ''ᵁ ⊤, _⟩ = _
  have transport {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
      (e : V = W) :
      (I.ideal ⟨V, hV⟩).comap (X.presheaf.map (eqToHom e).op).hom = I.ideal ⟨W, hW⟩ := by
    subst e
    simp only [eqToHom_refl, op_id]
    rw [X.presheaf.map_id]
    rfl
  exact (transport U.2 _ (U : X.Opens).ι_image_top.symm).symm


/-- The actual inverse-image center on an affine scheme over a base affine open has the
extended ideal, transported through the canonical global sections of its spectrum. -/
theorem affineChart_inverseImageCenter_ideal {X : Scheme.{u}} {A : Type u} [CommRing A]
    (I : X.IdealSheafData) (U : X.affineOpens) (φ : Γ(X, (U : X.Opens)) →+* A) :
    (I.comap ((Spec.map (CommRingCat.ofHom φ) ≫ U.2.isoSpec.inv) ≫ (U : X.Opens).ι)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom (Ideal.map φ (I.ideal U)) := by
  let f := Spec.map (CommRingCat.ofHom φ) ≫ U.2.isoSpec.inv
  rw [Scheme.IdealSheafData.comap_comp I f (U : X.Opens).ι]
  rw [affineComap_ideal_top (I.comap (U : X.Opens).ι) f, restrictCenter_ideal_top I U]
  have hm : Ideal.comap (U : X.Opens).topIso.hom.hom (I.ideal U) =
      Ideal.map (U : X.Opens).topIso.inv.hom (I.ideal U) :=
    (Ideal.map_symm (U : X.Opens).topIso.commRingCatIsoToRingEquiv).symm
  rw [hm]
  change Ideal.map f.appTop.hom (Ideal.map (U : X.Opens).topIso.inv.hom (I.ideal U)) = _
  have hc : (U : X.Opens).topIso.inv ≫ f.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of A)).inv := by
    dsimp only [f]
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [Ideal.map_map, ← CommRingCat.hom_comp, hc, CommRingCat.hom_comp,
    ← Ideal.map_map]
  rfl

/-- A principal extended center gives the displayed principal ideal of the actual
inverse-image ideal sheaf on the affine chart. -/
theorem affineChart_inverseImageCenter_ideal_of_principal {X : Scheme.{u}} {A : Type u} [CommRing A]
    (I : X.IdealSheafData) (U : X.affineOpens) (φ : Γ(X, (U : X.Opens)) →+* A)
    (t : A) (hI : Ideal.map φ (I.ideal U) = Ideal.span {t}) :
    (I.comap ((Spec.map (CommRingCat.ofHom φ) ≫ U.2.isoSpec.inv) ≫ (U : X.Opens).ι)).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (.of A)).inv.hom t} := by
  rw [affineChart_inverseImageCenter_ideal I U φ, hI]
  simp only [Ideal.map_span, Set.image_singleton]

/-- A regular principal extended ideal gives an affine-local nonzerodivisor generator
for the actual inverse-image center. No domain or finiteness hypothesis is needed. -/
theorem affineChart_inverseImageCenter_affineLocal {X : Scheme.{u}} {A : Type u} [CommRing A]
    (I : X.IdealSheafData) (U : X.affineOpens) (φ : Γ(X, (U : X.Opens)) →+* A)
    (t : A) (hI : Ideal.map φ (I.ideal U) = Ideal.span {t}) (ht : IsRegular t) :
    Scheme.IdealSheafData.AffineLocalNonZeroDivisorGenerator
      (I.comap ((Spec.map (CommRingCat.ofHom φ) ≫ U.2.isoSpec.inv) ≫ (U : X.Opens).ι)) := by
  intro x hx
  refine ⟨⟨⊤, isAffineOpen_top _⟩, by trivial, (Scheme.ΓSpecIso (.of A)).inv.hom t, ?_, ?_⟩
  · let e := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
    change e t ∈ nonZeroDivisors _
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact Submonoid.mem_map.mpr ⟨t, isRegular_iff_mem_nonZeroDivisors.mp ht, rfl⟩
  · exact affineChart_inverseImageCenter_ideal_of_principal I U φ t hI

/-- The standard Rees chart maps to the ambient base by the coefficient homomorphism
and the canonical affine-open identification. -/
theorem standardChart_toBase {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    standardChartι I U a ≫ toAffineOpen I U ≫ (U : X.Opens).ι =
      (Spec.map (CommRingCat.ofHom (AffineBlowupChart.algebraMap (I.ideal U) a)) ≫
        U.2.isoSpec.inv) ≫ (U : X.Opens).ι :=
  (Category.assoc _ _ _).symm.trans (congrArg
    (fun k : Spec (.of (affineBlowupChart (I.ideal U) a)) ⟶ (U : X.Opens).toScheme ↦
      k ≫ (U : X.Opens).ι) (standardChartι_over I U a))

/-- The actual inverse-image center on a standard Proj chart is generated by the
canonical section corresponding to the Rees chart parameter. -/
theorem standardChart_inverseImageCenter_ideal {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    (I.comap (standardChartι I U a ≫ toAffineOpen I U ≫ (U : X.Opens).ι)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (.of (affineBlowupChart (I.ideal U) a))).inv.hom
        (AffineBlowupChart.algebraMap (I.ideal U) a a.1)} := by
  have h := affineChart_inverseImageCenter_ideal_of_principal I U (AffineBlowupChart.algebraMap (I.ideal U) a)
    (AffineBlowupChart.algebraMap (I.ideal U) a a.1)
    (AffineBlowupChart.map_ideal_eq_span_parameter (I.ideal U) a)
  exact (congrArg
    (fun g : Spec (.of (affineBlowupChart (I.ideal U) a)) ⟶ X ↦
      (I.comap g).ideal ⟨⊤, isAffineOpen_top _⟩)
    (standardChart_toBase I U a)).trans h

/-- The actual inverse-image center on a standard Proj chart has an affine-local
nonzerodivisor generator, furnished by the chart parameter. -/
theorem standardChart_inverseImageCenter_affineLocal {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    Scheme.IdealSheafData.AffineLocalNonZeroDivisorGenerator
      (I.comap (standardChartι I U a ≫ toAffineOpen I U ≫ (U : X.Opens).ι)) := by
  have h := affineChart_inverseImageCenter_affineLocal I U (AffineBlowupChart.algebraMap (I.ideal U) a)
    (AffineBlowupChart.algebraMap (I.ideal U) a a.1)
    (AffineBlowupChart.map_ideal_eq_span_parameter (I.ideal U) a)
    (AffineBlowupChart.parameter_isRegular (I.ideal U) a)
  exact (standardChart_toBase I U a).symm ▸ h

/-- The inverse-image center on each standard affine Rees chart is an effective Cartier
divisor. This uses the affine-local criterion, independently of either IsBlowup theorem. -/
theorem standardChart_inverseImageCenter_isEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (a : I.ideal U) :
    IsEffectiveCartierDivisor
      (I.comap (standardChartι I U a ≫ toAffineOpen I U ≫ (U : X.Opens).ι)).subschemeι :=
  Scheme.IdealSheafData.isEffectiveCartierDivisor_of_affineLocal_nonZeroDivisorGenerator _
    (standardChart_inverseImageCenter_affineLocal I U a)

/-- The scalar map furnished by the section model is precisely the Rees degree-zero map. -/
theorem sectionModel_degreeZeroStructureMap (I : X.IdealSheafData) (U : X.affineOpens) :
    AffineOpenSectionProj.degreeZeroStructureMap
        (ReesAlgebra.Grading.grade (I.ideal U)) (algebra I) U (sectionModel I U)
        (sectionModel_isAffineOpenSectionModel I U) =
      ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U) := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.monomial 0
    (I.reesSectionsEquiv 0 U (r • I.reesAlgebraOne (Opposite.op U.1))).1 =
      Polynomial.C r
  rw [(I.reesSectionsEquiv 0 U).map_smul]
  change Polynomial.monomial 0
    (r * (I.reesSectionsEquiv 0 U (I.reesAlgebraOne (Opposite.op U.1))).1) = _
  rw [I.reesSectionsEquiv_one U, mul_one]
  exact Polynomial.monomial_zero_left (a := r)

/-- The general relative-Proj section model gives the specified affine Rees structure map. -/
theorem sectionModel_toAffineOpen (I : X.IdealSheafData) (U : X.affineOpens) :
    AffineOpenSectionProj.toAffineOpen
        (ReesAlgebra.Grading.grade (I.ideal U)) (algebra I) U (sectionModel I U)
        (sectionModel_isAffineOpenSectionModel I U) = toAffineOpen I U := by
  unfold AffineOpenSectionProj.toAffineOpen toAffineOpen
  rw [sectionModel_degreeZeroStructureMap]

/-- The affine Rees models form cartesian squares along inclusions of affine opens. -/
theorem isPullback_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    CategoryTheory.IsPullback (transition I h) (toAffineOpen I U) (toAffineOpen I V)
      (X.homOfLE h) := by
  have hp := AffineOpenSectionProj.isPullback
    (ReesAlgebra.Grading.grade (I.ideal U)) (ReesAlgebra.Grading.grade (I.ideal V))
    h (algebra I) (algebra_isQuasicoherent I) (sectionModel I U) (sectionModel I V)
    (sectionModel_isAffineOpenSectionModel I U) (sectionModel_isAffineOpenSectionModel I V)
    (sectionRestrict I h) (sectionRestrict_spec I h)
  dsimp only at hp
  rw [projMapOnTarget_eq_mathlibMap (sectionRestrict I h)
      (irrelevant_le_map_sectionRestrict I h), sectionModel_toAffineOpen,
    sectionModel_toAffineOpen] at hp
  exact hp

/-- Coefficient restrictions compose, hence so do the induced projective-spectrum maps. -/
theorem sectionRestrict_comp (I : X.IdealSheafData)
    {U V W : X.affineOpens} (h : U ≤ V) (k : V ≤ W) :
    sectionRestrict I (h.trans k) = (sectionRestrict I h).comp (sectionRestrict I k) := by
  let uv : (U : X.Opens) ⟶ (V : X.Opens) := homOfLE h
  let vw : (V : X.Opens) ⟶ (W : X.Opens) := homOfLE k
  have hr : (X.presheaf.map (uv ≫ vw).op).hom =
      (X.presheaf.map uv.op).hom.comp (X.presheaf.map vw.op).hom := by
    rw [op_comp, Functor.map_comp]
    rfl
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change Polynomial.map (X.presheaf.map (uv ≫ vw).op).hom x.1 =
    Polynomial.map (X.presheaf.map uv.op).hom
      (Polynomial.map (X.presheaf.map vw.op).hom x.1)
  rw [Polynomial.map_map, hr]

/-- The induced projective-spectrum restrictions compose. -/
theorem transition_comp (I : X.IdealSheafData)
    {U V W : X.affineOpens} (h : U ≤ V) (k : V ≤ W) :
    transition I (h.trans k) = transition I h ≫ transition I k := by
  have map_congr
      (f g : ReesAlgebra.Grading.grade (I.ideal W) →+*ᵍ
        ReesAlgebra.Grading.grade (I.ideal U))
      (hf : HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal U)) ≤
        (HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal W))).map f)
      (hg : HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal U)) ≤
        (HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal W))).map g)
      (e : f = g) : Proj.map f hf = Proj.map g hg := by
    cases e
    rfl
  exact (map_congr _ _ _ _ (sectionRestrict_comp I h k)).trans
    (Proj.map_comp (sectionRestrict I k) (sectionRestrict I h)
      (irrelevant_le_map_sectionRestrict I k) (irrelevant_le_map_sectionRestrict I h))

/-- Restriction along the identity fixes every coefficient. -/
theorem sectionRestrict_id (I : X.IdealSheafData) (U : X.affineOpens) :
    sectionRestrict I (le_refl U) = GradedRingHom.id _ := by
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change Polynomial.map (X.presheaf.map (𝟙 (U : X.Opens)).op).hom x.1 = x.1
  simp

/-- Transitions along identity inclusions are identity maps. -/
theorem transition_id (I : X.IdealSheafData) (U : X.affineOpens) :
    transition I (le_refl U) = 𝟙 _ := by
  simpa only [transition, sectionRestrict_id] using
    (Proj.map_id (𝒜 := ReesAlgebra.Grading.grade (I.ideal U)))

/-- The native relative-gluing diagram consists of the actual affine Rees projective spectra. -/
@[implicit_reducible] def nativeData (I : X.IdealSheafData) : X.directedAffineCover.RelativeGluingData where
  functor :=
    { obj := fun U ↦ Proj (ReesAlgebra.Grading.grade (I.ideal U))
      map := fun h ↦ transition I (leOfHom h)
      map_id := transition_id I
      map_comp := fun h k ↦ transition_comp I (leOfHom h) (leOfHom k) }
  natTrans :=
    { app := toAffineOpen I
      naturality := fun U V h ↦ by
        change transition I (leOfHom h) ≫ toAffineOpen I V =
          toAffineOpen I U ≫ Scheme.Cover.trans X.directedAffineCover h
        rw [← homOfLE_leOfHom h, Scheme.directedAffineCover_trans]
        exact (isPullback_transition I (leOfHom h)).w }
  equifibered := fun {U V} h ↦ by
    change CategoryTheory.IsPullback (transition I (leOfHom h))
      (toAffineOpen I U) (toAffineOpen I V) (Scheme.Cover.trans X.directedAffineCover h)
    rw [← homOfLE_leOfHom h, Scheme.directedAffineCover_trans]
    exact isPullback_transition I (leOfHom h)

/-- The basis-indexed form of the native Rees diagram, with the same explicit local maps. -/
@[implicit_reducible] def basisData (I : X.IdealSheafData) :
    Scheme.BasisSchemeGluing.{u, u} X where
  ι := X.affineOpens
  U U := U
  isBasis := by
    rw [Subtype.range_coe]
    exact X.isBasis_affineOpens
  X U := Proj (ReesAlgebra.Grading.grade (I.ideal U))
  f := toAffineOpen I
  rho {U V} h := transition I h
  isPullback_rho {U V} h := isPullback_transition I h
  cocycle {U V W} h k := transition_comp I h k

/-- Relative Proj gluing data for the actual Rees algebra sheaf. The affine
rings, degreewise section equivalences, and restrictions are the explicit ones above. -/
@[implicit_reducible] def relativeProjData (I : X.IdealSheafData) :
    Scheme.BasisSchemeGluing.{u, u} X :=
  Scheme.relativeProjGluingData (algebra I) (algebra_isQuasicoherent I)
    (fun U ↦ reesAlgebra (I.ideal U))
    (fun U ↦ Submodule Γ(X, (U : X.Opens)) (reesAlgebra (I.ideal U)))
    (fun U ↦ ReesAlgebra.Grading.grade (I.ideal U)) (sectionModel I)
    (sectionModel_isAffineOpenSectionModel I) (fun {_ _} h ↦ sectionRestrict I h)
    (fun {_ _} h ↦ sectionRestrict_spec I h)

/-- Coefficient restriction has full natural Proj domain. -/
theorem transitionDomain_eq_top (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) : projMapDomain (sectionRestrict I h) = ⊤ :=
  projMapDomain_eq_top_of_mathlibMap_hyp _ (irrelevant_le_map_sectionRestrict I h)

/-- The full-domain fraction map agrees with mathlib's map for the same graded homomorphism.
Keeping this comparison general avoids unfolding the concrete Rees coefficient rings. -/
theorem fractionFullMap_eq_mathlibMap
    {R R' A B : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R' B]
    {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R' B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    (hTop : projMapDomain φ = ⊤) :
    Proj.AssociatedModule.GradedMap.fullMap.{u, u, u} φ hTop = Proj.map φ hf := by
  dsimp only [Proj.AssociatedModule.GradedMap.fullMap]
  rw [← Category.assoc]
  exact projMapOnTarget_eq_mathlibMap φ hf hTop

/-- The fraction-map owner and the native Rees transition have the same scheme map. -/
theorem fullMap_eq_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    Proj.AssociatedModule.GradedMap.fullMap.{u, u, u}
        (R := Γ(X, (V : X.Opens))) (R' := Γ(X, (U : X.Opens)))
        (𝒜 := ReesAlgebra.Grading.grade (I.ideal V))
        (ℬ := ReesAlgebra.Grading.grade (I.ideal U))
        (sectionRestrict I h) (transitionDomain_eq_top I h) = transition I h := by
  unfold transition
  exact fractionFullMap_eq_mathlibMap
    (R := Γ(X, (V : X.Opens))) (R' := Γ(X, (U : X.Opens)))
    (𝒜 := ReesAlgebra.Grading.grade (I.ideal V))
    (ℬ := ReesAlgebra.Grading.grade (I.ideal U))
    (sectionRestrict I h) (irrelevant_le_map_sectionRestrict I h)
    (transitionDomain_eq_top I h)

/-- The twist transition is the actual homogeneous-fraction map, transported along the
equality with the native Rees transition. No absolute twist presentation is supplied. -/
def twistTransitionMap (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (n : ℤ) :
    (Scheme.Modules.pullback (transition I h)).obj
        (Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal V)) n) ⟶
      Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) n :=
  (Scheme.Modules.pullbackCongr (fullMap_eq_transition I h).symm).hom.app _ ≫
    Proj.AssociatedModule.GradedMap.hom.{u, u, u}
      (R := Γ(X, (V : X.Opens))) (R' := Γ(X, (U : X.Opens)))
      (𝒜 := ReesAlgebra.Grading.grade (I.ideal V))
      (ℬ := ReesAlgebra.Grading.grade (I.ideal U))
      (sectionRestrict I h) (transitionDomain_eq_top I h) n

/-- Quasi-coherent coefficient localization makes this specified fraction map invertible.
This is an obligation about the canonical forward map, not the existence of an arbitrary iso. -/
theorem twistTransitionMap_isIso (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (n : ℤ) : IsIso (twistTransitionMap I h n) := sorry

/-- The inverse is the unique inverse of the specified homogeneous-fraction map. -/
def twistTransition (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (n : ℤ) :
    (Scheme.Modules.pullback (transition I h)).obj
        (Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal V)) n) ≅
      Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) n := by
  letI := twistTransitionMap_isIso I h n
  exact asIso (twistTransitionMap I h n)

/-- Quasi-coherence of an actual Serre twist, with the underlying module explicit. -/
theorem canonicalTwist_isQuasicoherent
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (n : ℤ) :
    (Proj.AssociatedModule.twistingSheaf 𝒜 n).IsQuasicoherent :=
  Proj.AssociatedModule.CanonicalAlgebra.algebra_isQuasicoherent 𝒜 n

/-- The actual local twist, typed over the basis diagram before assembling descent data. -/
def basisTwist (I : X.IdealSheafData) (n : ℤ) (U : (basisData I).ι) :
    ((basisData I).X U).Modules :=
  Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) n

/-- Quasi-coherence in the local basis coordinates. -/
theorem basisTwist_isQuasicoherent (I : X.IdealSheafData) (n : ℤ)
    (U : (basisData I).ι) : (basisTwist I n U).IsQuasicoherent :=
  canonicalTwist_isQuasicoherent (ReesAlgebra.Grading.grade (I.ideal U)) n

/-- The specified fraction transition in local basis coordinates. -/
def basisTwistTransition (I : X.IdealSheafData) (n : ℤ)
    {U V : (basisData I).ι} (h : (basisData I).U U ≤ (basisData I).U V) :
    (Scheme.Modules.pullback ((basisData I).rho h)).obj (basisTwist I n V) ≅
      basisTwist I n U := twistTransition I h n

/-- The fraction transition cocycle in local basis coordinates. -/
theorem twistTransition_cocycle (I : X.IdealSheafData) (n : ℤ)
    {U V W : (basisData I).ι}
    (h : (basisData I).U U ≤ (basisData I).U V)
    (k : (basisData I).U V ≤ (basisData I).U W) :
    (Scheme.Modules.pullbackCongr ((basisData I).cocycle h k)).hom.app (basisTwist I n W) ≫
      (Scheme.Modules.pullbackComp ((basisData I).rho h) ((basisData I).rho k)).inv.app
        (basisTwist I n W) ≫
      (Scheme.Modules.pullback ((basisData I).rho h)).map (basisTwistTransition I n k).hom ≫
      (basisTwistTransition I n h).hom = (basisTwistTransition I n (h.trans k)).hom := sorry

/-- Actual descent data for every integral Serre twist of the affine Rees models. -/
@[implicit_reducible] def twistGluingData (I : X.IdealSheafData) (n : ℤ) :
    Scheme.Modules.BasisQuasiCoherentGluing.{u, u} X :=
  Scheme.Modules.BasisQuasiCoherentGluing.ofBasisSchemeGluing (basisData I)
    (basisTwist I n) (basisTwist_isQuasicoherent I n)
    (fun {_ _} h ↦ basisTwistTransition I n h)
    (fun {_ _ _} h k ↦ twistTransition_cocycle I n h k)

end ReesGluing

/-- The scheme constructed by gluing the affine Rees projective spectra. -/
@[implicit_reducible] def reesScheme (I : X.IdealSheafData) : Scheme.{u} :=
  (ReesGluing.nativeData I).glued

/-- The global structural morphism is the descent of the explicit affine Rees maps. -/
def reesπ (I : X.IdealSheafData) : reesScheme I ⟶ X :=
  (ReesGluing.nativeData I).toBase

/-- The local identification is the canonical comparison of two pullbacks of the affine open. -/
def reesAffineOpenIso (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesπ I ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      Proj (ReesAlgebra.Grading.grade (I.ideal U)) :=
  (pullbackRestrictIsoRestrict (reesπ I) (U : X.Opens)).symm ≪≫
    ((ReesGluing.nativeData I).isPullback_natTrans_ι_toBase U).flip.isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem reesAffineOpenIso_inv_ι (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).inv ≫ (reesπ I ⁻¹ᵁ (U : X.Opens)).ι =
      CategoryTheory.Limits.colimit.ι (ReesGluing.nativeData I).functor U := by
  simp only [reesAffineOpenIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [pullbackRestrictIsoRestrict_hom_ι]
  exact ((ReesGluing.nativeData I).isPullback_natTrans_ι_toBase U).flip.isoPullback_hom_fst

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem reesAffineOpenIso_inv_over (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).inv ≫ reesπ I ∣_ (U : X.Opens) =
      ReesGluing.toAffineOpen I U := by
  simp only [reesAffineOpenIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]
  exact ((ReesGluing.nativeData I).isPullback_natTrans_ι_toBase U).flip.isoPullback_hom_snd

/-- The affine identification computes the restriction of the global structure morphism. -/
theorem reesAffineOpenIso_hom_over (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).hom ≫ ReesGluing.toAffineOpen I U =
      reesπ I ∣_ (U : X.Opens) :=
  by
    apply (cancel_epi (reesAffineOpenIso I U).inv).1
    simp

/-- Transitions of the constructed blowup are the actual coefficient-restriction maps. -/
theorem reesAffineOpenIso_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    (reesAffineOpenIso I U).inv ≫
        (reesScheme I).homOfLE ((reesπ I).preimage_mono h) ≫
        (reesAffineOpenIso I V).hom = ReesGluing.transition I h :=
  by
    apply (cancel_mono (reesAffineOpenIso I V).inv).1
    apply (cancel_mono (reesπ I ⁻¹ᵁ (V : X.Opens)).ι).1
    calc
      _ = (reesAffineOpenIso I U).inv ≫ (reesπ I ⁻¹ᵁ (U : X.Opens)).ι := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
      _ = CategoryTheory.Limits.colimit.ι (ReesGluing.nativeData I).functor U :=
        reesAffineOpenIso_inv_ι I U
      _ = ReesGluing.transition I h ≫
          CategoryTheory.Limits.colimit.ι (ReesGluing.nativeData I).functor V :=
        (CategoryTheory.Limits.colimit.w (ReesGluing.nativeData I).functor (homOfLE h)).symm
      _ = _ := by rw [Category.assoc, reesAffineOpenIso_inv_ι]

section Twists

set_option backward.isDefEq.respectTransparency false

/-- Equip the native Rees scheme with its actual affine restriction identifications. -/
@[implicit_reducible] def reesRealization (I : X.IdealSheafData) : (ReesGluing.basisData I).Realization where
  Y := reesScheme I
  toBase := reesπ I
  localIso := reesAffineOpenIso I
  localIso_hom_over := reesAffineOpenIso_hom_over I
  localTransition {U V} h := reesAffineOpenIso_transition I h

/-- The native glued Rees scheme is an equipped relative Proj of the actual
Rees algebra sheaf. The affine comparisons come from the gluing pullback squares;
no global realization or isomorphism is supplied as input. -/
def reesRelativeProjRealization (I : X.IdealSheafData) :
    (ReesGluing.relativeProjData I).Realization where
  Y := reesScheme I
  toBase := reesπ I
  localIso := reesAffineOpenIso I
  localIso_hom_over U := by
    change (reesAffineOpenIso I U).hom ≫
      AffineOpenSectionProj.toAffineOpen (ReesAlgebra.Grading.grade (I.ideal U))
        (ReesGluing.algebra I) U (ReesGluing.sectionModel I U)
        (ReesGluing.sectionModel_isAffineOpenSectionModel I U) = _
    rw [ReesGluing.sectionModel_toAffineOpen]
    exact reesAffineOpenIso_hom_over I U
  localTransition {U V} h := by
    rw [reesAffineOpenIso_transition]
    exact (projMapOnTarget_eq_mathlibMap (ReesGluing.sectionRestrict I h)
      (ReesGluing.irrelevant_le_map_sectionRestrict I h) _).symm

/-- The integral Rees twist obtained as the matching-family equalizer of the actual affine
Serre twists. In particular this does not select a quasi-coherent realization from `nonempty`. -/
def reesTwist (I : X.IdealSheafData) (n : ℤ) : (reesScheme I).Modules :=
  Scheme.RelativeProjTwist.ModuleDescent.gluedModule (ReesGluing.twistGluingData I n)
    (reesRealization I)

/-- The descended Rees twist has the prescribed affine Serre twists. -/
def reesTwistAffineIso (I : X.IdealSheafData) (n : ℤ) (U : X.affineOpens) :
    (Scheme.Modules.pullback (reesAffineOpenIso I U).hom).obj
        (Proj.AssociatedModule.twistingSheaf (ReesAlgebra.Grading.grade (I.ideal U)) n) ≅
      Scheme.Modules.restrict (reesTwist I n) (reesπ I ⁻¹ᵁ (U : X.Opens)).ι :=
  Scheme.RelativeProjTwist.ModuleDescent.restrictionIso (ReesGluing.twistGluingData I n)
    (reesRealization I) U

/-- Each descended Rees twist is quasi-coherent. -/
theorem reesTwist_isQuasicoherent (I : X.IdealSheafData) (n : ℤ) :
    (reesTwist I n).IsQuasicoherent :=
  Scheme.RelativeProjTwist.ModuleDescent.isQuasicoherent (ReesGluing.twistGluingData I n)
    (reesRealization I)

/-- The actual equipped realization of one integral Rees twist, including its descent law. -/
def reesTwistRealization (I : X.IdealSheafData) (n : ℤ) :
    (ReesGluing.twistGluingData I n).Realization :=
  Scheme.RelativeProjTwist.ModuleDescent.realization (ReesGluing.twistGluingData I n)
    (reesRealization I)

end Twists

/-- The explicitly glued Rees morphism satisfies the blowup universal property.
The property is kept separate from the scheme and morphism data above. -/
theorem reesπ_isBlowup (I : X.IdealSheafData) : IsBlowup (reesπ I) I := sorry

/-- Bundle a morphism, its blowup universal property, and its Rees presentation as a chosen
blowup. -/
def of (f : X' ⟶ X) (h : IsBlowup f I) (P : Scheme.Hom.ReesPresentation f I) : Blowup X I where
  left := X'
  right := ⟨⟨⟩⟩
  hom := f
  isBlowup := h
  reesPresentation := P

/-- The underlying scheme of a chosen blowup. -/
abbrev scheme (π : Blowup X I) : Scheme.{u} :=
  π.left

/-- The exceptional divisor of a blowup is the inverse-image center ideal sheaf. -/
noncomputable abbrev exceptionalDivisor (π : Blowup X I) : π.scheme.IdealSheafData :=
  I.comap π.hom

/-- The exceptional divisor is the pullback of the center ideal sheaf along the blowup morphism. -/
theorem exceptionalDivisor_def (π : Blowup X I) :
    π.exceptionalDivisor = I.comap π.hom :=
  rfl

end Blowup

end

/-! Compatibility names for the native Rees gluing owner. These interfaces do not
construct another scheme or accept an externally supplied realization. -/
namespace Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Relative Proj of the Rees algebra, using the native affine Rees gluing construction. -/
noncomputable abbrev reesProj (I : X.IdealSheafData) : Scheme.{u} :=
  Blowup.reesScheme I

namespace reesProj

/-- The descended structural morphism of the native Rees scheme. -/
noncomputable abbrev toBase (I : X.IdealSheafData) : I.reesProj ⟶ X :=
  Blowup.reesπ I

/-- The canonical affine comparison is derived from the gluing pullback squares. -/
noncomputable abbrev affineOpenIso (I : X.IdealSheafData) (U : X.affineOpens) :
    (toBase I ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      Proj (ReesAlgebra.Grading.grade (I.ideal U)) :=
  Blowup.reesAffineOpenIso I U

/-- The affine comparison is over the given affine open. -/
theorem affineOpenIso_hom_over (I : X.IdealSheafData) (U : X.affineOpens) :
    (affineOpenIso I U).hom ≫ Blowup.ReesGluing.toAffineOpen I U =
      toBase I ∣_ (U : X.Opens) :=
  Blowup.reesAffineOpenIso_hom_over I U

/-- The affine comparisons recover coefficient restriction on the Rees algebra. -/
theorem affineOpenIso_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    (affineOpenIso I U).inv ≫ I.reesProj.homOfLE ((toBase I).preimage_mono h) ≫
      (affineOpenIso I V).hom = Blowup.ReesGluing.transition I h :=
  Blowup.reesAffineOpenIso_transition I h

end reesProj
end Scheme.IdealSheafData

end AlgebraicGeometry
