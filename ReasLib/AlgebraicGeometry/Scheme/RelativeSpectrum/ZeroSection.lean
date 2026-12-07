module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Properties

/-!
# Zero sections of relative spectra

This file constructs and characterizes the zero section of a chosen relative-spectrum
model of the symmetric algebra of any quasicoherent module. No finite-rank hypothesis
is needed: the zero module map induces the augmentation by the symmetric-algebra
universal property.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeSpectrumOver

variable {S : Scheme.{u}} {M : S.Modules}

section

variable [M.IsQuasicoherent]

/-- A morphism from the base to a chosen relative spectrum of `Symm(M)` is a
zero section when it lies over the identity and its induced algebra point
kills every degree-one generator. -/
def IsZeroSection
    (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    (z : S ⟶ P.scheme) : Prop :=
  z ≫ P.π = 𝟙 S ∧
    ∀ (U : (Opens S)ᵒᵖ) (x : M.val.obj U),
      (((P.universalMap ≫ relativeSpectrumPairTargetMap P.π z).right.hom.app U).hom
        ((@SymmetricAlgebra.ι S M hM).val.app U x)) = 0

/-- A section of a symmetric-algebra relative spectrum is the zero section
exactly when it lies over the identity and kills the degree-one generators. -/
theorem isZeroSection_iff
    (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    (z : S ⟶ P.scheme) :
    IsZeroSection hM P z ↔
      z ≫ P.π = 𝟙 S ∧
        ∀ (U : (Opens S)ᵒᵖ) (x : M.val.obj U),
          (((P.universalMap ≫ relativeSpectrumPairTargetMap P.π z).right.hom.app U).hom
            ((@SymmetricAlgebra.ι S M hM).val.app U x)) = 0 := Iff.rfl

end

/-- The canonical augmentation of the symmetric algebra, induced by the zero module map. -/
def zeroAugmentation (hM : M.IsQuasicoherent) :
    @SymmetricAlgebra.qcAlgebra S M hM ⟶
      pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S) :=
  @SymmetricAlgebra.lift S M hM
    (pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S)) 0

/-- The relative-spectrum point over the identity given by the zero augmentation. -/
def zeroPoint (hM : M.IsQuasicoherent) :
    relativeSpectrumPair (@SymmetricAlgebra.qcAlgebra S M hM) S :=
  ⟨𝟙 S, (zeroAugmentation hM).hom⟩

/-- The zero augmentation kills every degree-one generator. -/
theorem zeroPoint_generator (hM : M.IsQuasicoherent)
    (U : (Opens S)ᵒᵖ) (x : M.val.obj U) :
    (((zeroPoint hM).2.right.hom.app U).hom)
      ((@SymmetricAlgebra.ι S M hM).val.app U x) = 0 := by
  have h := congrArg (fun f : M ⟶ QcAlgebraUnder.underlyingModule S
      (pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S)) ↦
        ((f.val.app U).hom x))
    (@SymmetricAlgebra.lift_ι S M hM
      (pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S)) 0)
  change (((QcAlgebraUnder.underlyingModuleMap S (zeroAugmentation hM)).val.app U).hom)
    ((@SymmetricAlgebra.ι S M hM).val.app U x) = 0 at h
  rw [zeroAugmentation, @SymmetricAlgebra.liftUnderlyingModuleMap_app S M hM
    (pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S)) 0 U] at h
  exact h

/-- A point over the identity that kills all generators is the zero point. -/
theorem zeroPoint_unique (hM : M.IsQuasicoherent)
    (p : relativeSpectrumPair (@SymmetricAlgebra.qcAlgebra S M hM) S)
    (hp : p.1 = 𝟙 S)
    (hgen : ∀ (U : (Opens S)ᵒᵖ) (x : M.val.obj U),
      (((p.2.right.hom.app U).hom)
        ((@SymmetricAlgebra.ι S M hM).val.app U x)) = 0) :
    p = zeroPoint hM := by
  rcases p with ⟨f, α⟩
  change f = 𝟙 S at hp
  subst f
  change (⟨𝟙 S, α⟩ : relativeSpectrumPair (@SymmetricAlgebra.qcAlgebra S M hM) S) =
    ⟨𝟙 S, (zeroAugmentation hM).hom⟩
  apply congrArg (fun β ↦
    (⟨𝟙 S, β⟩ : relativeSpectrumPair (@SymmetricAlgebra.qcAlgebra S M hM) S))
  change α = (zeroAugmentation hM).hom
  have ha : (⟨α⟩ : @SymmetricAlgebra.qcAlgebra S M hM ⟶
      pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S)) = zeroAugmentation hM := by
    apply @SymmetricAlgebra.hom_ext S M hM
      (pushforwardStructureSheafQcAlgebra (𝟙 S : S ⟶ S))
    intro U x
    exact (hgen U x).trans (zeroPoint_generator hM U x).symm
  exact congrArg (fun k ↦ k.hom) ha

/-- The zero section of any specified relative-spectrum model of the symmetric algebra.
Its construction uses the model's full universal property and the explicit augmentation. -/
def zeroSection (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    [IsRelativeSpectrumOver P] : S ⟶ P.scheme :=
  relativeSpecLift (@SymmetricAlgebra.qcAlgebra S M hM) P (zeroPoint hM)

/-- The zero section lies over the identity of the base. -/
theorem zeroSection_over (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    [IsRelativeSpectrumOver P] : zeroSection hM P ≫ P.π = 𝟙 S :=
  relativeSpecLift_toBase (@SymmetricAlgebra.qcAlgebra S M hM) P (zeroPoint hM)

/-- The algebra point induced by the zero section kills every degree-one generator. -/
theorem zeroSection_generator (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    [IsRelativeSpectrumOver P] (U : (Opens S)ᵒᵖ) (x : M.val.obj U) :
    (((P.universalMap ≫ relativeSpectrumPairTargetMap P.π
        (zeroSection hM P)).right.hom.app U).hom)
      ((@SymmetricAlgebra.ι S M hM).val.app U x) = 0 := by
  have hgen : ∀ (V : (Opens S)ᵒᵖ) (y : M.val.obj V),
      ((((relativeSpectrumPairPullbackMap (@SymmetricAlgebra.qcAlgebra S M hM)
        (zeroSection hM P) P.point).2.right.hom.app V).hom)
          ((@SymmetricAlgebra.ι S M hM).val.app V y)) = 0 := by
    rw [show relativeSpectrumPairPullbackMap (@SymmetricAlgebra.qcAlgebra S M hM)
      (zeroSection hM P) P.point = zeroPoint hM from
        relativeSpecLift_point (@SymmetricAlgebra.qcAlgebra S M hM) P (zeroPoint hM)]
    exact zeroPoint_generator hM
  exact hgen U x

/-- The explicitly constructed zero section satisfies the defining zero-section predicate. -/
theorem zeroSection_isZeroSection (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    [IsRelativeSpectrumOver P] : IsZeroSection hM P (zeroSection hM P) :=
  ⟨zeroSection_over hM P, zeroSection_generator hM P⟩

/-- The zero-section conditions uniquely determine the morphism to a genuine model. -/
theorem zeroSection_unique (hM : M.IsQuasicoherent)
    (P : RelativeSpectrumOver (@SymmetricAlgebra.qcAlgebra S M hM))
    [IsRelativeSpectrumOver P] (z : S ⟶ P.scheme) (hz : IsZeroSection hM P z) :
    z = zeroSection hM P := by
  apply (IsRelativeSpectrumOver.isRepresentedBy (P := P)).representableBy.homEquiv.injective
  change relativeSpectrumPairPullbackMap (@SymmetricAlgebra.qcAlgebra S M hM) z P.point =
    relativeSpectrumPairPullbackMap (@SymmetricAlgebra.qcAlgebra S M hM)
      (zeroSection hM P) P.point
  rw [show relativeSpectrumPairPullbackMap (@SymmetricAlgebra.qcAlgebra S M hM)
    (zeroSection hM P) P.point = zeroPoint hM from
      relativeSpecLift_point (@SymmetricAlgebra.qcAlgebra S M hM) P (zeroPoint hM)]
  exact zeroPoint_unique hM _ hz.1 hz.2

end AlgebraicGeometry.Scheme.RelativeSpectrumOver
