module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Contraction
public import ReasLib.AlgebraicGeometry.LinearSystem.VanishingLocus
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.CurveDegree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.AbelMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Components
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Hilbert.SmoothProperCurve

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The complete linear system of an effective Cartier divisor is the set of effective Cartier
divisors linearly equivalent to it. -/
def completeLinearSystem
    (X : Scheme.{u}) (D : X.IdealSheafData)
    [hD : IsEffectiveCartierDivisor D.subschemeι] : Set X.IdealSheafData :=
  {E | ∃ hE : IsEffectiveCartierDivisor E.subschemeι,
    @linearlyEquivalent X D E hD hE}

/-- Membership in the complete linear system is effective-Cartierness together with linear
equivalence to the fixed divisor. -/
theorem completeLinearSystem_def
    (X : Scheme.{u}) (D E : X.IdealSheafData)
    [hD : IsEffectiveCartierDivisor D.subschemeι] :
    E ∈ completeLinearSystem X D ↔
      ∃ hE : IsEffectiveCartierDivisor E.subschemeι,
        @linearlyEquivalent X D E hD hE := Iff.rfl

namespace CompleteLinearSystem

/-- The Picard class of a degree-`d` effective Cartier divisor belongs to the degree-`d`
component of the Picard group. -/
theorem picardClass_mem_degreeClasses
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    Scheme.Modules.picardClass D.associatedSheaf ∈
      RelativePicard.degreeClasses X (d : ℤ) := sorry

/-- The `k`-point of the degree-`d` Picard component represented by `𝒪_X(D)`. -/
def picardPoint
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    (𝟙_ (SchemeOverField k)) ⟶ RelativePicard.component X (d : ℤ) :=
  RelativePicard.degreeClassToComponentPoint X (d : ℤ)
    ⟨Scheme.Modules.picardClass D.associatedSheaf,
      picardClass_mem_degreeClasses X D d degree_eq⟩

/-- The Picard point of `D` is obtained from its degree-`d` Picard class. -/
theorem picardPoint_def
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    picardPoint X D d degree_eq =
      RelativePicard.degreeClassToComponentPoint X (d : ℤ)
        ⟨Scheme.Modules.picardClass D.associatedSheaf,
          picardClass_mem_degreeClasses X D d degree_eq⟩ := rfl

/-- The scheme-theoretic Abel fibre over the Picard point represented by `𝒪_X(D)`. -/
def abelFibre
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    SchemeOverField k :=
  pullback (RelativePicard.abelMap X d) (picardPoint X D d degree_eq)

/-- The Abel fibre unfolds to the pullback of the Abel map along the divisor's Picard point. -/
theorem abelFibre_def
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    abelFibre X D d degree_eq =
      pullback (RelativePicard.abelMap X d) (picardPoint X D d degree_eq) := rfl

/-- The canonical scheme owner for the complete linear system, presented as the projective
scheme of the dual section space. -/
def scheme
    {k : Type u} [Field k] (X : SchemeOverField k)
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] : SchemeOverField k :=
  Over.mk (ProjectiveSpace.VectorSpace.toSpec k
    (Module.Dual k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)))

/-- The complete-linear-system scheme is the projective scheme of the dual section space. -/
theorem scheme_def
    {k : Type u} [Field k] (X : SchemeOverField k)
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] :
    scheme X D = Over.mk (ProjectiveSpace.VectorSpace.toSpec k
      (Module.Dual k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf))) := rfl

/-- Global sections of the line bundle of an effective divisor on a projective curve form a
finite-dimensional vector space over the base field. -/
theorem associatedSheafSections_finiteDimensional
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] :
    FiniteDimensional k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) := sorry

/-- The numerical projective-space index of the complete linear system presentation. -/
def projectiveIndex
    {k : Type u} [Field k] (X : SchemeOverField k)
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] : ℕ :=
  Module.finrank k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) - 1

/-- The projective-space index is one less than the dimension of the section space. -/
theorem projectiveIndex_def
    {k : Type u} [Field k] (X : SchemeOverField k)
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] :
    projectiveIndex X D =
      Module.finrank k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) - 1 := rfl

/-- The effective divisors in a complete system are exactly the rational Hilbert points in its
Abel-map fibre, using a representation with the same universal divisor as the fixed Abel map. -/
theorem points_iff
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D E : X.left.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    [IsEffectiveCartierDivisor E.subschemeι] (d : ℕ)
    (R : (Hilbert.functor X d).RepresentableBy (Hilbert.functor X d).reprX)
    (hR : (R.homEquiv (𝟙 (Hilbert.functor X d).reprX)).ideal =
      Hilbert.universalDivisor X d)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    E ∈ completeLinearSystem X.left D ↔
      ∃ p : (Over.mk (FieldExtension.specMap k k) : SchemeOverField k) ⟶
          abelFibre X D d degree_eq,
        (R.homEquiv
          (p ≫ pullback.fst (RelativePicard.abelMap X d)
            (picardPoint X D d degree_eq))).ideal =
          E.comap (pullback.fst X.hom (FieldExtension.specMap k k)) := sorry

section TautologicalFamily

variable {k : Type u} [Field k] (X : SchemeOverField k)
  (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι]

/-- The coordinate-free module `p^*𝒪(1) ⊗ q^*𝒪(D)` on `P(H⁰(𝒪(D))^∨) × X`.
The first factor is the actual degree-one Serre sheaf of the symmetric algebra. -/
def tautologicalModule : (scheme X D ⊗ X).left.Modules :=
  (
    ((Scheme.Modules.pullback (CartesianMonoidalCategory.fst (scheme X D) X).left).obj
      (ProjectiveSpace.VectorSpace.canonicalTautologicalSheaf
        (k := k) (V := Module.Dual k
          (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)))) ⊗
    ((Scheme.Modules.pullback (CartesianMonoidalCategory.snd (scheme X D) X).left).obj
      D.associatedSheaf))

/-- A pure tensor of a degree-one section `φ/1` and a section of `𝒪(D)`.
Both factors are pulled back by the actual product projections. -/
def tautologicalPureTensor
    (φ : Module.Dual k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf))
    (s : Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) :
    Scheme.Hom.globalSectionsMod (scheme X D ⊗ X).hom (tautologicalModule X D) :=
  SheafOfModules.RingedSite.tensorSection (scheme X D ⊗ X).left.sheaf (Opposite.op ⊤)
    ((Scheme.Modules.globalSectionsPullback
      (CartesianMonoidalCategory.fst (scheme X D) X).left
      (ProjectiveSpace.VectorSpace.canonicalTautologicalSheaf
        (k := k) (V := Module.Dual k
          (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)))).hom
      (ProjectiveSpace.VectorSpace.tautologicalSection φ))
    ((Scheme.Modules.globalSectionsPullback
      (CartesianMonoidalCategory.snd (scheme X D) X).left D.associatedSheaf).hom s)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections along a morphism over `k` respects the structural `k`-actions. -/
theorem tautologicalPullback_smul
    (T Y : SchemeOverField k) (f : T ⟶ Y) (F : Y.left.Modules)
    (r : k) (s : Scheme.Hom.globalSectionsMod Y.hom F) :
    (Scheme.Modules.globalSectionsPullback f.left F).hom (r • s) =
      SMul.smul (α := Scheme.Hom.globalSectionsMod T.hom
        ((Scheme.Modules.pullback f.left).obj F)) r
          ((Scheme.Modules.globalSectionsPullback f.left F).hom s) := by
  have hr : f.left.appTop (Scheme.Hom.globalSectionsMap Y.hom r) =
      Scheme.Hom.globalSectionsMap T.hom r := by
    rw [Scheme.Hom.globalSectionsMap_eq_appTop,
      Scheme.Hom.globalSectionsMap_eq_appTop]
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appTop) ≫ f.left.appTop) r =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop) r
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, f.w]
  have hs := (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app F).val.app
    (Opposite.op ⊤)).hom.map_smul (Scheme.Hom.globalSectionsMap Y.hom r) s
  change (Scheme.Modules.globalSectionsPullback f.left F).hom (r • s) =
    SMul.smul (α := Γ((Scheme.Modules.pullback f.left).obj F, ⊤))
      (f.left.appTop (Scheme.Hom.globalSectionsMap Y.hom r))
      ((Scheme.Modules.globalSectionsPullback f.left F).hom s) at hs
  rw [hr] at hs
  exact hs

-- Measured at 275288 heartbeats with synchronous elaboration in lcheck request 11.
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pure-tensor formula is bilinear for the structural `k`-actions. -/
theorem tautologicalPureTensor_bilinear :
    IsBilinearMap k (tautologicalPureTensor X D) := by
  let P := scheme X D
  let F := ProjectiveSpace.VectorSpace.canonicalTautologicalSheaf
    (k := k) (V := Module.Dual k
      (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf))
  let p := CartesianMonoidalCategory.fst P X
  let q := CartesianMonoidalCategory.snd P X
  let B := SheafOfModules.RingedSite.tensorSectionLinear (P ⊗ X).left.sheaf
    ((Scheme.Modules.pullback p.left).obj F)
    ((Scheme.Modules.pullback q.left).obj D.associatedSheaf) (Opposite.op ⊤)
  constructor
  · intro φ ψ s
    change B ((Scheme.Modules.globalSectionsPullback p.left F).hom
      (ProjectiveSpace.VectorSpace.tautologicalSection (φ + ψ)))
        ((Scheme.Modules.globalSectionsPullback q.left D.associatedSheaf).hom s) = _
    rw (config := { transparency := .all })
      [ProjectiveSpace.VectorSpace.tautologicalSection_add,
        (Scheme.Modules.globalSectionsPullback p.left F).hom.map_add, B.map_add]
    rfl
  · intro r φ s
    dsimp only [tautologicalPureTensor]
    rw (config := { transparency := .all })
      [ProjectiveSpace.VectorSpace.tautologicalSection_smul,
        tautologicalPullback_smul (P ⊗ X) P p F r]
    change B (Scheme.Hom.globalSectionsMap (P ⊗ X).hom r • _) _ =
      Scheme.Hom.globalSectionsMap (P ⊗ X).hom r • B _ _
    exact congrArg
      (fun h ↦ h ((Scheme.Modules.globalSectionsPullback q.left D.associatedSheaf).hom s))
      (B.map_smul (Scheme.Hom.globalSectionsMap (P ⊗ X).hom r)
        ((Scheme.Modules.globalSectionsPullback p.left F).hom
          (ProjectiveSpace.VectorSpace.tautologicalSection φ)))
  · intro φ s t
    change B ((Scheme.Modules.globalSectionsPullback p.left F).hom
      (ProjectiveSpace.VectorSpace.tautologicalSection φ))
        ((Scheme.Modules.globalSectionsPullback q.left D.associatedSheaf).hom (s + t)) = _
    rw (config := { transparency := .all })
      [(Scheme.Modules.globalSectionsPullback q.left D.associatedSheaf).hom.map_add, map_add]
    rfl
  · intro r φ s
    dsimp only [tautologicalPureTensor]
    rw (config := { transparency := .all })
      [tautologicalPullback_smul (P ⊗ X) X q D.associatedSheaf r]
    change B _ (Scheme.Hom.globalSectionsMap (P ⊗ X).hom r • _) =
      Scheme.Hom.globalSectionsMap (P ⊗ X).hom r • B _ _
    exact (B ((Scheme.Modules.globalSectionsPullback p.left F).hom
      (ProjectiveSpace.VectorSpace.tautologicalSection φ))).map_smul
        (Scheme.Hom.globalSectionsMap (P ⊗ X).hom r)
        ((Scheme.Modules.globalSectionsPullback q.left D.associatedSheaf).hom s)

/-- The tautological module is invertible, using the canonical Serre sheaf and pullback. -/
theorem tautologicalModule_isInvertible :
    Scheme.Modules.Invertible (tautologicalModule X D) := by
  let F := ProjectiveSpace.VectorSpace.canonicalTautologicalSheaf
    (k := k) (V := Module.Dual k
      (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf))
  have hF : Scheme.Modules.Invertible F :=
    ProjectiveSpace.VectorSpace.canonicalTautologicalSheaf_isInvertible
  letI := Scheme.Modules.Invertible.pullback
    (CartesianMonoidalCategory.fst (scheme X D) X).left hF
  letI := Scheme.Modules.Invertible.pullback
    (CartesianMonoidalCategory.snd (scheme X D) X).left
    (inferInstance : Scheme.Modules.Invertible D.associatedSheaf)
  exact MonoidalCategory.isInvertibleObject.tensor _ _

end TautologicalFamily

section CurveTautologicalFamily

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
  (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι]

/-- The tautological section is the image of the identity tensor in `H⁰(𝒪(D))^∨ ⊗ H⁰(𝒪(D))`.
`dualTensorHomEquiv` has fully proved inverse laws in mathlib. Thus this construction
uses neither a chosen projective presentation nor a basis selected from a new existence claim. -/
def tautologicalSection : (tautologicalModule X D).sections := by
  let H := Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf
  letI := associatedSheafSections_finiteDimensional X D
  exact RingedSpace.sectionFromTop (tautologicalModule X D)
    (TensorProduct.lift (tautologicalPureTensor_bilinear X D).toLinearMap
      ((dualTensorHomEquiv k H H).symm (LinearMap.id : H →ₗ[k] H)))

/-- The coordinate-free zero ideal of the tautological section on the whole product. -/
def tautologicalIdeal : (scheme X D ⊗ X).left.IdealSheafData := by
  letI := tautologicalModule_isInvertible X D
  exact Scheme.zeroIdealSheaf (tautologicalModule X D) (tautologicalSection X D)

/-- In any basis, the coordinate-free family is exactly the zero scheme of `∑ Tᵢ ⊗ bᵢ`.
This is equality of ideals on the product, and hence includes all test schemes. -/
theorem tautologicalIdeal_basis (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) k
      (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)) :
    tautologicalIdeal X D =
      (AlgebraicGeometry.LinearSystem.vanishingIdeal X D.associatedSheaf n b).comap
        (((Over.homMk (ProjectiveSpace.VectorSpace.basisComparison n b.dualBasis)
          (ProjectiveSpace.VectorSpace.basisComparison_toSpec n b.dualBasis) :
            scheme X D ⟶ Over.mk (ProjectiveSpace.toSpec k n)) ⊗ₘ 𝟙 X).left) := sorry

/-- The tautological zero scheme is an effective Cartier divisor, finite locally free of the
specified degree over its parameter scheme. -/
theorem tautologicalIdeal_properties (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    IsEffectiveCartierDivisor (tautologicalIdeal X D).subschemeι ∧
      IsFiniteLocallyFreeOfRank
        (((tautologicalIdeal X D).comap (β_ X (scheme X D)).hom.left).subschemeι ≫
          pullback.snd X.hom (scheme X D).hom) d := sorry

/-- The actual tautological divisor, with the factors in Hilbert-functor order. -/
def tautologicalHilbertPoint (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    Hilbert.Point X d (scheme X D) where
  ideal := (tautologicalIdeal X D).comap (β_ X (scheme X D)).hom.left
  finiteLocallyFree := (tautologicalIdeal_properties X D d degree_eq).2

/-- The Hilbert classifying morphism of the specified tautological family. -/
def tautologicalHilbertMap (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    scheme X D ⟶ (Hilbert.functor X d).reprX :=
  (Hilbert.functor X d).representableBy.homEquiv.symm
    (tautologicalHilbertPoint X D d degree_eq)

/-- Classification of the tautological family commutes with every base change, including
nonreduced test schemes. No restriction to closed points is made. -/
theorem tautologicalHilbertMap_ideal (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ))
    (T : SchemeOverField k) (g : T ⟶ scheme X D) :
    ((Hilbert.functor X d).representableBy.homEquiv
      (g ≫ tautologicalHilbertMap X D d degree_eq)).ideal =
      (tautologicalHilbertPoint X D d degree_eq).ideal.comap (Hilbert.fiberMap X g) := by
  rw [Functor.RepresentableBy.homEquiv_comp]
  simp only [tautologicalHilbertMap, Equiv.apply_symm_apply]
  rfl

/-- Pulling back the very universal divisor used by the Abel map recovers the specified
coordinate-free tautological family, as an equality on the whole product. -/
theorem tautologicalHilbertMap_universalDivisor (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    (Hilbert.universalDivisor X d).comap
        (Hilbert.fiberMap X (tautologicalHilbertMap X D d degree_eq)) =
      (tautologicalHilbertPoint X D d degree_eq).ideal := by
  let R := (Hilbert.functor X d).representableBy
  have h := congrArg (fun p : Hilbert.Point X d (scheme X D) ↦ p.ideal)
    (R.homEquiv_eq (tautologicalHilbertMap X D d degree_eq))
  change (R.homEquiv (tautologicalHilbertMap X D d degree_eq)).ideal =
    (Hilbert.universalDivisor X d).comap
      (Hilbert.fiberMap X (tautologicalHilbertMap X D d degree_eq)) at h
  exact h.symm.trans (congrArg (fun p : Hilbert.Point X d (scheme X D) ↦ p.ideal)
    (R.homEquiv.apply_symm_apply (tautologicalHilbertPoint X D d degree_eq)))

/-- The Picard class of the tautological divisor is the constant relative class `[𝒪(D)]`.
The factor `p^*𝒪(1)` comes from the parameter scheme and vanishes in the relative Picard functor. -/
theorem tautologicalHilbertMap_comp_abelMap (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    tautologicalHilbertMap X D d degree_eq ≫ RelativePicard.abelMap X d =
      CartesianMonoidalCategory.toUnit (scheme X D) ≫ picardPoint X D d degree_eq := sorry

/-- The specified comparison to the Abel fibre: classify the tautological divisor and lift the
constant-Picard-class square to the actual pullback. -/
def toAbelFibre (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    scheme X D ⟶ abelFibre X D d degree_eq :=
  pullback.lift (tautologicalHilbertMap X D d degree_eq)
    (CartesianMonoidalCategory.toUnit (scheme X D))
    (tautologicalHilbertMap_comp_abelMap X D d degree_eq)

/-- The Hilbert projection of the comparison is its specified classifying morphism. -/
@[reassoc (attr := simp)]
theorem toAbelFibre_fst (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    toAbelFibre X D d degree_eq ≫
      pullback.fst (RelativePicard.abelMap X d) (picardPoint X D d degree_eq) =
        tautologicalHilbertMap X D d degree_eq :=
  pullback.lift_fst _ _ _

/-- The specified tautological-family comparison is invertible. Only its unique inverse
is used below, as permitted by D1. -/
theorem toAbelFibre_isIso (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    IsIso (toAbelFibre X D d degree_eq) := sorry

/-- The canonical Abel-fibre isomorphism, obtained by uniquely inverting the actual
classifying morphism, without selecting `existsUnique_universalDivisorComparison`'s witness. -/
def abelFibreComparison (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    abelFibre X D d degree_eq ≅ scheme X D := by
  letI := toAbelFibre_isIso X D d degree_eq
  exact (asIso (toAbelFibre X D d degree_eq)).symm

/-- The inverse of the Abel-fibre comparison is the tautological-family lift. -/
@[simp]
theorem abelFibreComparison_inv (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    (abelFibreComparison X D d degree_eq).inv = toAbelFibre X D d degree_eq := rfl

/-- Composing the fibre comparison with the Hilbert classifying map is the Abel fibre's
specified Hilbert projection. -/
theorem abelFibreComparison_hom_hilbertMap (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    (abelFibreComparison X D d degree_eq).hom ≫ tautologicalHilbertMap X D d degree_eq =
      pullback.fst (RelativePicard.abelMap X d) (picardPoint X D d degree_eq) := by
  rw [← toAbelFibre_fst X D d degree_eq]
  change (abelFibreComparison X D d degree_eq).hom ≫
    ((abelFibreComparison X D d degree_eq).inv ≫ _) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The fibre comparison preserves the actual universal divisor, in Hilbert's factor order.
This proved identity is coordinate-free and remains an identity after arbitrary base change. -/
theorem abelFibreComparison_universalDivisor (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    (Hilbert.universalDivisor X d).comap
        (Hilbert.fiberMap X (pullback.fst (RelativePicard.abelMap X d)
          (picardPoint X D d degree_eq))) =
      (tautologicalHilbertPoint X D d degree_eq).ideal.comap
        (Hilbert.fiberMap X (abelFibreComparison X D d degree_eq).hom) := by
  let R := (Hilbert.functor X d).representableBy
  let π := pullback.fst (RelativePicard.abelMap X d) (picardPoint X D d degree_eq)
  have h := congrArg (fun p : Hilbert.Point X d (abelFibre X D d degree_eq) ↦ p.ideal)
    (R.homEquiv_eq π)
  change (R.homEquiv π).ideal =
    (Hilbert.universalDivisor X d).comap (Hilbert.fiberMap X π) at h
  change (Hilbert.universalDivisor X d).comap (Hilbert.fiberMap X π) = _
  rw [← h]
  dsimp only [π]
  rw (config := { transparency := .all })
    [← abelFibreComparison_hom_hilbertMap X D d degree_eq]
  exact tautologicalHilbertMap_ideal X D d degree_eq
    (abelFibre X D d degree_eq) (abelFibreComparison X D d degree_eq).hom

end CurveTautologicalFamily

/-- A comparison with the projective section space preserves the actual tautological divisor,
as well as its description in every basis. The coordinate-free equality makes the
specification meaningful even before choosing a nonempty finite basis.
For every basis `b` of sections, the divisor on the Abel fibre is the zero scheme of
`∑ i, Tᵢ ⊗ bᵢ` after applying the dual-basis projective coordinates. Thus on points the
divisor corresponding to the section line `[∑ i, aᵢ bᵢ]` is its zero divisor.
The equality is of ideal sheaves on the whole product, so it also specifies families
over nonreduced test schemes, rather than just the correspondence on closed points. -/
def IsUniversalDivisorComparison
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ))
    (f : abelFibre X D d degree_eq ⟶ scheme X D) : Prop :=
  ((Hilbert.universalDivisor X d).comap
      (Hilbert.fiberMap X (pullback.fst (RelativePicard.abelMap X d)
        (picardPoint X D d degree_eq))) =
    (tautologicalHilbertPoint X D d degree_eq).ideal.comap (Hilbert.fiberMap X f)) ∧
  ∀ (n : ℕ) (b : Module.Basis (Fin (n + 1)) k
      (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf)),
    (Hilbert.universalDivisor X d).comap
        (((β_ (abelFibre X D d degree_eq) X).hom ≫
          (𝟙 X ⊗ₘ pullback.fst (RelativePicard.abelMap X d)
            (picardPoint X D d degree_eq))).left) =
      (AlgebraicGeometry.LinearSystem.vanishingIdeal X D.associatedSheaf n b).comap
        (((f ≫ (Over.homMk
          (ProjectiveSpace.VectorSpace.basisComparison n b.dualBasis)
          (ProjectiveSpace.VectorSpace.basisComparison_toSpec n b.dualBasis) :
            scheme X D ⟶ Over.mk (ProjectiveSpace.toSpec k n))) ⊗ₘ
            𝟙 X).left)

set_option backward.isDefEq.respectTransparency false in
/-- The specified Abel-fibre isomorphism preserves the universal divisor on the whole product. -/
theorem abelFibreComparison_preserves_universalDivisor
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    IsUniversalDivisorComparison X D d degree_eq
      (abelFibreComparison X D d degree_eq).hom := by
  refine ⟨abelFibreComparison_universalDivisor X D d degree_eq, ?_⟩
  intro n b
  let P := scheme X D
  let F := abelFibre X D d degree_eq
  let c := (abelFibreComparison X D d degree_eq).hom
  let e : P ⟶ Over.mk (ProjectiveSpace.toSpec k n) :=
    Over.homMk (ProjectiveSpace.VectorSpace.basisComparison n b.dualBasis)
      (ProjectiveSpace.VectorSpace.basisComparison_toSpec n b.dualBasis)
  have hn : (β_ F X).hom ≫ (𝟙 X ⊗ₘ c) ≫ (β_ X P).hom = c ⊗ₘ 𝟙 X := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality c (𝟙 X)]
    change ((c ⊗ₘ 𝟙 X) ≫ (β_ P X).hom) ≫ (β_ X P).hom = _
    rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  have hnL : (β_ F X).hom.left ≫ Hilbert.fiberMap X c ≫ (β_ X P).hom.left =
      (c ⊗ₘ 𝟙 X).left :=
    congrArg (fun f : F ⊗ X ⟶ P ⊗ X ↦ f.left) hn
  have h := congrArg (fun I : (X ⊗ F).left.IdealSheafData ↦
    I.comap (β_ F X).hom.left) (abelFibreComparison_universalDivisor X D d degree_eq)
  simp only [tautologicalHilbertPoint, ← comap_comp] at h
  rw [hnL, tautologicalIdeal_basis X D n b, ← comap_comp] at h
  have hc : (c ⊗ₘ 𝟙 X).left ≫ (e ⊗ₘ 𝟙 X).left = ((c ≫ e) ⊗ₘ 𝟙 X).left := by
    change ((c ⊗ₘ 𝟙 X) ≫ (e ⊗ₘ 𝟙 X)).left = _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [hc] at h
  exact h

/-- The canonical identification with the projective section space is the unique morphism
over `k` preserving the universal divisor, and this morphism is an isomorphism.
This is a proposition specifying the comparison completely; no morphism or inverse is
selected from its existence assertion. -/
theorem existsUnique_universalDivisorComparison
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    ∃! f : abelFibre X D d degree_eq ⟶ scheme X D,
      IsUniversalDivisorComparison X D d degree_eq f ∧ IsIso f := by
  refine ⟨(abelFibreComparison X D d degree_eq).hom,
    ⟨abelFibreComparison_preserves_universalDivisor X D d degree_eq, inferInstance⟩, ?_⟩
  intro f hf
  let R := (Hilbert.functor X d).representableBy
  let π := pullback.fst (RelativePicard.abelMap X d) (picardPoint X D d degree_eq)
  have ideal_injective : Function.Injective
      (fun p : Hilbert.Point X d (abelFibre X D d degree_eq) ↦ p.ideal) := by
    intro p q hpq
    cases p
    cases q
    cases hpq
    rfl
  have hπ := congrArg (fun p : Hilbert.Point X d (abelFibre X D d degree_eq) ↦ p.ideal)
    (R.homEquiv_eq π)
  change (R.homEquiv π).ideal =
    (Hilbert.universalDivisor X d).comap (Hilbert.fiberMap X π) at hπ
  have hclassify : f ≫ tautologicalHilbertMap X D d degree_eq = π := by
    apply R.homEquiv.injective
    apply ideal_injective
    exact (tautologicalHilbertMap_ideal X D d degree_eq _ f).trans
      (hf.1.1.symm.trans hπ.symm)
  letI := toAbelFibre_isIso X D d degree_eq
  apply (cancel_mono (toAbelFibre X D d degree_eq)).mp
  apply pullback.hom_ext
  · have hproj (g : abelFibre X D d degree_eq ⟶ scheme X D) :
        (g ≫ toAbelFibre X D d degree_eq) ≫ π =
          g ≫ tautologicalHilbertMap X D d degree_eq :=
      (Category.assoc _ _ _).trans
        (congrArg (fun a ↦ g ≫ a) (toAbelFibre_fst X D d degree_eq))
    exact (hproj f).trans
      ((hclassify.trans (abelFibreComparison_hom_hilbertMap X D d degree_eq).symm).trans
        (hproj (abelFibreComparison X D d degree_eq).hom).symm)
  · exact Subsingleton.elim _ _

/-- Forgetting the universal-divisor characterization of the canonical comparison gives
an isomorphism between the Abel fibre and the projective model of the dual section space. -/
theorem abelFibre_iso_scheme
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι] (d : ℕ)
    (degree_eq : Scheme.Modules.curveDegreeOfInvertible X.hom
      (topologicalKrullDim_eq_one X).le D.associatedSheaf = (d : ℤ)) :
    Nonempty (abelFibre X D d degree_eq ≅ scheme X D) :=
  ⟨abelFibreComparison X D d degree_eq⟩

/-- If the complete-system scheme has dimension `m`, then its section space has dimension
`m + 1`. -/
theorem dimension_add_one
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι]
    (m : ℕ) (h_scheme_dim : topologicalKrullDim (scheme X D).left = m) :
    m + 1 = Module.finrank k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) := sorry

/-- The complete-system scheme is isomorphic to projective `m`-space when the section space has
dimension `m + 1`. -/
theorem scheme_iso_projectiveSpace
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : SchemeOverField k) [AlgebraicGeometry.Curve X] [Smooth X.hom] [Projective X.hom]
    (D : X.left.IdealSheafData) [IsEffectiveCartierDivisor D.subschemeι]
    (m : ℕ)
    (hdim : Module.finrank k (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) = m + 1) :
    Nonempty (scheme X D ≅ Over.mk (ProjectiveSpace.toSpec k m)) := by
  letI := associatedSheafSections_finiteDimensional X D
  let b := Module.finBasisOfFinrankEq k
    (Scheme.Hom.globalSectionsMod X.hom D.associatedSheaf) hdim
  let f : scheme X D ⟶ Over.mk (ProjectiveSpace.toSpec k m) :=
    Over.homMk (ProjectiveSpace.VectorSpace.basisComparison m b.dualBasis)
      (ProjectiveSpace.VectorSpace.basisComparison_toSpec m b.dualBasis)
  letI : IsIso ((Over.forget _).map f) := by
    change IsIso (ProjectiveSpace.VectorSpace.basisComparison m b.dualBasis)
    exact ProjectiveSpace.VectorSpace.basisComparison_isIso m b.dualBasis
  letI : IsIso f := isIso_of_reflects_iso f (Over.forget _)
  exact ⟨asIso f⟩

end CompleteLinearSystem

end AlgebraicGeometry.Scheme.IdealSheafData
