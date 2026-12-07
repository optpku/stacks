module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor

/-!
# The Künneth formula for scheme cohomology

This module records the cohomological Künneth formula for quasi-compact and quasi-separated
schemes over a field, together with the affine-diagonal variant.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Scheme.Modules
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace Kunneth.Cohomology

/-- Sections of an explicit injective resolution, before taking cohomology. -/
abbrev resolutionSections {X : Scheme.{u}} {F : X.Modules}
    (I : InjectiveResolution F) : CochainComplex (ModuleCat Γ(X, ⊤)) ℕ :=
  ((RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex

/-- The ordinary cohomology class of a resolution cocycle. The comparison is mathlib's
proved injective-resolution comparison; restriction of scalars does not change its values. -/
def resolutionClass {R : Type u} [CommRing R] {X : Scheme.{u}}
    (a : X ⟶ Spec (CommRingCat.of R)) {F : X.Modules}
    (I : InjectiveResolution F) (p : ℕ) (x : (resolutionSections I).cycles p) :
    Scheme.Hom.cohomology a F p := by
  let E : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
    RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤
  letI : E.Additive := RingedSpace.moduleSectionsEvaluation_additive X.toRingedSpace ⊤
  let e : (E.rightDerived p).obj F ≅ (resolutionSections I).homology p :=
    I.isoRightDerivedObj E p
  exact e.inv.hom (((resolutionSections I).homologyπ p).hom x)

/-- Pull back a resolution termwise, using ordinary sheaf pullback. -/
abbrev pulledResolution {X P : Scheme.{u}} (f : P ⟶ X) {F : X.Modules}
    (I : InjectiveResolution F) : CochainComplex P.Modules ℕ :=
  ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- A comparison from the external tensor resolution must extend the actual augmentation.
No resolution comparison is selected from an existence statement. -/
def IsResolutionLift {k : Type u} [Field k]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of k))
    (b : Y ⟶ Spec (CommRingCat.of k)) {F : X.Modules} {G : Y.Modules}
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (T : InjectiveResolution (externalTensorProduct a b F G))
    (γ : HomologicalComplex.tensorObj
      (pulledResolution (pullback.fst a b) I)
      (pulledResolution (pullback.snd a b) J) ⟶ T.cocomplex) : Prop :=
  (((Scheme.Modules.pullback (pullback.fst a b)).map (I.ι.f 0)) ⊗ₘ
      ((Scheme.Modules.pullback (pullback.snd a b)).map (J.ι.f 0))) ≫
    HomologicalComplex.ιTensorObj
      (pulledResolution (pullback.fst a b) I)
      (pulledResolution (pullback.snd a b) J) 0 0 0 rfl ≫ γ.f 0 = T.ι.f 0

/-- The cochain representative obtained by pulling back two cocycles, taking their pure
 tensor, including the indicated total-complex summand, and applying a resolution lift. -/
def resolutionProductRepresentative {k : Type u} [Field k]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of k))
    (b : Y ⟶ Spec (CommRingCat.of k)) {F : X.Modules} {G : Y.Modules}
    (I : InjectiveResolution F) (J : InjectiveResolution G)
    (T : InjectiveResolution (externalTensorProduct a b F G))
    (γ : HomologicalComplex.tensorObj
      (pulledResolution (pullback.fst a b) I)
      (pulledResolution (pullback.snd a b) J) ⟶ T.cocomplex)
    (p q n : ℕ) (h : p + q = n)
    (x : (resolutionSections I).cycles p) (y : (resolutionSections J).cycles q) :
    (T.cocomplex.X n).val.obj (Opposite.op ⊤) :=
  let u := (globalSectionsPullback (pullback.fst a b) (I.cocomplex.X p)).hom
    (((resolutionSections I).iCycles p).hom x)
  let v := (globalSectionsPullback (pullback.snd a b) (J.cocomplex.X q)).hom
    (((resolutionSections J).iCycles q).hom y)
  let t := SheafOfModules.RingedSite.tensorSection
    (Limits.pullback a b).sheaf (Opposite.op ⊤) u v
  ((HomologicalComplex.ιTensorObj
      (pulledResolution (pullback.fst a b) I)
      (pulledResolution (pullback.snd a b) J) p q n h ≫ γ.f n).val.app
        (Opposite.op ⊤)).hom t

/-- Resolution normalization of the ordinary Künneth morphism. It specifies every summand
on every pair of cocycles, using pullback followed by cup product. The existence clause makes
the normalization nonvacuous for every choice of injective resolutions; the universal clause
makes it independent of the comparison lift. Only properties are packaged here, not chosen data. -/
def IsCanonical {k : Type u} [Field k]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of k))
    (b : Y ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (G : Y.Modules) (n : ℕ)
    (κ : (∐ fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ↦
        Scheme.Hom.cohomology a F pq.1.1 ⊗ Scheme.Hom.cohomology b G pq.1.2) ⟶
      Scheme.Hom.cohomology (pullback.fst a b ≫ a)
        (externalTensorProduct a b F G) n) : Prop :=
  ∀ (I : InjectiveResolution F) (J : InjectiveResolution G)
    (T : InjectiveResolution (externalTensorProduct a b F G)),
    (∃ γ, IsResolutionLift a b I J T γ) ∧
    ∀ γ, IsResolutionLift a b I J T γ →
      ∀ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
        (x : (resolutionSections I).cycles pq.1.1)
        (y : (resolutionSections J).cycles pq.1.2),
      ∃ z : (resolutionSections T).cycles n,
        ((resolutionSections T).iCycles n).hom z =
          resolutionProductRepresentative a b I J T γ pq.1.1 pq.1.2 n pq.2 x y ∧
        (Sigma.ι (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ↦
            Scheme.Hom.cohomology a F pq.1.1 ⊗
              Scheme.Hom.cohomology b G pq.1.2) pq ≫ κ).hom
          (TensorProduct.tmul k (resolutionClass a I pq.1.1 x)
            (resolutionClass b J pq.1.2 y)) =
          resolutionClass (pullback.fst a b ≫ a) T n z

end Kunneth.Cohomology

/-- The canonical Künneth comparison of Tags 0BEF and 0BED, characterized on all resolution
cocycles by pullback followed by cup product. Its normalization determines the morphism
uniquely, and it is invertible for quasicoherent coefficients on qcqs schemes over a field.
This is a proposition: no inverse or comparison data is extracted from its proof. -/
theorem cohomologyKunnethOverField_canonical
    {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k)))
    [CompactSpace X.left.carrier] [CompactSpace Y.left.carrier]
    [QuasiSeparatedSpace X.left.carrier] [QuasiSeparatedSpace Y.left.carrier]
    (ℱ : X.left.Modules) [ℱ.IsQuasicoherent]
    (𝒢 : Y.left.Modules) [𝒢.IsQuasicoherent]
    (n : ℕ) :
    ∃! κ, Kunneth.Cohomology.IsCanonical X.hom Y.hom ℱ 𝒢 n κ ∧ IsIso κ := sorry

/-- The resolution-normalized canonical Künneth comparison for Tag 0BED. Affineness
of the absolute diagonals supplies the quasi-separatedness needed by the qcqs result. -/
theorem cohomologyKunnethOverFieldOfAffineDiagonal_canonical
    {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k)))
    [CompactSpace X.left.carrier] [CompactSpace Y.left.carrier]
    [IsAffineHom (prod.lift (𝟙 X.left) (𝟙 X.left))]
    [IsAffineHom (prod.lift (𝟙 Y.left) (𝟙 Y.left))]
    (ℱ : X.left.Modules) [ℱ.IsQuasicoherent]
    (𝒢 : Y.left.Modules) [𝒢.IsQuasicoherent]
    (n : ℕ) :
    ∃! κ, Kunneth.Cohomology.IsCanonical X.hom Y.hom ℱ 𝒢 n κ ∧ IsIso κ := by
  letI : QuasiSeparatedSpace X.left.carrier :=
    (quasiSeparatedSpace_iff_quasiCompact_prod_lift (X := X.left)).mpr inferInstance
  letI : QuasiSeparatedSpace Y.left.carrier :=
    (quasiSeparatedSpace_iff_quasiCompact_prod_lift (X := Y.left)).mpr inferInstance
  exact cohomologyKunnethOverField_canonical X Y ℱ 𝒢 n

/-- For quasi-compact schemes over a field whose absolute diagonals are affine, the cohomology
of an external tensor product is isomorphic to the coproduct of tensor products of the
cohomology objects in complementary degrees. -/
theorem cohomologyKunnethOverFieldOfAffineDiagonal
    {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k)))
    [CompactSpace X.left.carrier] [CompactSpace Y.left.carrier]
    [IsAffineHom (prod.lift (𝟙 X.left) (𝟙 X.left))]
    [IsAffineHom (prod.lift (𝟙 Y.left) (𝟙 Y.left))]
    (ℱ : X.left.Modules) [ℱ.IsQuasicoherent]
    (𝒢 : Y.left.Modules) [𝒢.IsQuasicoherent]
    (n : ℕ) :
    IsIsomorphic
      (Scheme.Hom.cohomology
        (Limits.pullback.fst X.hom Y.hom ≫ X.hom)
        (externalTensorProduct X.hom Y.hom ℱ 𝒢) n)
      (∐ fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ↦
        Scheme.Hom.cohomology X.hom ℱ pq.1.1 ⊗
          Scheme.Hom.cohomology Y.hom 𝒢 pq.1.2) := by
  obtain ⟨κ, ⟨_, hκ⟩, _⟩ :=
    cohomologyKunnethOverFieldOfAffineDiagonal_canonical X Y ℱ 𝒢 n
  letI := hκ
  exact ⟨(asIso κ).symm⟩

/-- For quasi-compact and quasi-separated schemes over a field, the cohomology of an external
tensor product is isomorphic to the coproduct of tensor products of the cohomology objects in
complementary degrees. -/
theorem cohomologyKunnethOverField
    {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k)))
    [CompactSpace X.left.carrier] [CompactSpace Y.left.carrier]
    [QuasiSeparatedSpace X.left.carrier] [QuasiSeparatedSpace Y.left.carrier]
    (ℱ : X.left.Modules) [ℱ.IsQuasicoherent]
    (𝒢 : Y.left.Modules) [𝒢.IsQuasicoherent]
    (n : ℕ) :
    IsIsomorphic
      (Scheme.Hom.cohomology
        (Limits.pullback.fst X.hom Y.hom ≫ X.hom)
        (externalTensorProduct X.hom Y.hom ℱ 𝒢) n)
      (∐ fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ↦
        Scheme.Hom.cohomology X.hom ℱ pq.1.1 ⊗
          Scheme.Hom.cohomology Y.hom 𝒢 pq.1.2) := by
  obtain ⟨κ, ⟨_, hκ⟩, _⟩ := cohomologyKunnethOverField_canonical X Y ℱ 𝒢 n
  letI := hκ
  exact ⟨(asIso κ).symm⟩

end AlgebraicGeometry.Scheme.Modules
