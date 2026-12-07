module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ToSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.VanishingH1
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Cohomology over an affine base -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits CategoryTheory.Functor
open Opposite TopCat TopologicalSpace

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.RightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for definitional equality of higher direct images.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace CohomologyOverSections

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! A left exact functor sends a class of global cocycles to the global section
of the corresponding homology class. Only this direction is available without
an acyclicity argument. The construction uses the preserved kernel and then the
cokernel defining homology; it does not invert an unproved comparison. -/

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The canonical map from cycles after applying a left exact functor. -/
def cyclesComparison (K : ShortComplex C) : (K.map F).cycles ⟶ F.obj K.cycles :=
  (KernelFork.mapIsLimit _ K.cyclesIsKernel F).lift
    (KernelFork.ofι (K.map F).iCycles (K.map F).iCycles_g)

@[reassoc (attr := simp)]
theorem cyclesComparison_i (K : ShortComplex C) :
    cyclesComparison F K ≫ F.map K.iCycles = (K.map F).iCycles :=
  Fork.IsLimit.lift_ι _

/-- The cycles comparison is the unique comparison of the two actual kernel cones.
Its inverse is another limit lift, rather than the inverse of an admitted `IsIso`. -/
def cyclesComparisonIso (K : ShortComplex C) : (K.map F).cycles ≅ F.obj K.cycles :=
  IsLimit.conePointUniqueUpToIso (K.map F).cyclesIsKernel
    (KernelFork.mapIsLimit _ K.cyclesIsKernel F)

@[simp]
theorem cyclesComparisonIso_hom (K : ShortComplex C) :
    (cyclesComparisonIso F K).hom = cyclesComparison F K := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ K.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  rw [cyclesComparison_i]
  exact IsLimit.conePointUniqueUpToIso_hom_comp (K.map F).cyclesIsKernel
    (KernelFork.mapIsLimit _ K.cyclesIsKernel F) WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem toCycles_cyclesComparison (K : ShortComplex C) :
    (K.map F).toCycles ≫ cyclesComparison F K = F.map K.toCycles := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ K.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  simp only [Category.assoc, cyclesComparison_i, ShortComplex.toCycles_i,
    ← F.map_comp, KernelFork.map_ι, ShortComplex.toCycles_i]
  rfl

/-- The cocycle-class comparison `H(F(K)) ⟶ F(H(K))`. -/
def homologyComparison (K : ShortComplex C) :
    (K.map F).homology ⟶ F.obj K.homology :=
  (K.map F).descHomology (cyclesComparison F K ≫ F.map K.homologyπ) (by
    rw [← Category.assoc, toCycles_cyclesComparison, ← F.map_comp,
      K.toCycles_comp_homologyπ, F.map_zero])

/-! Aliases used by the affine-resolution interface.  They refer to the
canonical kernel and homology maps above and introduce no selected inverse. -/

abbrev leftExactCyclesIso (K : ShortComplex C) : (K.map F).cycles ≅ F.obj K.cycles :=
  cyclesComparisonIso F K

abbrev leftExactHomologyComparison (K : ShortComplex C) :
    (K.map F).homology ⟶ F.obj K.homology :=
  homologyComparison F K

@[reassoc (attr := simp)]
theorem homologyπ_homologyComparison (K : ShortComplex C) :
    (K.map F).homologyπ ≫ homologyComparison F K =
      cyclesComparison F K ≫ F.map K.homologyπ :=
  ShortComplex.π_descHomology _ _ _

/-- For a nonnegative complex the comparison on zeroth homology is already
invertible by left exactness; no acyclicity hypothesis is needed in degree zero. -/
def homologyZeroComparisonIso (K : CochainComplex C ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology 0) ≅
      F.obj (K.homology 0) :=
  (CochainComplex.isoHomologyπ₀ _).symm ≪≫ cyclesComparisonIso F (K.sc 0) ≪≫
    F.mapIso (CochainComplex.isoHomologyπ₀ K)

@[simp]
theorem homologyZeroComparisonIso_hom (K : CochainComplex C ℕ) :
    (homologyZeroComparisonIso F K).hom = homologyComparison F (K.sc 0) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  apply (cancel_epi (L.homologyπ 0)).mp
  change L.homologyπ 0 ≫
      ((CochainComplex.isoHomologyπ₀ L).inv ≫
        (cyclesComparisonIso F (K.sc 0)).hom ≫ F.map (K.homologyπ 0)) = _
  rw [← Category.assoc, ← Category.assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id, Category.id_comp, cyclesComparisonIso_hom]
  exact (homologyπ_homologyComparison F (K.sc 0)).symm

@[reassoc]
theorem cyclesComparison_naturality {K L : ShortComplex C} (φ : K ⟶ L) :
    ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫ cyclesComparison F L =
      cyclesComparison F K ≫ F.map (ShortComplex.cyclesMap φ) := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ L.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  erw [Category.assoc, cyclesComparison_i, ShortComplex.cyclesMap_i,
    Category.assoc, ← F.map_comp, ShortComplex.cyclesMap_i, F.map_comp,
    ← Category.assoc, cyclesComparison_i]
  rfl

@[reassoc]
theorem homologyComparison_naturality {K L : ShortComplex C} (φ : K ⟶ L) :
    ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫ homologyComparison F L =
      homologyComparison F K ≫ F.map (ShortComplex.homologyMap φ) := by
  apply (cancel_epi (K.map F).homologyπ).1
  let ψ : K.map F ⟶ L.map F := F.mapShortComplex.map φ
  change (K.map F).homologyπ ≫ (ShortComplex.homologyMap ψ ≫ _) = _
  rw [← Category.assoc, ShortComplex.homologyπ_naturality ψ, Category.assoc,
    homologyπ_homologyComparison, ← Category.assoc]
  change (ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫ cyclesComparison F L) ≫
    F.map L.homologyπ = _
  rw [cyclesComparison_naturality, Category.assoc, ← F.map_comp,
    ← ShortComplex.homologyπ_naturality, F.map_comp, ← Category.assoc,
    ← homologyπ_homologyComparison, Category.assoc]

end CohomologyOverSections

variable {S : Scheme.{u}}

/-- Affine sections on the specified represented target, retaining the `A` action. -/
abbrev affineSectionsFunctor {A : Type u} [CommRing A]
    (σA : Spec (CommRingCat.of A) ⟶ S) :
    (ofOver (Over.mk σA)).Modules ⥤ ModuleCat A :=
  toScheme (Over.mk σA) ⋙ moduleSpecΓFunctor (R := CommRingCat.of A)

abbrev affineBaseSectionsFunctor {A : Type u} [CommRing A]
    (σA : Spec (CommRingCat.of A) ⟶ S) :
    (ofOver (Over.mk σA)).Modules ⥤ ModuleCat A :=
  affineSectionsFunctor σA

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Left exactness is checked on the underlying additive sections at the actual chart.
In particular, this proof does not use an admitted exactness assertion for direct image. -/
instance affineSectionsFunctor_preservesFiniteLimits {A : Type u} [CommRing A]
    (σA : Spec (CommRingCat.of A) ⟶ S) :
    PreservesFiniteLimits (affineSectionsFunctor σA) := by
  let V := forget₂ (ModuleCat A) AddCommGrpCat
  let U : (smallEtaleSite (ofOver (Over.mk σA)))ᵒᵖ :=
    op ((schemeEtaleRingedHom (Over.mk σA)).base.obj
      ((smallEtaleToOpensRingedHom (Spec (CommRingCat.of A))).base.obj ⊤))
  letI : PreservesFiniteLimits (affineSectionsFunctor σA ⋙ V) := by
    change PreservesFiniteLimits
      (SheafOfModules.toSheaf (structureSheaf (ofOver (Over.mk σA))) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ AddCommGrpCat).obj U)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (affineSectionsFunctor σA) V

instance affineSectionsFunctor_additive {A : Type u} [CommRing A]
    (σA : Spec (CommRingCat.of A) ⟶ S)
    [Abelian (ofOver (Over.mk σA)).Modules] :
    (affineSectionsFunctor σA).Additive :=
  Functor.additive_of_preserves_binary_products (affineSectionsFunctor σA)

/-- Cohomology `H^i(X, ℱ)` as an `A`-module, realized as global sections of the scheme-module
image of `R^i f_* ℱ` on `Spec A`. -/
def cohomologyOver {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] (ℱ : X.Modules) (i : ℕ) :
    ModuleCat A :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
    ((toScheme (Over.mk σA)).obj (higherDirectImage f ℱ i))

/-- `cohomologyOver` is global sections of `toScheme` of the higher direct image. -/
theorem cohomologyOver_eq {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] (ℱ : X.Modules) (i : ℕ) :
    cohomologyOver σA f ℱ i =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
        ((toScheme (Over.mk σA)).obj (higherDirectImage f ℱ i)) :=
  rfl

/-! The objectwise cohomology construction is the object map of a canonical functor.
The functor is exposed separately so that its morphism formula and A-linearity are
available to consumers without unfolding the global-sections implementation. -/

def cohomologyOverFunctor {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] (i : ℕ) : X.Modules ⥤ ModuleCat A :=
  higherDirectImageFunctor f i ⋙ toScheme (Over.mk σA) ⋙
    moduleSpecΓFunctor (R := CommRingCat.of A)

@[simp]
theorem cohomologyOverFunctor_obj {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] (ℱ : X.Modules) (i : ℕ) :
    (cohomologyOverFunctor σA f i).obj ℱ = cohomologyOver σA f ℱ i := rfl

@[simp]
theorem cohomologyOverFunctor_map {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (i : ℕ) :
    (cohomologyOverFunctor σA f i).map φ =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map (higherDirectImageMap f φ i)) := rfl

@[simp]
theorem cohomologyOverFunctor_map_smul {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules] {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (i : ℕ)
    (a : A) (x : cohomologyOver σA f ℱ i) :
    ((cohomologyOverFunctor σA f i).map φ).hom (a • x) =
      a • ((cohomologyOverFunctor σA f i).map φ).hom x :=
  ((cohomologyOverFunctor σA f i).map φ).hom.map_smul a x

/-! The maps below retain the specified higher-direct-image comparisons.  They are
available for every structure morphism; only the forward-then-reverse identity needs
an affine morphism and quasi-coherent coefficients. -/

section AffineComparison

variable {A : Type u} [CommRing A] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules]

/-- Ordinary pushforward in degree zero and zero in positive degrees, evaluated as an
`A`-module by the same functor as `cohomologyOver`. -/
def affineCohomologyTarget (ℱ : X.Modules) (i : ℕ) : ModuleCat A :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
    ((toScheme (Over.mk σA)).obj ((pushforwardInDegree f i).obj ℱ))

def cohomologyOverResolution (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    ModuleCat A :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
    ((toScheme (Over.mk σA)).obj
      ((HomologicalComplex.homologyFunctor (ofOver (Over.mk σA)).Modules
        (ComplexShape.up ℕ) i).obj
        (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          I.cocomplex)))

/-- The actual complex obtained by taking affine sections term by term in `f_*I`. -/
def cohomologyOverSectionsComplex (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    CochainComplex (ModuleCat A) ℕ :=
  ((affineSectionsFunctor σA).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)

abbrev cohomologyOverResolutionComplex (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    CochainComplex (ModuleCat A) ℕ :=
  cohomologyOverSectionsComplex σA f ℱ I

@[simp]
theorem cohomologyOverSectionsComplex_X (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (n : ℕ) :
    (cohomologyOverSectionsComplex σA f ℱ I).X n =
      (affineSectionsFunctor σA).obj ((pushforward f).obj (I.cocomplex.X n)) := rfl

@[simp]
theorem cohomologyOverSectionsComplex_d (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (n m : ℕ) :
    (cohomologyOverSectionsComplex σA f ℱ I).d n m =
      (affineSectionsFunctor σA).map ((pushforward f).map (I.cocomplex.d n m)) := rfl

/-- Homology after taking sections, as opposed to sections after taking homology. -/
def cohomologyOverSectionsHomology (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    ModuleCat A :=
  (cohomologyOverSectionsComplex σA f ℱ I).homology i

abbrev cohomologyOverResolutionHomology (ℱ : X.Modules) (I : InjectiveResolution ℱ)
    (i : ℕ) : ModuleCat A :=
  cohomologyOverSectionsHomology σA f ℱ I i

/-- Send a class of global cocycles to the section of its sheaf homology class. -/
def cohomologyOverSectionsToResolution (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    cohomologyOverSectionsHomology σA f ℱ I i ⟶
      cohomologyOverResolution σA f ℱ I i :=
  CohomologyOverSections.homologyComparison (affineSectionsFunctor σA)
    ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc i)

abbrev cohomologyOverResolutionComparison (ℱ : X.Modules) (I : InjectiveResolution ℱ)
    (i : ℕ) :
    cohomologyOverResolutionHomology σA f ℱ I i ⟶ cohomologyOverResolution σA f ℱ I i :=
  cohomologyOverSectionsToResolution σA f ℱ I i

/-- On a global cocycle the comparison takes exactly its sheaf homology class. -/
@[reassoc]
theorem cohomologyOverSectionsToResolution_homologyπ (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    (cohomologyOverSectionsComplex σA f ℱ I).homologyπ i ≫
        cohomologyOverSectionsToResolution σA f ℱ I i =
      CohomologyOverSections.cyclesComparison (affineSectionsFunctor σA)
          ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex).sc i) ≫
        (affineSectionsFunctor σA).map
          ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex).homologyπ i) :=
  CohomologyOverSections.homologyπ_homologyComparison (affineSectionsFunctor σA)
    ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc i)

/-- Lift the affine inverse to the actual sections complex: the augmented cocycle in
degree zero and the zero map in every positive degree. -/
def affineCohomologySectionsInverse (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    affineCohomologyTarget σA f ℱ i ⟶ cohomologyOverSectionsHomology σA f ℱ I i :=
  match i with
  | 0 => I.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫
      (cohomologyOverSectionsComplex σA f ℱ I).homologyπ 0
  | _ + 1 => 0

@[simp]
theorem affineCohomologySectionsInverse_zero (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    affineCohomologySectionsInverse σA f ℱ I 0 =
      I.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫
        (cohomologyOverSectionsComplex σA f ℱ I).homologyπ 0 := rfl

@[simp]
theorem affineCohomologySectionsInverse_succ (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    affineCohomologySectionsInverse σA f ℱ I (i + 1) = 0 := rfl

/-- Apply affine global sections to the specified forward higher-direct-image comparison. -/
def affineCohomologyComparison (ℱ : X.Modules) (i : ℕ) :
    cohomologyOver σA f ℱ i ⟶ affineCohomologyTarget σA f ℱ i :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).map
    ((toScheme (Over.mk σA)).map (higherDirectImageComparison f ℱ i))

/-- Apply affine global sections to the specified reverse higher-direct-image comparison.
Its data need no vanishing or invertibility certificate. -/
def affineCohomologyInverse (ℱ : X.Modules) (i : ℕ) :
    affineCohomologyTarget σA f ℱ i ⟶ cohomologyOver σA f ℱ i :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).map
    ((toScheme (Over.mk σA)).map (higherDirectImageInverse f ℱ i))

/-- The forward-then-reverse identity uses affine quasi-coherent vanishing. -/
@[simp, reassoc]
theorem affineCohomologyComparison_inverse [Affine f]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    affineCohomologyComparison σA f ℱ i ≫ affineCohomologyInverse σA f ℱ i =
      𝟙 (cohomologyOver σA f ℱ i) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ = _
  rw [← Functor.map_comp, higherDirectImageComparison_inverse]
  exact ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map_id _

/-- The reverse-then-forward identity does not need affineness or quasi-coherence. -/
@[simp, reassoc]
theorem affineCohomologyInverse_comparison (ℱ : X.Modules) (i : ℕ) :
    affineCohomologyInverse σA f ℱ i ≫ affineCohomologyComparison σA f ℱ i =
      𝟙 (affineCohomologyTarget σA f ℱ i) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ = _
  rw [← Functor.map_comp, higherDirectImageInverse_comparison]
  exact ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map_id _

/-- Coefficient naturality of the forward comparison in every degree. -/
@[reassoc]
theorem affineCohomologyComparison_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (i : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map (higherDirectImageMap f φ i)) ≫
        affineCohomologyComparison σA f 𝒢 i =
      affineCohomologyComparison σA f ℱ i ≫
        (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map ((pushforwardInDegree f i).map φ)) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, ← Functor.map_comp, higherDirectImageComparison_naturality]

/-- Coefficient naturality of the reverse comparison in every degree. -/
@[reassoc]
theorem affineCohomologyInverse_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (i : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map ((pushforwardInDegree f i).map φ)) ≫
        affineCohomologyInverse σA f 𝒢 i =
      affineCohomologyInverse σA f ℱ i ≫
        (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map (higherDirectImageMap f φ i)) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, ← Functor.map_comp, higherDirectImageInverse_naturality]

@[simp]
theorem affineCohomologyComparison_smul (ℱ : X.Modules) (i : ℕ)
    (a : A) (x : cohomologyOver σA f ℱ i) :
    (affineCohomologyComparison σA f ℱ i).hom (a • x) =
      a • (affineCohomologyComparison σA f ℱ i).hom x :=
  (affineCohomologyComparison σA f ℱ i).hom.map_smul a x

@[simp]
theorem affineCohomologyInverse_smul (ℱ : X.Modules) (i : ℕ)
    (a : A) (x : affineCohomologyTarget σA f ℱ i) :
    (affineCohomologyInverse σA f ℱ i).hom (a • x) =
      a • (affineCohomologyInverse σA f ℱ i).hom x :=
  (affineCohomologyInverse σA f ℱ i).hom.map_smul a x

/-- Degree zero with the specified comparison maps, for every module and morphism. -/
def cohomologyOverZeroIso (ℱ : X.Modules) :
    cohomologyOver σA f ℱ 0 ≅ affineCohomologyTarget σA f ℱ 0 :=
  ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).mapIso
    (higherDirectImageZeroIso f ℱ)

@[simp]
theorem cohomologyOverZeroIso_hom (ℱ : X.Modules) :
    (cohomologyOverZeroIso σA f ℱ).hom = affineCohomologyComparison σA f ℱ 0 := rfl

@[simp]
theorem cohomologyOverZeroIso_inv (ℱ : X.Modules) :
    (cohomologyOverZeroIso σA f ℱ).inv = affineCohomologyInverse σA f ℱ 0 := rfl

/-- The zero-degree inverse retains the derived-functor unit. -/
theorem cohomologyOverZeroIso_inv_unit (ℱ : X.Modules) :
    (cohomologyOverZeroIso σA f ℱ).inv =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map ((pushforward f).toRightDerivedZero.app ℱ)) := rfl

/-- The resolution computation, retaining homology in the target module-sheaf category.
The further comparison with homology of the sections complex is a separate layer. -/
def cohomologyOverResolutionIso (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    cohomologyOver σA f ℱ i ≅
      cohomologyOverResolution σA f ℱ I i :=
  ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).mapIso
    (higherDirectImageResolutionIso f ℱ I i)

/-- The forward map is exactly the image of the specified resolution comparison. -/
@[simp]
theorem cohomologyOverResolutionIso_hom (ℱ : X.Modules) (I : InjectiveResolution ℱ)
    (i : ℕ) :
    (cohomologyOverResolutionIso σA f ℱ I i).hom =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map (higherDirectImageResolutionIso f ℱ I i).hom) := rfl

/-- The reverse map is exactly the image of the specified resolution inverse. -/
@[simp]
theorem cohomologyOverResolutionIso_inv (ℱ : X.Modules) (I : InjectiveResolution ℱ)
    (i : ℕ) :
    (cohomologyOverResolutionIso σA f ℱ I i).inv =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map (higherDirectImageResolutionIso f ℱ I i).inv) := rfl

/-- The canonical comparison from actual sections homology to affine-base cohomology.
No inverse to this map is chosen: its invertibility requires the Leray comparison. -/
def cohomologyOverSectionsComparison (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    cohomologyOverSectionsHomology σA f ℱ I i ⟶ cohomologyOver σA f ℱ i :=
  cohomologyOverSectionsToResolution σA f ℱ I i ≫
    (cohomologyOverResolutionIso σA f ℱ I i).inv

/-- Zeroth homology commutes with affine sections of the nonnegative pushforward
complex. Both maps are obtained from the actual kernel cones. -/
def cohomologyOverSectionsToResolutionZeroIso (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    cohomologyOverSectionsHomology σA f ℱ I 0 ≅
      cohomologyOverResolution σA f ℱ I 0 :=
  CohomologyOverSections.homologyZeroComparisonIso (affineSectionsFunctor σA)
    (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)

@[simp]
theorem cohomologyOverSectionsToResolutionZeroIso_hom
    (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    (cohomologyOverSectionsToResolutionZeroIso σA f ℱ I).hom =
      cohomologyOverSectionsToResolution σA f ℱ I 0 :=
  CohomologyOverSections.homologyZeroComparisonIso_hom (affineSectionsFunctor σA)
    (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)

/-- The specified sections-to-cohomology comparison has an explicit inverse in degree zero. -/
def cohomologyOverSectionsComparisonZeroIso (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    cohomologyOverSectionsHomology σA f ℱ I 0 ≅ cohomologyOver σA f ℱ 0 :=
  cohomologyOverSectionsToResolutionZeroIso σA f ℱ I ≪≫
    (cohomologyOverResolutionIso σA f ℱ I 0).symm

@[simp]
theorem cohomologyOverSectionsComparisonZeroIso_hom
    (ℱ : X.Modules) (I : InjectiveResolution ℱ) :
    (cohomologyOverSectionsComparisonZeroIso σA f ℱ I).hom =
      cohomologyOverSectionsComparison σA f ℱ I 0 := by
  simp [cohomologyOverSectionsComparisonZeroIso, cohomologyOverSectionsComparison]

@[simp]
theorem cohomologyOverSectionsComparison_def (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    cohomologyOverSectionsComparison σA f ℱ I i =
      cohomologyOverSectionsToResolution σA f ℱ I i ≫
        (cohomologyOverResolutionIso σA f ℱ I i).inv := rfl

/-- Normalization on the augmentation, before passing from cycles to homology. -/
theorem affineCohomologySectionsInverse_cycles_zero (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) :
    I.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫
        CohomologyOverSections.cyclesComparison (affineSectionsFunctor σA)
          ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex).sc 0) =
      (affineSectionsFunctor σA).map (I.toRightDerivedZero' (pushforward f)) := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _
    ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).sc 0).cyclesIsKernel (affineSectionsFunctor σA))
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  erw [Category.assoc, CohomologyOverSections.cyclesComparison_i]
  change I.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫
      (cohomologyOverSectionsComplex σA f ℱ I).iCycles 0 =
    (affineSectionsFunctor σA).map (I.toRightDerivedZero' (pushforward f)) ≫
      (affineSectionsFunctor σA).map _
  erw [← Functor.map_comp, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles]
  rfl

set_option maxHeartbeats 2000000 in
/-- The specified affine inverse factors through the actual sections complex in every
degree. This identifies its degree-zero map with the augmented cocycle, not just an
arbitrary inverse between isomorphic modules. -/
theorem affineCohomologySectionsInverse_comparison (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    affineCohomologySectionsInverse σA f ℱ I i ≫
        cohomologyOverSectionsComparison σA f ℱ I i =
      affineCohomologyInverse σA f ℱ i := by
  cases i with
  | zero =>
    let P := pushforward f
    let G := affineSectionsFunctor σA
    let K := (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let L := cohomologyOverSectionsComplex σA f ℱ I
    let a : affineCohomologyTarget σA f ℱ 0 ⟶ L.cycles 0 :=
      I.toRightDerivedZero' (P ⋙ G)
    let b : P.obj ℱ ⟶ K.cycles 0 := I.toRightDerivedZero' P
    let c : L.cycles 0 ⟶ G.obj (K.cycles 0) :=
      CohomologyOverSections.cyclesComparison G (K.sc 0)
    let q : L.homology 0 ⟶ G.obj (K.homology 0) :=
      cohomologyOverSectionsToResolution σA f ℱ I 0
    let e := I.isoRightDerivedObj P 0
    have hCycle : a ≫ c = G.map b :=
      affineCohomologySectionsInverse_cycles_zero σA f ℱ I
    have hClass : L.homologyπ 0 ≫ q = c ≫ G.map (K.homologyπ 0) :=
      cohomologyOverSectionsToResolution_homologyπ σA f ℱ I 0
    have hUnit : P.toRightDerivedZero.app ℱ = b ≫ K.homologyπ 0 ≫ e.inv :=
      I.toRightDerivedZero_eq P
    change (a ≫ L.homologyπ 0) ≫ (q ≫ G.map e.inv) =
      G.map (P.toRightDerivedZero.app ℱ)
    calc
      _ = a ≫ (L.homologyπ 0 ≫ q) ≫ G.map e.inv := by
        simp only [Category.assoc]
      _ = (a ≫ c) ≫ G.map (K.homologyπ 0) ≫ G.map e.inv := by
        rw [hClass]
        simp only [Category.assoc]
      _ = G.map b ≫ G.map (K.homologyπ 0) ≫ G.map e.inv :=
        congrArg (fun t => t ≫ G.map (K.homologyπ 0) ≫ G.map e.inv) hCycle
      _ = G.map (b ≫ K.homologyπ 0 ≫ e.inv) :=
        ((G.map_comp b (K.homologyπ 0 ≫ e.inv)).trans
          (congrArg (fun t => G.map b ≫ t) (G.map_comp (K.homologyπ 0) e.inv))).symm
      _ = _ := congrArg G.map hUnit.symm
  | succ i =>
    change (0 : _ ⟶ cohomologyOverSectionsHomology σA f ℱ I (i + 1)) ≫ _ =
      (affineSectionsFunctor σA).map (0 : _ ⟶ higherDirectImage f ℱ (i + 1))
    rw [zero_comp, Functor.map_zero]

/-- The explicit augmented-cocycle lift is the affine reverse map transported
through the two-sided degree-zero sections comparison. -/
theorem affineCohomologySectionsInverse_zero_eq (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) :
    affineCohomologySectionsInverse σA f ℱ I 0 =
      affineCohomologyInverse σA f ℱ 0 ≫
        (cohomologyOverSectionsComparisonZeroIso σA f ℱ I).inv := by
  apply (cancel_mono (cohomologyOverSectionsComparisonZeroIso σA f ℱ I).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    cohomologyOverSectionsComparisonZeroIso_hom]
  exact affineCohomologySectionsInverse_comparison σA f ℱ I 0

@[simp]
theorem cohomologyOverSectionsComparison_smul (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) (a : A)
    (x : cohomologyOverSectionsHomology σA f ℱ I i) :
    (cohomologyOverSectionsComparison σA f ℱ I i).hom (a • x) =
      a • (cohomologyOverSectionsComparison σA f ℱ I i).hom x :=
  (cohomologyOverSectionsComparison σA f ℱ I i).hom.map_smul a x

@[simp]
theorem affineCohomologySectionsInverse_smul (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) (a : A)
    (x : affineCohomologyTarget σA f ℱ i) :
    (affineCohomologySectionsInverse σA f ℱ I i).hom (a • x) =
      a • (affineCohomologySectionsInverse σA f ℱ I i).hom x :=
  (affineCohomologySectionsInverse σA f ℱ I i).hom.map_smul a x

/-- The augmented-cocycle lift is natural in coefficients and compatible cochain maps. -/
@[reassoc]
theorem affineCohomologySectionsInverse_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (I : InjectiveResolution ℱ) (J : InjectiveResolution 𝒢)
    (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0)
    (i : ℕ) :
    (affineSectionsFunctor σA).map ((pushforwardInDegree f i).map φ) ≫
        affineCohomologySectionsInverse σA f 𝒢 J i =
      affineCohomologySectionsInverse σA f ℱ I i ≫
        HomologicalComplex.homologyMap
          (((affineSectionsFunctor σA).mapHomologicalComplex (ComplexShape.up ℕ)).map
            (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)) i := by
  cases i with
  | zero =>
    change (pushforward f ⋙ affineSectionsFunctor σA).map φ ≫
        (J.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫ _) =
      (I.toRightDerivedZero' (pushforward f ⋙ affineSectionsFunctor σA) ≫ _) ≫ _
    erw [← Category.assoc,
      InjectiveResolution.toRightDerivedZero'_naturality φ I J ψ hψ
        (pushforward f ⋙ affineSectionsFunctor σA), Category.assoc,
      ← HomologicalComplex.homologyπ_naturality]
    simp only [Category.assoc]
    rfl
  | succ i =>
    change _ ≫ (0 : _ ⟶ cohomologyOverSectionsHomology σA f 𝒢 J (i + 1)) =
      (0 : _ ⟶ cohomologyOverSectionsHomology σA f ℱ I (i + 1)) ≫ _
    rw [comp_zero, zero_comp]

/-- The resolution comparison respects every compatible cochain map. -/
@[reassoc]
theorem cohomologyOverResolutionIso_hom_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (I : InjectiveResolution ℱ) (J : InjectiveResolution 𝒢)
    (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0)
    (i : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map (higherDirectImageMap f φ i)) ≫
        (cohomologyOverResolutionIso σA f 𝒢 J i).hom =
      (cohomologyOverResolutionIso σA f ℱ I i).hom ≫
        (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map
            (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
              HomologicalComplex.homologyFunctor (ofOver (Over.mk σA)).Modules
                (ComplexShape.up ℕ) i).map ψ)) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map)
    (higherDirectImageResolutionIso_hom_naturality f φ I J ψ hψ i)

/-- The inverse resolution computation respects the same compatible cochain maps. -/
@[reassoc]
theorem cohomologyOverResolutionIso_inv_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (I : InjectiveResolution ℱ) (J : InjectiveResolution 𝒢)
    (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0)
    (i : ℕ) :
    (cohomologyOverResolutionIso σA f ℱ I i).inv ≫
        (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map (higherDirectImageMap f φ i)) =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map
            (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
              HomologicalComplex.homologyFunctor (ofOver (Over.mk σA)).Modules
                (ComplexShape.up ℕ) i).map ψ)) ≫
        (cohomologyOverResolutionIso σA f 𝒢 J i).inv := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map)
    (InjectiveResolution.isoRightDerivedObj_inv_naturality φ I J ψ hψ (pushforward f) i)

/-- The cocycle-class comparison respects every map of complexes, without a
compatibility condition on the augmentations. -/
@[reassoc]
theorem cohomologyOverSectionsToResolution_naturality {ℱ 𝒢 : X.Modules}
    (I : InjectiveResolution ℱ) (J : InjectiveResolution 𝒢)
    (ψ : I.cocomplex ⟶ J.cocomplex) (i : ℕ) :
    HomologicalComplex.homologyMap
        (((affineSectionsFunctor σA).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)) i ≫
        cohomologyOverSectionsToResolution σA f 𝒢 J i =
      cohomologyOverSectionsToResolution σA f ℱ I i ≫
        (affineSectionsFunctor σA).map
          (HomologicalComplex.homologyMap
            (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) i) :=
  CohomologyOverSections.homologyComparison_naturality (affineSectionsFunctor σA)
    ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) i).map
      (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ))

/-- Compatibility with a coefficient morphism and any lift to injective resolutions. -/
@[reassoc]
theorem cohomologyOverSectionsComparison_naturality {ℱ 𝒢 : X.Modules}
    (φ : ℱ ⟶ 𝒢) (I : InjectiveResolution ℱ) (J : InjectiveResolution 𝒢)
    (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0)
    (i : ℕ) :
    HomologicalComplex.homologyMap
        (((affineSectionsFunctor σA).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)) i ≫
        cohomologyOverSectionsComparison σA f 𝒢 J i =
      cohomologyOverSectionsComparison σA f ℱ I i ≫
        (cohomologyOverFunctor σA f i).map φ := by
  dsimp only [cohomologyOverSectionsComparison]
  erw [← Category.assoc, cohomologyOverSectionsToResolution_naturality, Category.assoc]
  exact congrArg (fun t => cohomologyOverSectionsToResolution σA f ℱ I i ≫ t)
    (cohomologyOverResolutionIso_inv_naturality σA f φ I J ψ hψ i).symm

@[simp]
theorem cohomologyOverResolutionIso_hom_smul (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) (a : A) (x : cohomologyOver σA f ℱ i) :
    (cohomologyOverResolutionIso σA f ℱ I i).hom.hom (a • x) =
      a • (cohomologyOverResolutionIso σA f ℱ I i).hom.hom x :=
  (cohomologyOverResolutionIso σA f ℱ I i).hom.hom.map_smul a x

@[simp]
theorem cohomologyOverResolutionIso_inv_smul (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) (a : A)
    (x : (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
      ((toScheme (Over.mk σA)).obj
        ((HomologicalComplex.homologyFunctor (ofOver (Over.mk σA)).Modules
          (ComplexShape.up ℕ) i).obj
          (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex)))) :
    (cohomologyOverResolutionIso σA f ℱ I i).inv.hom (a • x) =
      a • (cohomologyOverResolutionIso σA f ℱ I i).inv.hom x :=
  (cohomologyOverResolutionIso σA f ℱ I i).inv.hom.map_smul a x

/-- The affine forward comparison factors through any specified resolution computation. -/
theorem affineCohomologyComparison_resolution (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    affineCohomologyComparison σA f ℱ i =
      (cohomologyOverResolutionIso σA f ℱ I i).hom ≫
        (moduleSpecΓFunctor (R := CommRingCat.of A)).map
          ((toScheme (Over.mk σA)).map
            ((higherDirectImageResolutionIso f ℱ I i).inv ≫
              higherDirectImageComparison f ℱ i)) := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The affine reverse comparison factors through the same resolution computation. -/
theorem affineCohomologyInverse_resolution (ℱ : X.Modules)
    (I : InjectiveResolution ℱ) (i : ℕ) :
    affineCohomologyInverse σA f ℱ i =
      (moduleSpecΓFunctor (R := CommRingCat.of A)).map
        ((toScheme (Over.mk σA)).map
          (higherDirectImageInverse f ℱ i ≫
            (higherDirectImageResolutionIso f ℱ I i).hom)) ≫
        (cohomologyOverResolutionIso σA f ℱ I i).inv := by
  change ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ =
    ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _ ≫
      ((toScheme (Over.mk σA)) ⋙ (moduleSpecΓFunctor (R := CommRingCat.of A))).map _
  rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AffineComparison

/-- Affine-base cohomology, after forgetting scalars, is étale sheaf cohomology for a
quasi-coherent module under a quasi-compact and quasi-separated structure morphism. -/
theorem cohomologyOver_forget_isIsomorphic {A : Type u} [CommRing A]
    {X : AlgebraicSpace S} (σA : Spec (CommRingCat.of A) ⟶ S)
    (f : X ⟶ ofOver (Over.mk σA)) [QuasiCompact f] [QuasiSeparated f]
    [Abelian X.Modules] [Abelian (ofOver (Over.mk σA)).Modules]
    [HasInjectiveResolutions X.Modules]
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic ((forget₂ (ModuleCat A) AddCommGrpCat).obj (cohomologyOver σA f ℱ i))
      (AlgebraicGeometry.AlgebraicSpace.cohomology X ℱ i) := sorry

end AlgebraicGeometry.AlgebraicSpace.Modules
