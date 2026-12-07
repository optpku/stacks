module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-!
# Canonical and chosen twist algebras

This owner contains the twist algebra interface and its canonical pullback data.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B sigma tau : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
  {calA : Nat -> sigma} {calB : Nat -> tau} [GradedRing calA] [GradedRing calB]

abbrev projTwistPullbackSection
    (P : Int -> (Proj calA).Modules)
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (n : Int) (U : (X.Opens)ᵒᵖ) :=
  ((Scheme.Modules.pullback r).obj (P n)).val.obj U

/-- Homogeneous sections become invertible on their corresponding positive standard opens.
This is the localization property needed to map Serre twists to a target twist algebra.
`HEq` identifies the products in degrees `d + (-d)` and `(-d) + d` with the degree-zero unit. -/
def projTwistSectionMapLocalizes
    (algebra : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} (Proj calA).sheaf Int)
    (sectionMap : ∀ d : Nat, AddCommGrpCat.of (calA d) ⟶ globalSections (algebra.obj d)) :
    Prop :=
  ∀ (d : Nat), 0 < d → ∀ f : calA d,
    let U := Proj.basicOpen calA (f : A)
    let s := (((algebra.obj (d : Int)).val.map
      (homOfLE (show U ≤ ⊤ from le_top)).op).hom) ((sectionMap d).hom f)
    ∃ t : (algebra.obj (-(d : Int))).val.obj (Opposite.op U),
      HEq (algebra.mul (Opposite.op U) (d : Int) (-(d : Int)) s t)
        (algebra.one (Opposite.op U)) ∧
      HEq (algebra.mul (Opposite.op U) (-(d : Int)) (d : Int) t s)
        (algebra.one (Opposite.op U))

/-- The actual integral Serre-twist algebra on `Proj calA`, together with explicit graded
algebra models for all of its pullbacks and the canonical nonnegative-degree section maps.
The identifications with the associated translated regular modules are required: local
invertibility of homogeneous sections alone also admits Frobenius-reindexed twists. -/
structure ProjTwistAlgebra (calA : Nat -> sigma) [GradedRing calA] where
  /-- The integral graded algebra sheaf of twists. -/
  algebra : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} (Proj calA).sheaf Int
  /-- Every integral twist is quasi-coherent. -/
  isQuasicoherent : forall d : Int, (algebra.obj d).IsQuasicoherent
  /-- The degree-zero twist is the structure sheaf. -/
  twist_zero : algebra.obj 0 ≅ SheafOfModules.unit (Proj calA).ringCatSheaf
  /-- The degree-zero twist identification carries the graded unit to the structure-sheaf unit. -/
  twist_zero_one : ∀ U : (Proj calA).Opensᵒᵖ,
    ((twist_zero.hom.val.app U).hom) (algebra.one U) =
      ((SheafOfModules.unit (Proj calA).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U
  /-- The canonical section map from each nonnegative graded-ring piece. -/
  sectionMap : forall d : Nat, AddCommGrpCat.of (calA d) ⟶ globalSections (algebra.obj d)
  /-- The algebra, including its unit and multiplication, is the canonical Serre algebra. -/
  algebra_eq_serre :
    algebra = Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA
  /-- Homogeneous sections are the canonical fractions `a/1`, under the above identification. -/
  sectionMap_eq_serre : ∀ d : Nat, HEq (sectionMap d)
    (AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d))
  /-- The degree-zero section map sends the graded unit to the algebra-sheaf unit. -/
  sectionMap_one :
    (sectionMap 0).hom
        (@GradedMonoid.GOne.one Nat (fun n : Nat => calA n) _ _) =
      algebra.one (Opposite.op ⊤)
  /-- The degree-zero section map is the canonical coefficient map, acting on the unit. -/
  sectionMap_zero : ∀ a : calA 0,
    (sectionMap 0).hom a =
      (((Scheme.ΓSpecIso (CommRingCat.of (calA 0))).inv ≫
        (Proj.toSpecZero calA).appTop).hom a) • algebra.one (Opposite.op ⊤)
  /-- The section maps preserve homogeneous multiplication. -/
  sectionMap_mul : ∀ (m n : Nat) (a : calA m) (b : calA n),
    (sectionMap (m + n)).hom ((SetLike.gMul calA).mul a b) =
      algebra.mul (Opposite.op ⊤) (m : Int) (n : Int)
        ((sectionMap m).hom a) ((sectionMap n).hom b)
  /-- Positive homogeneous sections have their standard-open inverses. -/
  sectionMap_localizes : projTwistSectionMapLocalizes algebra sectionMap
  /-- A coherent graded algebra model for the pullback along every scheme morphism. -/
  pullbackAlgebra : forall {X : Scheme.{u}} (_ : X ⟶ Proj calA),
    SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf Int
  /-- The coherent graded pullback data for every scheme morphism. -/
  pullbackData : forall {X : Scheme.{u}} (r : X ⟶ Proj calA),
    Scheme.RelativeProjGradedPullback r algebra (pullbackAlgebra r)
  /-- The chosen pullback operations are the canonical ones on the pulled-back modules.

  Without this condition, the same underlying modules could be equipped with independently
  rescaled units and products, and a purported comparison at degree zero would be forced to
  preserve incompatible choices. -/
  pullbackData_isCanonical :
    ∀ {X : Scheme.{u}} (r : X ⟶ Proj calA),
      (pullbackData r).pullbackOne = Scheme.Modules.GradedAlgebra.pullbackOne r algebra ∧
        (pullbackData r).pullbackMul = Scheme.Modules.GradedAlgebra.pullbackMul r algebra

namespace ProjTwistAlgebra

/-- Build a coherent twist algebra from a graded algebra sheaf, its section presentation, and
explicit canonical graded algebra models for all pullbacks. -/
noncomputable def ofPullback
    (algebra : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} (Proj calA).sheaf Int)
    (isQuasicoherent : forall d : Int, (algebra.obj d).IsQuasicoherent)
    (twist_zero : algebra.obj 0 ≅ SheafOfModules.unit (Proj calA).ringCatSheaf)
    (twist_zero_one : ∀ U : (Proj calA).Opensᵒᵖ,
      ((twist_zero.hom.val.app U).hom) (algebra.one U) =
        ((SheafOfModules.unit (Proj calA).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U)
    (sectionMap : forall d : Nat, AddCommGrpCat.of (calA d) ⟶ globalSections (algebra.obj d))
    (sectionMap_one :
      (sectionMap 0).hom
          (@GradedMonoid.GOne.one Nat (fun n : Nat => calA n) _ _) =
        algebra.one (Opposite.op ⊤))
    (sectionMap_mul : ∀ (m n : Nat) (a : calA m) (b : calA n),
      (sectionMap (m + n)).hom ((SetLike.gMul calA).mul a b) =
        algebra.mul (Opposite.op ⊤) (m : Int) (n : Int)
          ((sectionMap m).hom a) ((sectionMap n).hom b))
    (sectionMap_zero : ∀ a : calA 0,
      (sectionMap 0).hom a =
        (((Scheme.ΓSpecIso (CommRingCat.of (calA 0))).inv ≫
          (Proj.toSpecZero calA).appTop).hom a) • algebra.one (Opposite.op ⊤))
    (sectionMap_localizes : projTwistSectionMapLocalizes algebra sectionMap)
    (pullbackAlgebra : forall {X : Scheme.{u}} (_ : X ⟶ Proj calA),
      SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} X.sheaf Int)
    (pullbackData : forall {X : Scheme.{u}} (r : X ⟶ Proj calA),
      Scheme.RelativeProjGradedPullback r algebra (pullbackAlgebra r))
    (pullbackData_isCanonical :
      ∀ {X : Scheme.{u}} (r : X ⟶ Proj calA),
        (pullbackData r).pullbackOne = Scheme.Modules.GradedAlgebra.pullbackOne r algebra ∧
          (pullbackData r).pullbackMul = Scheme.Modules.GradedAlgebra.pullbackMul r algebra)
    (algebra_eq_serre :
      algebra = Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA)
    (sectionMap_eq_serre : ∀ d : Nat, HEq (sectionMap d)
      (AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d))) :
    ProjTwistAlgebra calA where
  algebra := algebra
  isQuasicoherent := isQuasicoherent
  twist_zero := twist_zero
  twist_zero_one := twist_zero_one
  sectionMap := sectionMap
  algebra_eq_serre := algebra_eq_serre
  sectionMap_eq_serre := sectionMap_eq_serre
  sectionMap_one := sectionMap_one
  sectionMap_mul := sectionMap_mul
  sectionMap_localizes := sectionMap_localizes
  sectionMap_zero := sectionMap_zero
  pullbackAlgebra := pullbackAlgebra
  pullbackData := pullbackData
  pullbackData_isCanonical := pullbackData_isCanonical

/-- Multiplying a structure-sheaf section by the canonical degree-zero unit preserves
its underlying localized fraction. -/
theorem canonical_smul_one_val
    {A : Type u} [CommRing A] (calA : Nat → Submodule ℤ A) [GradedAlgebra calA]
    (U : (Proj calA).Opensᵒᵖ) (r : (Proj calA).ringCatSheaf.obj.obj U)
    (x : U.unop) :
    ((r • Proj.AssociatedModule.CanonicalAlgebra.one calA U).1 x).1 = (r.1 x).val := by
  change (((Proj.stalkIso calA x.1).hom.hom
    (((Proj calA).presheaf.germ U.unop x.1 x.2).hom r)) •
      (Proj.AssociatedModule.CanonicalAlgebra.oneAtPoint calA x.1)).1 = _
  calc
    _ = ((r.1 x) • Proj.AssociatedModule.CanonicalAlgebra.oneAtPoint calA x.1).1 :=
      congrArg (fun z : HomogeneousLocalization calA
        x.1.asHomogeneousIdeal.toIdeal.primeCompl ↦
        (z • Proj.AssociatedModule.CanonicalAlgebra.oneAtPoint calA x.1).1)
        (Proj.stalkIso'_germ calA U.unop x.1 x.2 r)
    _ = _ := by
      change (r.1 x).val * 1 = _
      exact mul_one _

/-- The explicit same-fraction inverse is a right inverse of the canonical unit map. -/
theorem canonical_unitHom_unitInv
    {A : Type u} [CommRing A] (calA : Nat → Submodule ℤ A) [GradedAlgebra calA] :
    Proj.AssociatedModule.CanonicalAlgebra.unitHom calA ≫
      Proj.AssociatedModule.CanonicalAlgebra.unitInv calA = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  exact (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization_val calA _
    ((r • Proj.AssociatedModule.CanonicalAlgebra.one calA U).1 x)).trans
      (canonical_smul_one_val calA U r x)

/-- The explicit same-fraction inverse is a left inverse of the canonical unit map. -/
theorem canonical_unitInv_unitHom
    {A : Type u} [CommRing A] (calA : Nat → Submodule ℤ A) [GradedAlgebra calA] :
    Proj.AssociatedModule.CanonicalAlgebra.unitInv calA ≫
      Proj.AssociatedModule.CanonicalAlgebra.unitHom calA = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  apply Subtype.ext
  exact (canonical_smul_one_val calA U
    (Proj.AssociatedModule.CanonicalAlgebra.zeroSection calA U s) x).trans
      (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization_val calA _ (s.1 x))

/-- The actual homogeneous-section maps into the canonical Serre twists. -/
noncomputable def canonicalSectionMap
    {A : Type u} [CommRing A] (calA : Nat → Submodule ℤ A) [GradedAlgebra calA] :
    ∀ d : Nat, AddCommGrpCat.of (calA d) ⟶
      globalSections ((Proj.AssociatedModule.CanonicalAlgebra.algebra calA).obj d) :=
  fun d ↦ AddCommGrpCat.ofHom
    { toFun := fun a ↦
        Proj.AssociatedModule.degreeZeroToGlobalSections calA
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading calA) (d : Int))
          ⟨a, by simpa⟩
      map_zero' := map_zero _
      map_add' := fun a b ↦
        (Proj.AssociatedModule.degreeZeroToGlobalSections calA
          (GradedModule.shiftGrading
            (DirectSum.Decomposition.natToIntGrading calA) (d : Int))).map_add
          ⟨a, by simpa⟩ ⟨b, by simpa⟩ }

/-- The actual homogeneous-section maps have the canonical coefficient action, and on
`D₊(f)` the section `f` has the inverse fraction `1/f`. -/
theorem canonicalSectionMap_spec
    {A : Type u} [CommRing A] (calA : Nat → Submodule ℤ A) [GradedAlgebra calA] :
    (∀ a : calA 0,
      (canonicalSectionMap calA 0).hom a =
        (((Scheme.ΓSpecIso (CommRingCat.of (calA 0))).inv ≫
          (Proj.toSpecZero calA).appTop).hom a) •
            (Proj.AssociatedModule.CanonicalAlgebra.algebra calA).one (Opposite.op ⊤)) ∧
      projTwistSectionMapLocalizes
        (Proj.AssociatedModule.CanonicalAlgebra.algebra calA) (canonicalSectionMap calA) := sorry

/-! The following interface is the general graded-ring version of `canonical`.  The
submodule version above is retained as a compatibility facade for existing users. -/

/-- The canonical section map for an arbitrary `SetLike` graded ring. -/
noncomputable def canonicalOfGradedRingSectionMap
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ∀ d : Nat, AddCommGrpCat.of (calA d) ⟶
      globalSections ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj d) :=
  fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)

theorem canonicalOfGradedRing_isQuasicoherent
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ∀ d : Int,
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj d).IsQuasicoherent := sorry

theorem canonicalOfGradedRing_twist_zero_one
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ∀ U : (Proj calA).Opensᵒᵖ,
      (((Proj.AssociatedModule.CanonicalAlgebra.unitIsoOfGradedRing calA).inv.val.app U).hom)
          ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one U) =
        ((SheafOfModules.unit (Proj calA).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U := by
  intro U
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalizationOfGradedRing calA _
    (Proj.AssociatedModule.CanonicalAlgebra.WithScalars.oneAtPoint calA
      (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading calA)
      (fun _ ↦ rfl) x.1)).val = _
  exact (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalizationOfGradedRing_val
    calA _ _).trans HomogeneousLocalization.val_one.symm

theorem canonicalOfGradedRing_sectionMap_spec
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    (∀ a : calA 0,
      (canonicalOfGradedRingSectionMap calA 0).hom a =
        (((Scheme.ΓSpecIso (CommRingCat.of (calA 0))).inv ≫
          (Proj.toSpecZero calA).appTop).hom a) •
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one
            (Opposite.op ⊤)) ∧
      projTwistSectionMapLocalizes
        (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA)
        (canonicalOfGradedRingSectionMap calA) := sorry

theorem canonicalOfGradedRing_sectionMap_one
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    (canonicalOfGradedRingSectionMap calA 0).hom
        (@GradedMonoid.GOne.one Nat (fun n : Nat => calA n) _ _) =
      (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one
        (Opposite.op ⊤) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change LocalizedModule.mk
    ((@GradedMonoid.GOne.one Nat (fun n : Nat => calA n) _ _) : A) 1 =
      (1 : LocalizedModule (x.1 : Proj calA).asHomogeneousIdeal.toIdeal.primeCompl A)
  rw [SetLike.coe_gOne]
  exact OreLocalization.one_def.symm

theorem canonicalOfGradedRing_sectionMap_mul
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ∀ (m n : Nat) (a : calA m) (b : calA n),
      (canonicalOfGradedRingSectionMap calA (m + n)).hom
          ((SetLike.gMul calA).mul a b) =
        (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).mul
          (Opposite.op ⊤) (m : Int) (n : Int)
          ((canonicalOfGradedRingSectionMap calA m).hom a)
          ((canonicalOfGradedRingSectionMap calA n).hom b) := by
  intro m n a b
  apply Subtype.ext
  funext x
  apply Subtype.ext
  change LocalizedModule.mk ((a : A) * (b : A)) 1 =
    LocalizedModule.mk (a : A) 1 * LocalizedModule.mk (b : A) 1
  have h := OreLocalization.oreDiv_mul_char (a : A) (b : A)
    (1 : (x.1 : Proj calA).asHomogeneousIdeal.toIdeal.primeCompl) 1 (a : A) 1 (by simp)
  set_option pp.all true in
    simpa only [one_mul] using h.symm

theorem canonicalOfGradedRing_pullback_map_one
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA]
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : X.Opensᵒᵖ) :
    (((Iso.refl ((Scheme.Modules.pullback r).obj
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj 0))).hom.val.app U).hom)
        (Scheme.Modules.GradedAlgebra.pullbackOne r
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA) U) =
      (Scheme.Modules.GradedAlgebra.pullback r
        (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA)).one U := by
  rfl

theorem canonicalOfGradedRing_pullback_map_mul
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA]
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : X.Opensᵒᵖ) (a b : Int)
    (x : ((Scheme.Modules.pullback r).obj
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj a)).val.obj U)
    (y : ((Scheme.Modules.pullback r).obj
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj b)).val.obj U) :
    (((Iso.refl ((Scheme.Modules.pullback r).obj
      ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj (a + b)))).hom.val.app U).hom)
        (Scheme.Modules.GradedAlgebra.pullbackMul r
          (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA) U a b x y) =
      (Scheme.Modules.GradedAlgebra.pullback r
        (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA)).mul U a b x y := by
  rfl

/- The pullback operation names above are intentionally exposed through the concrete
graded-algebra pullback API; the two named propositions are the only proof fields used
when assembling the canonical object. -/

noncomputable def canonicalOfGradedRing
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ProjTwistAlgebra calA := by
  let algebra := Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA
  let sectionMap := canonicalOfGradedRingSectionMap calA
  exact
    { algebra := algebra
      isQuasicoherent := canonicalOfGradedRing_isQuasicoherent calA
      twist_zero := (Proj.AssociatedModule.CanonicalAlgebra.unitIsoOfGradedRing calA).symm
      twist_zero_one := canonicalOfGradedRing_twist_zero_one calA
      sectionMap := sectionMap
      algebra_eq_serre := rfl
      sectionMap_eq_serre := fun _ ↦ HEq.rfl
      sectionMap_one := canonicalOfGradedRing_sectionMap_one calA
      sectionMap_mul := canonicalOfGradedRing_sectionMap_mul calA
      sectionMap_zero := (canonicalOfGradedRing_sectionMap_spec calA).1
      sectionMap_localizes := (canonicalOfGradedRing_sectionMap_spec calA).2
      pullbackAlgebra := fun {X} r ↦ Scheme.Modules.GradedAlgebra.pullback r algebra
      pullbackData := fun {X} r ↦
        { degreeIso := fun d ↦ Iso.refl _
          pullbackOne := Scheme.Modules.GradedAlgebra.pullbackOne r algebra
          pullbackMul := Scheme.Modules.GradedAlgebra.pullbackMul r algebra
          map_one := canonicalOfGradedRing_pullback_map_one calA r
          map_mul := canonicalOfGradedRing_pullback_map_mul calA r }
      pullbackData_isCanonical := by intro X r; exact ⟨rfl, rfl⟩ }

/-- The canonical coherent twist algebra for any graded ring, built from the Serre
 twisting sheaves. Submodule gradings are included as a specialization. -/
noncomputable def canonical
    {A : Type u} {sigma : Type u} [CommRing A] [SetLike sigma A]
    [AddSubgroupClass sigma A] (calA : Nat → sigma) [GradedRing calA] :
    ProjTwistAlgebra calA :=
  canonicalOfGradedRing calA

/-- The actual integral twist family underlying a coherent twist algebra. -/
abbrev actualTwist (P : ProjTwistAlgebra calA) : Int -> (Proj calA).Modules :=
  P.algebra.obj

/-- The canonical section maps underlying a coherent twist algebra. -/
abbrev actualSectionMap (P : ProjTwistAlgebra calA) :
    forall d : Nat, AddCommGrpCat.of (calA d) ⟶ globalSections (P.actualTwist d) :=
  P.sectionMap

/-- The degreewise pullback identification underlying a coherent twist algebra. -/
abbrev pullbackIso (P : ProjTwistAlgebra calA)
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (d : Int) :
    (Scheme.Modules.pullback r).obj (P.algebra.obj d) ≅ (P.pullbackAlgebra r).obj d :=
  (P.pullbackData r).degreeIso d

/-- The degree-zero unit on a pullback, transported from its coherent graded algebra model. -/
noncomputable def actualOne (P : ProjTwistAlgebra calA)
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ) :
    projTwistPullbackSection P.actualTwist r 0 U :=
  (P.pullbackData r).pullbackOne U

/-- Multiplication on pulled-back twists, transported from the coherent graded algebra model. -/
noncomputable def actualMul (P : ProjTwistAlgebra calA)
    {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ) (a b : Int)
    (x : projTwistPullbackSection P.actualTwist r a U)
    (y : projTwistPullbackSection P.actualTwist r b U) :
    projTwistPullbackSection P.actualTwist r (a + b) U :=
  (P.pullbackData r).pullbackMul U a b
    x y

/-- Transport to the coherent pullback model identifies the chosen unit and multiplication with
the graded algebra operations. -/
theorem spec (P : ProjTwistAlgebra calA) :
    (forall d : Int, (P.actualTwist d).IsQuasicoherent) /\
    (forall {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ),
      (((P.pullbackIso r 0).hom.val.app U).hom) (P.actualOne r U) =
        (P.pullbackAlgebra r).one U) /\
    forall {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ) (a b : Int)
      (x : projTwistPullbackSection P.actualTwist r a U)
      (y : projTwistPullbackSection P.actualTwist r b U),
      (((P.pullbackIso r (a + b)).hom.val.app U).hom) (P.actualMul r U a b x y) =
        (P.pullbackAlgebra r).mul U a b
          ((((P.pullbackIso r a).hom.val.app U).hom) x)
          ((((P.pullbackIso r b).hom.val.app U).hom) y) := by
  refine ⟨P.isQuasicoherent, ?_, ?_⟩
  · intro X r U
    exact (P.pullbackData r).map_one U
  · intro X r U a b x y
    exact (P.pullbackData r).map_mul U a b x y

end ProjTwistAlgebra

end

end AlgebraicGeometry
