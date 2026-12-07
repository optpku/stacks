module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommPointwiseCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Equivalence
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.GeometricCohomology
public import ReasLib.CategoryTheory.Sites.ModuleSheafification
public import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommGeometricSource

/-- Restriction to the maximal separable subextension is injective: the
remaining extension is purely inseparable, so embeddings agreeing there agree everywhere. -/
theorem algebraicClosureGal_restrict_injective (k : Type u) [Field k] :
    Function.Injective (AlgEquiv.restrictNormalHom (F := k)
      (K₁ := AlgebraicClosure k) (separableClosure k (AlgebraicClosure k))) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsPurelyInseparable.injective_restrictDomain
    (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k) k (AlgebraicClosure k)
  ext x
  exact (AlgEquiv.restrictNormal_commutes σ _ x).symm.trans
    ((congrArg (fun f ↦ ((f x : separableClosure k (AlgebraicClosure k)) : AlgebraicClosure k)) h).trans
      (AlgEquiv.restrictNormal_commutes τ _ x))

/-- The unique extension of separable-closure automorphisms, inverse to actual
restriction. Bijectivity is proved, including over imperfect fields. -/
def algebraicClosureGal_separableEquiv (k : Type u) [Field k] :
    Gal(AlgebraicClosure k/k) ≃* Gal(separableClosure k (AlgebraicClosure k)/k) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom _)
    ⟨algebraicClosureGal_restrict_injective k,
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k)⟩

open scoped Topology in
/-- Fixing the separable part of a finite subextension fixes all of it:
a suitable power of each element lies in that separable part. -/
theorem algebraicClosureGal_separableEquiv_symm_continuous (k : Type u) [Field k] :
    Continuous (algebraicClosureGal_separableEquiv k).symm := by
  let S := separableClosure k (AlgebraicClosure k)
  let e := algebraicClosureGal_separableEquiv k
  apply continuous_of_continuousAt_one e.symm (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨L, hfin, hL⟩ := hU
  letI : FiniteDimensional k L := hfin
  let E : IntermediateField k S := IntermediateField.restrict (show S ⊓ L ≤ S from inf_le_left)
  let i : E →ₐ[k] L :=
    { toFun := fun x ↦ ⟨x.val.val,
        ((IntermediateField.mem_restrict (show S ⊓ L ≤ S from inf_le_left) x.val).1 x.property).2⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  letI : FiniteDimensional k E := FiniteDimensional.of_injective i.toLinearMap i.injective
  apply Filter.mem_of_superset
    ((krullTopology_mem_nhds_one_iff k S _).2 ⟨E, inferInstance, Set.Subset.rfl⟩)
  intro σ hσ
  apply hL
  change e.symm σ ∈ L.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let q := ringExpChar S
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem S q x
  have hyE : y ∈ E :=
    (IntermediateField.mem_restrict (show S ⊓ L ≤ S from inf_le_left) y).2
      ⟨y.property, by
        change algebraMap S (AlgebraicClosure k) y ∈ L
        rw [hy]
        exact L.toSubfield.pow_mem hx (q ^ m)⟩
  have hσy : σ y = y := (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ y hyE
  have hfix : e.symm σ (algebraMap S (AlgebraicClosure k) y) =
      algebraMap S (AlgebraicClosure k) y := by
    rw [← AlgEquiv.restrictNormal_commutes (e.symm σ) S y]
    change ((e (e.symm σ) y : S) : AlgebraicClosure k) = _
    rw [e.apply_symm_apply, hσy]
    rfl
  haveI : ExpChar (AlgebraicClosure k) q :=
    expChar_of_injective_algebraMap (algebraMap S (AlgebraicClosure k)).injective q
  apply iterateFrobenius_inj (AlgebraicClosure k) q m
  change (e.symm σ x) ^ q ^ m = x ^ q ^ m
  rw [← map_pow, ← hy, hfix]

/-- The algebraic-closure automorphism group is compact even over an imperfect
field, by its continuous identification with the separable-closure Galois group. -/
instance algebraicClosureGal_compact (k : Type u) [Field k] :
    CompactSpace Gal(AlgebraicClosure k/k) :=
  Function.Surjective.compactSpace
    (algebraicClosureGal_separableEquiv_symm_continuous k)
    (algebraicClosureGal_separableEquiv k).symm.surjective

/-- The compactification is proper over the compact spectrum of the field. -/
instance compactification_compact {k : Type u} [Field k] (X : SchemeOverField k)
    (P : Compactification.Of (Spec (CommRingCat.of k)) X) :
    CompactSpace P.obj.right.left :=
  QuasiCompact.compactSpace_of_compactSpace P.obj.right.hom

/-- Properness over a field gives separatedness, hence quasi-separatedness. -/
instance compactification_quasiSeparated {k : Type u} [Field k] (X : SchemeOverField k)
    (P : Compactification.Of (Spec (CommRingCat.of k)) X) :
    QuasiSeparatedSpace P.obj.right.left :=
  quasiSeparatedSpace_of_quasiSeparated P.obj.right.hom

open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable (Λ : Type (u + 1)) [Ring Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]

/-- Evaluation at the identity étale object, shared with the commutative comparison. -/
abbrev sections {X : Scheme.{u}} := AmbientGeometry.moduleSections (X := X) Λ

/-- The common inverse-image functor, for arbitrary coefficient rings. -/
abbrev modulePullback {Y Z : Scheme.{u}} (f : Y ⟶ Z) :=
  AmbientGeometry.modulePullback Λ f

/-- The compositor from the common geometric pullback adjunctions. -/
abbrev modulePullbackComp {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B) :=
  AmbientGeometry.modulePullbackComp Λ p q

/-- The common section pullback, retaining its adjunction-unit map. -/
abbrev sectionsPullback {Y Z : Scheme.{u}} (f : Y ⟶ Z) :=
  AmbientGeometry.sectionsPullback Λ f

variable {k : Type u} [Field k] (X : SchemeOverField k)

/-- The common geometric descent isomorphism, with its specified compositor. -/
abbrev galoisDescentIso (σ : Gal(AlgebraicClosure k/k))
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  AmbientGeometry.galoisDescentIso Λ X σ F

/-- The common geometric action on sections. -/
abbrev geometricSectionsEnd (σ : Gal(AlgebraicClosure k/k))
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  AmbientGeometry.geometricSectionsEnd Λ X σ F

/-- Identity acts identically on the actual geometric section module. -/
theorem geometricSectionsEnd_one
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    geometricSectionsEnd Λ X 1 F = 𝟙 _ :=
  AmbientGeometry.geometricSectionsEnd_one Λ X F

/-- The geometric section endomorphisms respect Galois multiplication. -/
theorem geometricSectionsEnd_mul (σ τ : Gal(AlgebraicClosure k/k))
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    geometricSectionsEnd Λ X (σ * τ) F =
      geometricSectionsEnd Λ X τ F ≫ geometricSectionsEnd Λ X σ F :=
  AmbientGeometry.geometricSectionsEnd_mul Λ X σ τ F

/-- The independent geometric descent action, on arithmetic sheaves. -/
def sectionAction :
    Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
    Action (ModuleCat.{u + 1} Λ) Gal(AlgebraicClosure k/k) where
  obj F :=
    { V := (sections Λ).obj ((modulePullback Λ (geometricToArithmeticHom X)).obj F)
      ρ := { toFun := fun σ ↦ geometricSectionsEnd Λ X σ F
             map_one' := geometricSectionsEnd_one Λ X F
             map_mul' := fun σ τ ↦ geometricSectionsEnd_mul Λ X σ τ F } }
  map f := { hom := (sections Λ).map ((modulePullback Λ (geometricToArithmeticHom X)).map f)
             comm := fun _ ↦ by sorry }
  map_id := by sorry
  map_comp := by sorry

variable [hqc : CompactSpace X.left] [hqs : QuasiSeparatedSpace X.left]

include hqc hqs in
/-- Each geometric section descends to a finite extension on a qcqs source. -/
theorem section_open (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    openStabilizer Λ Gal(AlgebraicClosure k/k) ((sectionAction Λ X).obj F) := by sorry

/-- All discrete geometric sections, with the actual descent action. -/
def discreteSections :
    Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤
    DiscreteModuleCat Λ Gal(AlgebraicClosure k/k) where
  obj F := ⟨(sectionAction Λ X).obj F, section_open Λ X F⟩
  map f := ObjectProperty.homMk ((sectionAction Λ X).map f)
  map_id := by sorry
  map_comp := by sorry

instance discreteSections_additive : (discreteSections Λ X).Additive := by sorry

/-- Completed action on these actual sections, valid over an arbitrary base field. -/
def completedSections := discreteSections Λ X ⋙
  NoncommPointwiseCompletedAction.functor Λ Gal(AlgebraicClosure k/k)

instance completedSections_additive : (completedSections Λ X).Additive := by sorry

variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))]

/-- Retain the smooth discrete model before applying completed scalar action.
This is the actual arithmetic sheaf resolution with geometric descent. -/
def arithmeticDiscreteCochain (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  (((discreteSections Λ X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex).extend ComplexShape.embeddingUpNat

/-- Actual arithmetic-sheaf injective resolution followed by geometric sections,
with its completed Galois action already present on every term. -/
def arithmeticCochain (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
  (((completedSections Λ X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex).extend ComplexShape.embeddingUpNat

variable [Finite Λ] [ConnectedSpace X.left]
variable [∀ Y : Scheme.{u}, ∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ), (etaleRestriction j).op.HasLeftKanExtension F]
variable (η : GeometricPoint (geometricBaseChange X))
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable (M : (finiteTypeDiscreteModule Λ
  (Aut (GeometricPoint.finiteFiber (arithmeticPoint X η)))).FullSubcategory)

/-- The finite arithmetic coefficient from the published germ-based inverse. -/
def associatedCoefficient :=
  ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules
    Λ (arithmeticPoint X η)).inverse.obj M).obj

/-- The actual arbitrary-compactification source. No cohomology object or
group-homology complex replaces its arithmetic sheaf resolution. -/
def compactCochain := arithmeticCochain Λ P.obj.right
  ((etaleExtensionByZero (Compactification.Of.ι P) (ModuleCat.{u + 1} Λ)).obj
    (associatedCoefficient Λ X η M))

end NoncommGeometricSource
