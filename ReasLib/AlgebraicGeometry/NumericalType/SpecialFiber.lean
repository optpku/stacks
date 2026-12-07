module

public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.AlgebraicGeometry.NumericalType.Equivalence
public import ReasLib.Algebra.Category.CommAlgCat.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Model.Regular
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.GenusFormula
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.IntersectionProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.DimensionOne
import ReasLib.Topology.Sheaf.Cohomology.Noetherian
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Field
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace NumericalType

/-- A numerical type is the special-fibre type of a proper regular flat model with smooth,
geometrically integral one-dimensional generic fibre when its entries match the canonical
component multiplicities, residue-field degrees, component genera, and intersection degrees. -/
public def IsSpecialFiberType
    (T : NumericalType) (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1) : Prop :=
  ∃ e : Fin T.n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)),
    let κ := (Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)
    let component (i : Fin T.n) :=
      (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubscheme (e i)
    let componentMap (i : Fin T.n) :=
      (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubschemeι (e i) ≫
        f.fiberToSpecResidueField (IsLocalRing.closedPoint R)
    let componentInclusion (i : Fin T.n) :=
      (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubschemeι (e i) ≫
        f.fiberι (IsLocalRing.closedPoint R)
    let structureSheaf (i : Fin T.n) : (component i).Modules :=
      SheafOfModules.unit (component i).ringCatSheaf
    let χ01 (i : Fin T.n) (L : (component i).Modules) : ℤ :=
      (Scheme.Hom.cohomologyFinrank (componentMap i) L 0 : ℤ) -
        (Scheme.Hom.cohomologyFinrank (componentMap i) L 1 : ℤ)
    (
      (∀ i, T.multiplicity i = f.specialFiberMultiplicities (e i)) ∧
      (∀ i, T.weight i =
        Module.finrank κ
          ((CommAlgCat.forgetToModule κ).obj (Scheme.Hom.globalSectionsAlg (componentMap i)))) ∧
      (∀ i, T.weight i * T.componentGenus i =
        Scheme.Hom.cohomologyFinrank (componentMap i) (structureSheaf i) 1) ∧
      (∀ i j, T.intersection i j =
        χ01 i ((Scheme.Modules.pullback (componentInclusion i)).obj
          (f.specialFiberComponent (e j)).associatedSheaf) - χ01 i (structureSheaf i)))

/-- The matching conditions in `IsSpecialFiberType` are exactly the displayed componentwise
equalities for one equivalence with the irreducible components of the special fibre. -/
public theorem isSpecialFiberType_iff
    (T : NumericalType) (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1) :
    T.IsSpecialFiberType R K f h_generic ↔
      ∃ e : Fin T.n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)),
        let κ := (Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)
        let component (i : Fin T.n) :=
          (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubscheme (e i)
        let componentMap (i : Fin T.n) :=
          (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubschemeι (e i) ≫
            f.fiberToSpecResidueField (IsLocalRing.closedPoint R)
        let componentInclusion (i : Fin T.n) :=
          (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentSubschemeι (e i) ≫
            f.fiberι (IsLocalRing.closedPoint R)
        let structureSheaf (i : Fin T.n) : (component i).Modules :=
          SheafOfModules.unit (component i).ringCatSheaf
        let χ01 (i : Fin T.n) (L : (component i).Modules) : ℤ :=
          (Scheme.Hom.cohomologyFinrank (componentMap i) L 0 : ℤ) -
            (Scheme.Hom.cohomologyFinrank (componentMap i) L 1 : ℤ)
        (
          (∀ i, T.multiplicity i = f.specialFiberMultiplicities (e i)) ∧
          (∀ i, T.weight i =
            Module.finrank κ
              ((CommAlgCat.forgetToModule κ).obj
                (Scheme.Hom.globalSectionsAlg (componentMap i)))) ∧
          (∀ i, T.weight i * T.componentGenus i =
            Scheme.Hom.cohomologyFinrank (componentMap i) (structureSheaf i) 1) ∧
          (∀ i j, T.intersection i j =
            χ01 i ((Scheme.Modules.pullback (componentInclusion i)).obj
              (f.specialFiberComponent (e j)).associatedSheaf) - χ01 i (structureSheaf i))) := by
  rfl

/-- The proper geometrically integral generic fibre has the curve properties used by the genus formula. -/
private theorem specialFiber_genericCurve_properties {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (h : GeometricallyIntegral g) (hd : topologicalKrullDim Y = 1) :
    Curve (Over.mk g) ∧ Projective g ∧ Function.Bijective (globalSectionsMap g) := by
  letI := h
  letI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  letI : Curve (Over.mk g) :=
    { toVariety :=
        { toIsIntegral := inferInstanceAs (IsIntegral Y)
          toIsSeparated := inferInstanceAs (IsSeparated g)
          toFiniteType := inferInstanceAs (FiniteType g) }
      topologicalKrullDim_eq_one := hd }
  letI := HProjective.of_dimension_le_one g hd.le
  exact ⟨inferInstance, inferInstance, globalSectionsAlgebraMapBijectiveOfGeometricallyIntegral g⟩

/-- On a proper scheme of dimension at most one, only degrees zero and one contribute to the Euler characteristic. -/
private theorem specialFiber_eulerCharacteristic_eq_chi01 {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (hd : topologicalKrullDim Y ≤ 1) (F : Y.Modules) [F.IsCoherent] :
    eulerCharacteristic g F =
      (cohomologyFinrank g F 0 : ℤ) - (cohomologyFinrank g F 1 : ℤ) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  letI : CompactSpace (Spec (CommRingCat.of k)) := PrimeSpectrum.compactSpace (R := k)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  letI : IsNoetherian Y := AlgebraicGeometry.IsNoetherian.mk
  letI : TopologicalSpace.NoetherianSpace Y := inferInstance
  have hvan (p : ℕ) (hp : 1 < p) : cohomologyFinrank g F p = 0 := by
    have hz := Sheaf.isZero_higherCohomology_of_noetherianSpace_of_topologicalKrullDim_le
      (X := Y.carrier) 1 hd ((SheafOfModules.toSheaf Y.ringCatSheaf).obj F) hp
    have hz' := hz.of_iso (cohomologyForgetIso g F p)
    letI : Subsingleton (cohomology g F p) := AddCommGrpCat.subsingleton_of_isZero hz'
    exact Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic_def]
  rw [finsum_eq_sum_of_support_subset (s := {0, 1})]
  · simp [sub_eq_add_neg]
  · intro p hp
    by_contra h
    have hp' : 1 < p := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h
      omega
    simp [hvan p hp'] at hp

/-- Restriction from the global-sections field multiplies cohomology dimensions by its residue-field degree. -/
private theorem specialFiber_cohomologyFinrank_restrictScalars {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g] [IsIntegral Y]
    (F : Y.Modules) (p : ℕ) :
    cohomologyFinrank g F p =
      Module.finrank k (globalSectionsAlg g) * cohomologyFinrank Y.toSpecΓ F p := by
  letI : Field (globalSectionsAlg g) := globalSectionsField g
  letI : Algebra k (globalSectionsAlg g) := globalSectionsAlgebra g
  letI : Module (globalSectionsAlg g) (cohomology g F p) :=
    inferInstanceAs (Module Γ(Y, ⊤) (Scheme.Modules.cohomology F p))
  have hmap : globalSectionsMap Y.toSpecΓ = RingHom.id _ := by
    rw [globalSectionsMap_eq_appTop]
    change (((Scheme.ΓSpecIso Γ(Y, ⊤)).inv) ≫ Y.toSpecΓ.appTop).hom = _
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  unfold cohomologyFinrank
  rw [show cohomology Y.toSpecΓ F p = Scheme.Modules.cohomology F p by
    unfold cohomology cohomologyFunctor
    rw [hmap]
    rfl]
  letI : IsScalarTower k (globalSectionsAlg g) (cohomology g F p) :=
    ⟨fun a b m ↦ by
      change ((show globalSectionsAlg g from globalSectionsMap g a) * b) • m =
        (show globalSectionsAlg g from globalSectionsMap g a) • (b • m)
      exact @mul_smul Γ(Y, ⊤) (Scheme.Modules.cohomology F p) _ _
        (globalSectionsMap g a) b m⟩
  exact (Module.finrank_mul_finrank k (globalSectionsAlg g) (cohomology g F p)).symm

/-- The degree of an invertible module is the difference of its two-term Euler characteristic and that of the structure sheaf. -/
private theorem specialFiber_curveDegree_eq_chi01_sub {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (hd : topologicalKrullDim Y ≤ 1) (F : Y.Modules) [Scheme.Modules.Invertible F] :
    Scheme.Modules.curveDegreeOfInvertible g hd F =
      ((cohomologyFinrank g F 0 : ℤ) - (cohomologyFinrank g F 1 : ℤ)) -
        ((cohomologyFinrank g (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) 0 : ℤ) -
          (cohomologyFinrank g (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) 1 : ℤ)) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  rw [Scheme.Modules.curveDegreeOfInvertible_eq_eulerCharacteristic_sub_structureSheaf,
    specialFiber_eulerCharacteristic_eq_chi01 g hd F, specialFiber_eulerCharacteristic_eq_chi01 g hd (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)]


/-- A numerical type arising from such a special fibre has nonnegative genus. -/
public theorem genus_nonneg_of_isSpecialFiberType
    (T : NumericalType) (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1)
    (hT : T.IsSpecialFiberType R K f h_generic) :
    0 ≤ T.genus := by
  classical
  let g := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let C : SchemeOverField K := Over.mk g
  letI : Smooth g := h_generic.1
  letI : GeometricallyIntegral g := h_generic.2.1
  obtain ⟨hC, hproj, hΓ⟩ := specialFiber_genericCurve_properties g h_generic.2.1 h_generic.2.2
  letI : Curve C := hC
  letI : Smooth C.hom := h_generic.1
  letI : IsProper C.hom := inferInstanceAs
    (IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
  letI : Projective C.hom := hproj
  obtain ⟨e, hm, hw, hg, ha⟩ := hT
  let hd (i : Fin T.n) :=
    SpecialFiber.component_dimension_le_one C hΓ f (Iso.refl C) T.n e i
  have hgen (i : Fin T.n) : T.componentGenus i =
      cohomologyFinrank (SpecialFiber.component f (e i)).toSpecΓ
        (SheafOfModules.unit (SpecialFiber.component f (e i)).ringCatSheaf :
          (SpecialFiber.component f (e i)).Modules) 1 := by
    letI : IsIntegral (SpecialFiber.component f (e i)) :=
      AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
    letI : IsProper (SpecialFiber.componentToResidueField f (e i)) :=
      SpecialFiber.instIsProperComponentToResidueField f (e i)
    letI : Algebra
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        (globalSectionsAlg (SpecialFiber.componentToResidueField f (e i))) :=
      globalSectionsAlgebra (SpecialFiber.componentToResidueField f (e i))
    have hh := specialFiber_cohomologyFinrank_restrictScalars
      (k := (Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (SpecialFiber.componentToResidueField f (e i))
      (SheafOfModules.unit (SpecialFiber.component f (e i)).ringCatSheaf :
        (SpecialFiber.component f (e i)).Modules) 1
    have hw' := hw i
    change T.weight i = Module.finrank
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (globalSectionsAlg (SpecialFiber.componentToResidueField f (e i))) at hw'
    have hgi := hg i
    change T.weight i * T.componentGenus i =
      cohomologyFinrank
        (R := (Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        (SpecialFiber.componentToResidueField f (e i))
        (SheafOfModules.unit (SpecialFiber.component f (e i)).ringCatSheaf :
          (SpecialFiber.component f (e i)).Modules) 1 at hgi
    have hmul := hgi.trans hh
    apply mul_left_cancel₀ (ne_of_gt (T.weight_pos i))
    calc
      _ = _ := hmul
      _ = _ := congrArg
        (fun w : ℕ => w * cohomologyFinrank (SpecialFiber.component f (e i)).toSpecΓ
          (SheafOfModules.unit (SpecialFiber.component f (e i)).ringCatSheaf :
            (SpecialFiber.component f (e i)).Modules) 1) hw'.symm
  have hdeg (i j : Fin T.n) : T.intersection i j =
      SpecialFiber.componentDegree f (e i) (inferInstance) (hd i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (e i))).obj
          (f.specialFiberComponent (e j)).associatedSheaf) := by
    rw [ha i j, SpecialFiber.componentDegree, specialFiber_curveDegree_eq_chi01_sub]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hformula := SpecialFiber.genus_eq_specialFiber_formula R K π hπ C hΓ f
    (Iso.refl C) T.n e
  have heq : T.genus = (SchemeOverField.genus C h_generic.2.2 hΓ : ℤ) := by
    apply (NumericalType.genus_eq_iff _ _).2
    refine hformula.trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    letI : Algebra
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        (globalSectionsAlg (SpecialFiber.componentToResidueField f (e i))) :=
      globalSectionsAlgebra (SpecialFiber.componentToResidueField f (e i))
    have hw' := hw i
    change T.weight i = Module.finrank
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (globalSectionsAlg (SpecialFiber.componentToResidueField f (e i))) at hw'
    rw [← hm i, ← hw', ← hgen i, ← hdeg i i]
  rw [heq]
  exact Int.natCast_nonneg _

variable (R K : Type u)
variable [hCommRing : CommRing R] [hDomain : IsDomain R]
  [hDVR : IsDiscreteValuationRing R]
variable [hField : Field K] [hAlgebra : Algebra R K] [hFractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [hCurve : Curve C] [hSmooth : Smooth C.hom]
  [hProjective : Projective C.hom] [hProperC : IsProper C.hom]
variable (h_globalSections : Function.Bijective (Scheme.Hom.globalSectionsMap C.hom))
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [hFlat : Flat f] [hFiniteType : Scheme.Hom.FiniteType f]
  [hProper : IsProper f] [hRegular : Scheme.Regular X]
variable (genericFiberIso : C ≅ Over.mk
  (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))

section Construction

variable (h_component_proper :
  ∀ i, IsProper (SpecialFiber.componentToResidueField f (components i)))
variable (h_component_dimension :
  ∀ i, topologicalKrullDim (SpecialFiber.component f (components i)) ≤ 1)

include hCommRing hDomain hDVR hField hAlgebra hFractionRing hπ hCurve hSmooth
  hProjective hProperC h_globalSections hFlat hFiniteType hProper hRegular genericFiberIso
  components

/-- The special fibre in a proper regular model has at least one irreducible component. -/
theorem specialFiber_n_pos : 0 < n := by
  letI := regularModel_connectedSpace_specialFiber R K C h_globalSections f genericFiberIso
  obtain ⟨x⟩ := (inferInstance : Nonempty (f.fiber (IsLocalRing.closedPoint R)))
  exact lt_of_le_of_lt (Nat.zero_le _)
    (components.symm ⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩).isLt

/-- Every irreducible component of the special fibre has positive multiplicity. -/
theorem specialFiber_multiplicity_pos (i : Fin n) :
    0 < f.specialFiberMultiplicities (components i) := by
  rw [Scheme.Hom.specialFiberMultiplicities_apply]
  have h := (f.fiber (IsLocalRing.closedPoint R)).coe_irreducibleComponentMultiplicity
    (components i)
  have hpos := Module.length_pos
    (R := (f.fiber (IsLocalRing.closedPoint R)).presheaf.stalk
      (components i).2.1.genericPoint)
    (M := (f.fiber (IsLocalRing.closedPoint R)).presheaf.stalk
      (components i).2.1.genericPoint)
  rw [← h] at hpos
  exact_mod_cast hpos

/-- The residue-field degree of every irreducible component is positive. -/
theorem specialFiber_weight_pos (i : Fin n) :
    0 < Module.finrank
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      ((CommAlgCat.forgetToModule
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
        (Scheme.Hom.globalSectionsAlg
          (SpecialFiber.componentToResidueField f (components i)))) := by
  letI : Algebra
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i))) :=
    Scheme.Hom.globalSectionsAlgebra (SpecialFiber.componentToResidueField f (components i))
  letI : FiniteDimensional
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i))) :=
    @AlgebraicGeometry.globalSectionsFiniteDimensional _ _ _
      (SpecialFiber.componentToResidueField f (components i))
      (SpecialFiber.instIsProperComponentToResidueField f (components i))
  letI : Nonempty (⊤ : (SpecialFiber.component f (components i)).Opens) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (SpecialFiber.component f (components i)))
    exact ⟨⟨x, trivial⟩⟩
  letI : Nontrivial
      (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i))) :=
    inferInstanceAs (Nontrivial Γ(SpecialFiber.component f (components i), ⊤))
  change 0 < Module.finrank
    ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
    (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i)))
  exact Module.finrank_pos

/-- Pairwise component degrees give a symmetric intersection matrix. -/
theorem specialFiber_intersection_symmetric (i j : Fin n) :
    SpecialFiber.componentDegree f (components i) (h_component_proper i)
        (h_component_dimension i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
          (f.specialFiberComponent (components j)).associatedSheaf) =
      SpecialFiber.componentDegree f (components j) (h_component_proper j)
        (h_component_dimension j)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components j))).obj
          (f.specialFiberComponent (components i)).associatedSheaf) := by
  classical
  simpa only [SpecialFiber.intersectionForm, Matrix.toBilin'_single] using
    (SpecialFiber.intersectionForm_isSymm f n components h_component_proper
      h_component_dimension).eq (Pi.single i 1) (Pi.single j 1)

/-- Distinct special-fibre components have nonnegative intersection degree. -/
theorem specialFiber_intersection_offDiagonal_nonnegative
    (i j : Fin n) (hij : i ≠ j) :
    0 ≤ SpecialFiber.componentDegree f (components i) (h_component_proper i)
      (h_component_dimension i)
      ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
        (f.specialFiberComponent (components j)).associatedSheaf) := by
  classical
  simpa only [SpecialFiber.intersectionForm, Matrix.toBilin'_single] using
    (SpecialFiber.intersection_offDiagonal_nonnegative_of_regularModel
      C h_globalSections f genericFiberIso n components i j hij).1

/-- Every nonempty proper family of special-fibre components meets its complement. -/
theorem specialFiber_intersection_connected
    (I : Set (Fin n)) (hI : I.Nonempty) (hI_ne : I ≠ Set.univ) :
    ∃ i ∈ I, ∃ j ∉ I,
      SpecialFiber.componentDegree f (components i) (h_component_proper i)
        (h_component_dimension i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
          (f.specialFiberComponent (components j)).associatedSheaf) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply SpecialFiber.intersection_no_disconnected_subset_of_regularModel
    C h_globalSections f genericFiberIso n components
  refine ⟨I, hI, hI_ne, ?_⟩
  intro i hi j hj
  simpa only [SpecialFiber.intersectionForm, Matrix.toBilin'_single] using h i hi j hj

/-- The multiplicity-weighted intersection degree with every component vanishes. -/
theorem specialFiber_rowSum_eq_zero (i : Fin n) :
    ∑ j,
      SpecialFiber.componentDegree f (components i) (h_component_proper i)
          (h_component_dimension i)
          ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
            (f.specialFiberComponent (components j)).associatedSheaf) *
        (f.specialFiberMultiplicities (components j) : ℤ) = 0 := by
  classical
  have h := SpecialFiber.weighted_intersection_eq_zero_of_regularModel
    C h_globalSections f genericFiberIso n components i
  have hsymm := SpecialFiber.intersectionForm_isSymm f n components
    (fun j ↦ SpecialFiber.instIsProperComponentToResidueField f (components j))
    (fun j ↦ SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n
      components j)
  rw [hsymm.eq] at h
  simpa [SpecialFiber.intersectionForm, Matrix.toBilin'_apply, Pi.single_apply] using h

/-- Each pairwise component degree is divisible by the corresponding residue-field degree. -/
theorem specialFiber_weight_dvd (i j : Fin n) :
    ((Module.finrank
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      ((CommAlgCat.forgetToModule
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
        (Scheme.Hom.globalSectionsAlg
          (SpecialFiber.componentToResidueField f (components i)))) : ℤ) ∣
      SpecialFiber.componentDegree f (components i) (h_component_proper i)
        (h_component_dimension i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
          (f.specialFiberComponent (components j)).associatedSheaf)) := by
  letI := h_component_proper i
  letI : Algebra
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i))) :=
    Scheme.Hom.globalSectionsAlgebra (SpecialFiber.componentToResidueField f (components i))
  let L := (Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
    (f.specialFiberComponent (components j)).associatedSheaf
  have hL : Scheme.Modules.IsFiniteLocallyFreeOfRank 1 L :=
    Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible L
  change (Module.finrank
    ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
    (Scheme.Hom.globalSectionsAlg (SpecialFiber.componentToResidueField f (components i))) : ℤ) ∣
      @Scheme.Modules.curveDegree _ _ _
        (SpecialFiber.componentToResidueField f (components i)) (h_component_proper i)
        (h_component_dimension i) L 1 hL
  exact @SchemeOverField.GlobalSections.finrank_dvd_curveDegree _ _
    (Over.mk (SpecialFiber.componentToResidueField f (components i))) (h_component_proper i)
    (inferInstanceAs (IsReduced (SpecialFiber.component f (components i))))
    (inferInstanceAs (ConnectedSpace (SpecialFiber.component f (components i))))
    (h_component_dimension i) L 1 hL

/-- The numerical type determined by the special fibre of a regular proper model.

The displayed uniformizer and component proofs are retained as source-facing compatibility
parameters; the data uses the canonical choices supplied internally below. -/
public def ofSpecialFiber
    (h_component_proper :
      ∀ i, IsProper (SpecialFiber.componentToResidueField f (components i)))
    (h_component_dimension :
      ∀ i, topologicalKrullDim (SpecialFiber.component f (components i)) ≤ 1) : NumericalType :=
  let _compatibility_π := π
  let _compatibility_hπ := hπ
  let π₀ : R := Classical.choose (IsDiscreteValuationRing.exists_irreducible R)
  let hπ₀ : Irreducible π₀ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)
  let h_component_proper₀ :
      ∀ i, IsProper (SpecialFiber.componentToResidueField f (components i)) :=
    fun i ↦ SpecialFiber.instIsProperComponentToResidueField f (components i)
  let h_component_dimension₀ :
      ∀ i, topologicalKrullDim (SpecialFiber.component f (components i)) ≤ 1 :=
    fun i ↦ SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n
      components i
  NumericalType.of n
    (specialFiber_n_pos R K π₀ hπ₀ C h_globalSections f genericFiberIso n components)
    (fun i ↦ f.specialFiberMultiplicities (components i))
    (fun i ↦ Module.finrank
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        ((CommAlgCat.forgetToModule
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
        (Scheme.Hom.globalSectionsAlg
          (SpecialFiber.componentToResidueField f (components i)))))
    (fun i ↦ Scheme.Hom.cohomologyFinrank
      (SpecialFiber.component f (components i)).toSpecΓ
      (SheafOfModules.unit
        (SpecialFiber.component f (components i)).ringCatSheaf :
        (SpecialFiber.component f (components i)).Modules) 1)
    (fun i j ↦ SpecialFiber.componentDegree f (components i) (h_component_proper₀ i)
      (h_component_dimension₀ i)
      ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
        (f.specialFiberComponent (components j)).associatedSheaf))
    (specialFiber_multiplicity_pos R K π₀ hπ₀ C h_globalSections f genericFiberIso n components
      )
    (specialFiber_weight_pos R K π₀ hπ₀ C h_globalSections f genericFiberIso n components)
    (specialFiber_intersection_symmetric R K π₀ hπ₀ C h_globalSections f genericFiberIso n
      components h_component_proper₀ h_component_dimension₀)
    (specialFiber_intersection_offDiagonal_nonnegative R K π₀ hπ₀ C h_globalSections f
      genericFiberIso n components h_component_proper₀ h_component_dimension₀)
    (specialFiber_intersection_connected R K π₀ hπ₀ C h_globalSections f genericFiberIso n
      components h_component_proper₀ h_component_dimension₀)
    (specialFiber_rowSum_eq_zero R K π₀ hπ₀ C h_globalSections f genericFiberIso n components
      h_component_proper₀ h_component_dimension₀)
    (specialFiber_weight_dvd R K π₀ hπ₀ C h_globalSections f genericFiberIso n components
      h_component_proper₀ h_component_dimension₀)

/-- The special-fibre numerical type has the prescribed number of components. -/
public theorem ofSpecialFiber_n :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      h_component_proper h_component_dimension).n = n := by
  rfl

/-- The multiplicity projection of the special-fibre numerical type. -/
public theorem ofSpecialFiber_multiplicity (i : Fin n) :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      h_component_proper h_component_dimension).multiplicity i =
      f.specialFiberMultiplicities (components i) := by
  rfl

/-- The residue-field degree projection of the special-fibre numerical type. -/
public theorem ofSpecialFiber_weight (i : Fin n) :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      h_component_proper h_component_dimension).weight i =
      Module.finrank
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        ((CommAlgCat.forgetToModule
          ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
          (Scheme.Hom.globalSectionsAlg
            (SpecialFiber.componentToResidueField f (components i)))) := by
  rfl

/-- The component-genus projection of the special-fibre numerical type. -/
public theorem ofSpecialFiber_componentGenus (i : Fin n) :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      h_component_proper h_component_dimension).componentGenus i =
      Scheme.Hom.cohomologyFinrank
        (SpecialFiber.component f (components i)).toSpecΓ
        (SheafOfModules.unit
          (SpecialFiber.component f (components i)).ringCatSheaf :
          (SpecialFiber.component f (components i)).Modules) 1 := by
  rfl

/-- The pairwise intersection projection of the special-fibre numerical type. -/
public theorem ofSpecialFiber_intersection (i j : Fin n) :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      h_component_proper h_component_dimension).intersection i j =
      SpecialFiber.componentDegree f (components i) (h_component_proper i)
        (h_component_dimension i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
          (f.specialFiberComponent (components j)).associatedSheaf) := by
  rfl

end Construction

/-- Canonical special-fibre constructor with the uniformizer and component proofs supplied
internally.  The explicit-parameter `ofSpecialFiber` above is retained as the source-facing
facade for existing Stacks statements. -/
public def ofSpecialFiberCanonical : NumericalType :=
  let π₀ : R := Classical.choose (IsDiscreteValuationRing.exists_irreducible R)
  let hπ₀ : Irreducible π₀ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible R)
  ofSpecialFiber R K π₀ hπ₀ C h_globalSections f genericFiberIso n components
    (fun i ↦ SpecialFiber.instIsProperComponentToResidueField f (components i))
    (fun i ↦ SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n
      components i)

/-- The source-facing constructor is definitionally the canonical constructor; its displayed
uniformizer and component proofs are compatibility parameters only. -/
public theorem ofSpecialFiber_eq_canonical
    (h_component_proper :
      ∀ i, IsProper (SpecialFiber.componentToResidueField f (components i)))
    (h_component_dimension :
      ∀ i, topologicalKrullDim (SpecialFiber.component f (components i)) ≤ 1) :
    ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
        h_component_proper h_component_dimension =
      ofSpecialFiberCanonical R K C h_globalSections f genericFiberIso n components := by
  rfl

/- The numerical type of a special fibre is independent, up to relabelling, of the
   chosen enumeration of its irreducible components. -/
public theorem ofSpecialFiber_equivalent_of_components
    (components' : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    NumericalType.Equivalent
      (ofSpecialFiberCanonical R K C h_globalSections f genericFiberIso n components)
      (ofSpecialFiberCanonical R K C h_globalSections f genericFiberIso n components') := by
  rw [NumericalType.equivalent_iff_exists_relabeling]
  refine ⟨components.trans components'.symm, ?_⟩
  apply NumericalType.IsRelabeling.of
  · intro i
    change f.specialFiberMultiplicities (components i) =
      f.specialFiberMultiplicities (components' ((components.trans components'.symm) i))
    simp
  · intro i j
    have hj : components' ((components.trans components'.symm) j) = components j := by
      simp
    change SpecialFiber.componentDegree f (components i)
        (SpecialFiber.instIsProperComponentToResidueField f (components i))
        (SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n components i)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f (components i))).obj
          (f.specialFiberComponent (components j)).associatedSheaf) =
      SpecialFiber.componentDegree f
        (components' ((components.trans components'.symm) i))
        (SpecialFiber.instIsProperComponentToResidueField f
          (components' ((components.trans components'.symm) i)))
        (SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n components'
          ((components.trans components'.symm) i))
        ((Scheme.Modules.pullback
          (SpecialFiber.componentInclusion f
            (components' ((components.trans components'.symm) i)))).obj
          (f.specialFiberComponent
            (components' ((components.trans components'.symm) j))).associatedSheaf)
    simp only [hj]
    let hd : ∀ k : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)),
        topologicalKrullDim (SpecialFiber.component f k) ≤ 1 := fun k ↦ by
      have hk : components (components.symm k) = k := components.apply_symm_apply k
      exact hk ▸
        (SpecialFiber.component_dimension_le_one C h_globalSections f genericFiberIso n components
          (components.symm k))
    let d : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)) → ℤ := fun k ↦
      SpecialFiber.componentDegree f k
        (SpecialFiber.instIsProperComponentToResidueField f k)
        (hd k)
        ((Scheme.Modules.pullback (SpecialFiber.componentInclusion f k)).obj
          (f.specialFiberComponent (components j)).associatedSheaf)
    change d (components i) = d (components' ((components.trans components'.symm) i))
    have hi : components' ((components.trans components'.symm) i) = components i := by
      simp
    exact congrArg d hi.symm
  · intro i
    change Module.finrank
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        ((CommAlgCat.forgetToModule
          ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
          (Scheme.Hom.globalSectionsAlg
            (SpecialFiber.componentToResidueField f (components i)))) =
      Module.finrank
        ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
        ((CommAlgCat.forgetToModule
          ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))).obj
          (Scheme.Hom.globalSectionsAlg
            (SpecialFiber.componentToResidueField f
              (components' ((components.trans components'.symm) i)))))
    have hcomp : components' ((components.trans components'.symm) i) = components i := by
      simp
    rw [hcomp]
  · intro i
    change Scheme.Hom.cohomologyFinrank
        (SpecialFiber.component f (components i)).toSpecΓ
        (SheafOfModules.unit
          (SpecialFiber.component f (components i)).ringCatSheaf :
          (SpecialFiber.component f (components i)).Modules) 1 =
      Scheme.Hom.cohomologyFinrank
        (SpecialFiber.component f (components' ((components.trans components'.symm) i))).toSpecΓ
        (SheafOfModules.unit
          (SpecialFiber.component f (components' ((components.trans components'.symm) i))).ringCatSheaf :
          (SpecialFiber.component f (components' ((components.trans components'.symm) i))).Modules) 1
    have hcomp : components' ((components.trans components'.symm) i) = components i := by
      simp
    rw [hcomp]

/-- The genus of the numerical type determined by the special fibre equals the genus of the
smooth generic curve. -/
public theorem ofSpecialFiber_genus_eq :
    (ofSpecialFiber R K π hπ C h_globalSections f genericFiberIso n components
      (fun i ↦ inferInstance)
      (fun i ↦ SpecialFiber.component_dimension_le_one
        C h_globalSections f genericFiberIso n components i)).genus =
      (SchemeOverField.genus C
        (AlgebraicGeometry.topologicalKrullDim_eq_one C) h_globalSections : ℤ) := by
  apply (genus_eq_iff _ _).2
  convert SpecialFiber.genus_eq_specialFiber_formula R K π hπ C h_globalSections f
    genericFiberIso n components using 1 <;>
    simp only [ofSpecialFiber, NumericalType.of, Int.cast_natCast] <;> rfl

end NumericalType
