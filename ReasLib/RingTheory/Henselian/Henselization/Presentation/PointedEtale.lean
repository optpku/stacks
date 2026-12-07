module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.AtPrime
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.Localization
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.Neighborhood
public import ReasLib.Algebra.Category.CommAlgCat.Over.Target.Localization
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.Henselization.Comparison
public import ReasLib.RingTheory.RingHom.IndEtale.Henselian.ResiduePoint
public import ReasLib.RingTheory.RingHom.IndEtale.Localization
public import ReasLib.RingTheory.RingHom.IndEtale.Composition
public import ReasLib.RingTheory.RingHom.IndEtale.Colimit
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Presentation

@[expose] public section

/-!
# Pointed-etale presentations of henselizations

This leaf is the neutral presentation interface for a henselization of the
prime localization `Rₚ`. Its objects are the canonical pointed-etale
`R`-algebras over `κ(p)`, and its localized diagram is inherited directly from
`CommAlgCat.Over.Etale.Localization`. The geometric `EtaleNeighborhood`
representation is exposed only as a bridge; it is not a second category owner.

The presentation stores the lifts explicitly. The constructed family comes
from henselian simple-root lifting and prime localization, independently of
the proposition-valued colimit assertions.

@stack 04GV
-/

open CategoryTheory
open CategoryTheory.Limits
open IsLocalRing

universe u

noncomputable section

namespace IsHenselizationOf.PointedEtale

section Base

variable {R : Type u} [CommRing R]

/-! ### Canonical pointed-etale base -/

/- The prime-indexed category and its two diagrams are owned by the neutral
`CommAlgCat.Over.Etale.AtPrime` leaf.  These source-facing abbreviations retain
the historical namespace without creating a second implementation. -/

/-- Source-facing name for the canonical spectrum point at `p`. -/
@[stacks 04GV "prime point underlying a pointed-etale presentation"]
abbrev basePoint (p : Ideal R) [p.IsPrime] : PrimeSpectrum R :=
  CommAlgCat.Over.Etale.AtPrime.point p

/-- Source-facing name for the prime-indexed pointed-etale category. -/
@[stacks 04GV "canonical pointed-etale category at a prime"]
abbrev category (p : Ideal R) [p.IsPrime] :=
  CommAlgCat.Over.Etale.AtPrime.category p

/-- Source-facing name for the prime-indexed source diagram. -/
@[stacks 04GV "source pointed-etale diagram at a prime"]
noncomputable abbrev sourceDiagram (p : Ideal R) [p.IsPrime] :
    category p ⥤ CommAlgCat R :=
  CommAlgCat.Over.Etale.AtPrime.sourceDiagram p

/-- Source-facing name for the prime-indexed localized diagram. -/
@[stacks 04GV "localized pointed-etale diagram at a prime"]
noncomputable abbrev localizedDiagram (p : Ideal R) [p.IsPrime] :
    category p ⥤ CommAlgCat (Localization.AtPrime p) :=
  CommAlgCat.Over.Etale.AtPrime.localizedDiagram p

/-- Source-facing bridge to the canonical etale-neighborhood representation. -/
@[stacks 04GV "pointed-etale algebra neighborhood bridge"]
noncomputable abbrev neighborhood
    (p : Ideal R) [p.IsPrime] (A : category p) :
    PrimeSpectrum.EtaleNeighborhood (basePoint p) :=
  CommAlgCat.Over.Etale.AtPrime.neighborhood p A

end Base

section Target

variable {R : Type u} [CommRing R]
variable {p : Ideal R} [p.IsPrime]
variable {Rh : Type u} [CommRing Rh]
variable [Algebra (Localization.AtPrime p) Rh]
variable [IsHenselizationOf (Localization.AtPrime p) Rh]

/-! ### A chosen henselization target -/

/-- Restrict the scalar structure of a chosen `Rₚ`-algebra to `R`. This is a
named owner because installing it globally would compete with other `R`
algebra structures on the same target. -/
@[stacks 04GV "source scalar structure of a henselization target"]
noncomputable abbrev sourceAlgebra : Algebra R Rh :=
  Algebra.restrictScalars R (Localization.AtPrime p) Rh

/- The restricted source map is ind-etale.  The proof composes the
ind-etale localization map with the actual `IsHenselizationOf` field; no
presentation or colimit witness is selected here. -/
@[stacks 04GV "ind-etaleness of the restricted henselization source map"]
theorem sourceAlgebra_indEtale :
    RingHom.IndEtale (@algebraMap R Rh _ _ (sourceAlgebra (p := p))) := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  letI : IsScalarTower R (Localization.AtPrime p) Rh :=
    .of_algebraMap_eq' rfl
  have hloc : RingHom.IndEtale
      (algebraMap R (Localization.AtPrime p)) :=
    RingHom.IndEtale.of_isLocalization p.primeCompl
  have hh : RingHom.IndEtale
      (algebraMap (Localization.AtPrime p) Rh) :=
    IsHenselizationOf.isFilteredColimitOfEtale
      (R := Localization.AtPrime p) (S := Rh)
  simpa only [IsScalarTower.algebraMap_eq R (Localization.AtPrime p) Rh] using
    RingHom.IndEtale.comp_sameUniverse (algebraMap R (Localization.AtPrime p))
      (algebraMap (Localization.AtPrime p) Rh) hloc hh

/-- The chosen henselization as an object of `CommAlgCat` over `Rₚ`. -/
@[stacks 04GV "localized henselization target object"]
noncomputable abbrev localizedTarget : CommAlgCat (Localization.AtPrime p) :=
  CommAlgCat.of (Localization.AtPrime p) Rh

/-- The same chosen target viewed as an `R`-algebra by restriction of scalars. -/
@[stacks 04GV "source henselization target object"]
noncomputable def sourceTarget : CommAlgCat R :=
  -- Pin the named restriction-of-scalars owner only while materializing the
  -- categorical target; it is deliberately not registered globally.
  letI : Algebra R Rh := sourceAlgebra (p := p)
  CommAlgCat.of R Rh

/-- Source-facing name for the shared underlying localized pointed-etale map.
The actual instance pin is owned by `CommAlgCat.Over.Target.Localization`. -/
@[stacks 04GV "underlying localized henselization lift"]
noncomputable abbrev ringHom
    (A : category p)
    (f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh)) :
    Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj) →+* Rh :=
  CommAlgCat.Over.Target.Localization.ringHom
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj f

private theorem ringHom_apply_base
    (A : category p)
    (f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh)) (r : R) :
    ringHom (p := p) A f
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))
        (algebraMap R A.obj.left r)) =
      algebraMap (Localization.AtPrime p) Rh (algebraMap R (Localization.AtPrime p) r) := by
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  change f.hom
    (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))
      (algebraMap R A.obj.left r)) = _
  calc
    _ = f.hom
        (algebraMap (Localization.AtPrime p)
          (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))
          (algebraMap R (Localization.AtPrime p) r)) := by
      exact congrArg f.hom (Localization.localRingHom_to_map p
        (CommAlgCat.Over.Target.kernel A.obj) (algebraMap R A.obj.left)
        (CommAlgCat.Over.Target.baseComap
          (Ideal.ker_algebraMap_residueField (I := p)) A.obj) r).symm
    _ = _ := f.hom.commutes _

/- The generic target-residue abbreviation uses a deferred unit lemma. Here
the unit condition follows directly from the definition of the kernel. -/
private noncomputable abbrev pointedResidueMap (A : category p) :
    (CommAlgCat.Over.Target.kernel A.obj).ResidueField →+* p.ResidueField :=
  Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
    (CommAlgCat.Over.Target.map A.obj) le_rfl
    (fun _ ha => isUnit_iff_ne_zero.mpr ha)

private theorem residueMap_comp_base (A : category p) :
    (pointedResidueMap A).comp
      (ResidueField.map (CommAlgCat.Over.Target.Localization.map
        (Ideal.ker_algebraMap_residueField (I := p)) A.obj)) = RingHom.id p.ResidueField := by
  apply RingHom.ext
  intro z
  obtain ⟨z, rfl⟩ := residue_surjective (R := Localization.AtPrime p) z
  have h :
      ((pointedResidueMap A).comp
        (residue (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)))).comp
          (CommAlgCat.Over.Target.Localization.map
            (Ideal.ker_algebraMap_residueField (I := p)) A.obj) =
        residue (Localization.AtPrime p) := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro r
    change (pointedResidueMap A)
      (residue _ (Localization.localRingHom p
        (CommAlgCat.Over.Target.kernel A.obj) (algebraMap R A.obj.left) _
          (algebraMap R (Localization.AtPrime p) r))) = _
    rw [Localization.localRingHom_to_map]
    change (Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
      (CommAlgCat.Over.Target.map A.obj) _ _)
        (algebraMap A.obj.left (CommAlgCat.Over.Target.kernel A.obj).ResidueField
          (algebraMap R A.obj.left r)) = _
    rw [Ideal.ResidueField.lift_algebraMap]
    exact A.obj.hom.hom.commutes r
  simpa only [RingHom.comp_apply, ResidueField.map_residue, RingHom.id_apply] using
    RingHom.congr_fun h z

/-- A localized pointed-etale morphism is a henselian lift when it pulls back
the target maximal ideal to the selected prime. -/
@[stacks 04GV "local pointed-etale henselization lift predicate"]
def IsLift
    (A : category p)
    (f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh)) : Prop :=
  maximalIdeal (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) =
    Ideal.comap (ringHom (p := p) A f) (maximalIdeal Rh)

/-- Locality forces the residue point, since the selected residue field is the
base residue field. No residue-coordinate hypothesis is needed in `IsLift`. -/
theorem IsLift.residue_eq
    {A : category p}
    {f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh)}
    (hf : IsLift (p := p) A f)
    (a : A.obj.left) :
    residue Rh (ringHom (p := p) A f
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
      residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)
        (CommAlgCat.Over.Target.map A.obj a) := by
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  letI : IsLocalHom (ringHom (p := p) A f) :=
    ((local_hom_TFAE _).out 4 0).mp hf.symm
  let σ := ResidueField.map (CommAlgCat.Over.Target.Localization.map
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj)
  let τ := pointedResidueMap A
  have hστ (a) : τ (σ a) = a := RingHom.congr_fun (residueMap_comp_base A) a
  have hσ : Function.Surjective σ := fun a =>
    ⟨τ a, (RingHom.injective τ) (hστ (τ a))⟩
  have hcomp : (ResidueField.map (ringHom (p := p) A f)).comp σ =
      (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).toRingHom := by
    apply RingHom.ext
    intro a
    obtain ⟨a, rfl⟩ := residue_surjective (R := Localization.AtPrime p) a
    change residue Rh
      (f.hom (algebraMap (Localization.AtPrime p)
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
      residue Rh (algebraMap (Localization.AtPrime p) Rh a)
    rw [f.hom.commutes]
  have hresult (z : Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) :
      residue Rh (ringHom (p := p) A f z) =
        residueFieldEquiv (R := Localization.AtPrime p) (S := Rh) (τ (residue _ z)) := by
    obtain ⟨b, hb⟩ := hσ (residue _ z)
    change ResidueField.map (ringHom (p := p) A f) (residue _ z) =
      residueFieldEquiv (R := Localization.AtPrime p) (S := Rh) (τ (residue _ z))
    rw [← hb, hστ]
    exact RingHom.congr_fun hcomp b
  have h := hresult (algebraMap A.obj.left
    (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)
  change residue Rh (ringHom (p := p) A f
    (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
    residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)
      ((Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
        (CommAlgCat.Over.Target.map A.obj) _ _)
        (algebraMap A.obj.left (CommAlgCat.Over.Target.kernel A.obj).ResidueField a)) at h
  simpa only [Ideal.ResidueField.lift_algebraMap] using h

/-- Explicit data for a local lift, including its contracted-prime equation. -/
@[stacks 04GV "chosen local pointed-etale henselization lift"]
structure Lift (A : category p) where
  /-- The selected localized algebra morphism. -/
  hom : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
    localizedTarget (p := p) (Rh := Rh)
  /-- The selected map contracts the target maximal ideal correctly. -/
  comap_maximalIdeal : IsLift (p := p) A hom

namespace Lift

/-- The defining field of an explicit lift, exposed as a proposition. -/
@[stacks 04GV "specification of a local pointed-etale lift"]
theorem spec {A : category p} (lift : Lift (p := p) (Rh := Rh) A) :
    IsLift (p := p) A lift.hom := lift.comap_maximalIdeal

/-- Local lifts of one pointed-etale object to a chosen henselization are
unique. -/
@[stacks 04GV "uniqueness of local pointed-etale henselization lifts"]
theorem unique {A : category p} (lift : Lift (p := p) (Rh := Rh) A)
    (g : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh))
    (hg : IsLift (p := p) A g) : g = lift.hom := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  let source (f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh)) : A.obj.left →ₐ[R] Rh :=
    { toRingHom := (ringHom (p := p) A f).comp
        (algebraMap A.obj.left
          (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)))
      commutes' := ringHom_apply_base A f }
  have he : source g = source lift.hom := by
    apply LiftConstruction.etale_hom_ext
    intro a
    exact (hg.residue_eq _).trans ((lift.spec).residue_eq _).symm
  apply CommAlgCat.hom_ext
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.ringHom_ext (CommAlgCat.Over.Target.kernel A.obj).primeCompl
    (congrArg AlgHom.toRingHom he)

end Lift

/-- Construct the local stage map by henselian root lifting followed by the
universal map from the prime localization. Its residue point is prescribed
before applying either existence or colimit statements of this file. -/
noncomputable def liftOfHenselization (A : category p) : Lift (p := p) (Rh := Rh) A := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  letI : IsScalarTower R (Localization.AtPrime p) Rh := .of_algebraMap_eq' rfl
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  let e := residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)
  let τκ : (CommAlgCat.Over.Target.kernel A.obj).ResidueField →+* p.ResidueField :=
    Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
      (CommAlgCat.Over.Target.map A.obj) le_rfl
      (fun _ ha => isUnit_iff_ne_zero.mpr ha)
  let τ : A.obj.left →ₐ[R] ResidueField Rh :=
    { toRingHom := e.toRingHom.comp (CommAlgCat.Over.Target.map A.obj)
      commutes' := fun r => by
        change ResidueField.map (algebraMap (Localization.AtPrime p) Rh)
          (CommAlgCat.Over.Target.map A.obj (algebraMap R A.obj.left r)) =
            residue Rh (algebraMap (Localization.AtPrime p) Rh
              (algebraMap R (Localization.AtPrime p) r))
        exact congrArg (ResidueField.map (algebraMap (Localization.AtPrime p) Rh))
          (A.obj.hom.hom.commutes r) }
  let f₀ := LiftConstruction.etaleLift τ
  have hf₀ := LiftConstruction.etaleLift_residue τ
  have hunit (s : (CommAlgCat.Over.Target.kernel A.obj).primeCompl) : IsUnit (f₀ s) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [hf₀]
    intro hz
    apply s.property
    change CommAlgCat.Over.Target.map A.obj s = 0
    apply e.injective
    exact hz.trans e.map_zero.symm
  let F : Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj) →+* Rh :=
    IsLocalization.lift (M := (CommAlgCat.Over.Target.kernel A.obj).primeCompl) hunit
  have hcomm : F.comp (CommAlgCat.Over.Target.Localization.map
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj) =
      algebraMap (Localization.AtPrime p) Rh := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro r
    change F (Localization.localRingHom p (CommAlgCat.Over.Target.kernel A.obj)
      (algebraMap R A.obj.left) _ (algebraMap R (Localization.AtPrime p) r)) = _
    rw [Localization.localRingHom_to_map]
    change IsLocalization.lift hunit
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))
        (algebraMap R A.obj.left r)) = _
    rw [IsLocalization.lift_eq]
    exact f₀.commutes r
  have hres : (residue Rh).comp F =
      (e.toRingHom.comp τκ).comp
        (residue (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))) := by
    apply IsLocalization.ringHom_ext (CommAlgCat.Over.Target.kernel A.obj).primeCompl
    apply RingHom.ext
    intro a
    change residue Rh (IsLocalization.lift hunit
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
      e ((Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
        (CommAlgCat.Over.Target.map A.obj) _ _)
          (algebraMap A.obj.left (CommAlgCat.Over.Target.kernel A.obj).ResidueField a))
    rw [IsLocalization.lift_eq, Ideal.ResidueField.lift_algebraMap]
    exact hf₀ a
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  refine ⟨CommAlgCat.ofHom
    { toRingHom := F
      commutes' := fun r => RingHom.congr_fun hcomm r }, ?_⟩
  ext z
  change z ∈ maximalIdeal _ ↔ F z ∈ maximalIdeal Rh
  rw [← residue_eq_zero_iff, ← residue_eq_zero_iff]
  have hz := RingHom.congr_fun hres z
  change residue Rh (F z) = e (τκ (residue _ z)) at hz
  rw [hz]
  simp only [map_eq_zero]

/-- The universal local lift from every localized pointed-etale object to a
chosen henselization. -/
@[stacks 04GV "unique localized pointed-etale lift to a henselization"]
theorem existsUnique_lift (A : category p) :
    ∃! f : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh),
      IsLift (p := p) A f := by
  let lift := liftOfHenselization (p := p) (Rh := Rh) A
  exact ⟨lift.hom, lift.spec, fun g hg => lift.unique g hg⟩

/-! ### Presentation and cocones -/

/-- A compatible family of chosen local lifts. The family is explicit data;
the shared API does not choose maps behind a non-`Prop` definition. -/
@[stacks 04GV "pointed-etale henselization presentation data"]
structure Presentation where
  /-- A chosen lift at every pointed-etale stage. -/
  lift : ∀ A : category p, Lift (p := p) (Rh := Rh) A
  /-- Naturality of the chosen localized lifts. -/
  naturality : ∀ {A B : category p} (f : A ⟶ B),
    CommAlgCat.Over.Target.Localization.morphism
        (Ideal.ker_algebraMap_residueField (I := p)) f.hom ≫
        (lift B).hom = (lift A).hom

namespace Presentation

/-- The naturality equation in the standard cocone form. -/
@[stacks 04GV "localized pointed-etale presentation naturality"]
theorem cocone_naturality
    {A B : category p}
    (presentation : Presentation (p := p) (Rh := Rh))
    (f : A ⟶ B) :
    (localizedDiagram p).map f ≫ (presentation.lift B).hom =
      (presentation.lift A).hom ≫
        ((Functor.const (category p)).obj
          (localizedTarget (p := p) (Rh := Rh))).map f := by
  change CommAlgCat.Over.Target.Localization.morphism
      (Ideal.ker_algebraMap_residueField (I := p)) f.hom ≫
      (presentation.lift B).hom = (presentation.lift A).hom ≫ 𝟙 _
  simpa using presentation.naturality f

/-- The localized cocone determined by a presentation. -/
@[stacks 04GV "localized pointed-etale henselization cocone"]
noncomputable def cocone (presentation : Presentation (p := p) (Rh := Rh)) :
    Cocone (localizedDiagram p) where
  pt := localizedTarget (p := p) (Rh := Rh)
  ι :=
    { app := fun A => (presentation.lift A).hom
      naturality := fun {_ _} f =>
        cocone_naturality (p := p) (Rh := Rh) presentation f }

/-- Compatibility of the source map with the restricted `R`-algebra structure. -/
@[stacks 04GV "source pointed-etale lift scalar compatibility"]
theorem sourceMap_commutes
    (presentation : Presentation (p := p) (Rh := Rh))
    (A : category p) (r : R) :
      ((ringHom (p := p) A (presentation.lift A).hom).comp
          (algebraMap A.obj.left
            (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))))
        ((algebraMap R A.obj.left) r) =
        ((algebraMap (Localization.AtPrime p) Rh).comp
          (algebraMap R (Localization.AtPrime p))) r :=
  ringHom_apply_base A (presentation.lift A).hom r

/-- The source-diagram map induced by a localized lift. -/
@[stacks 04GV "source pointed-etale henselization lift"]
noncomputable def sourceMap
    (presentation : Presentation (p := p) (Rh := Rh))
    (A : category p) :
    (sourceDiagram p).obj A ⟶ sourceTarget (p := p) (Rh := Rh) :=
  -- Use the same named restriction-of-scalars owner as `sourceTarget`.
  letI : Algebra R Rh := sourceAlgebra (p := p)
  CommAlgCat.ofHom
    { toRingHom :=
        (ringHom (p := p) A (presentation.lift A).hom).comp
          (algebraMap A.obj.left
            (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)))
      commutes' := sourceMap_commutes (p := p) (Rh := Rh) presentation A }

/-! The next lemma is the transport step used by the source coverage proof.
For a map from an etale stage to the henselization, the residue point is
forced by `residueFieldEquiv`; localizing that map gives a `Lift`, and the
uniqueness theorem identifies it with the presentation's chosen lift. -/

@[stacks 04GV "source map identified by its residue point"]
theorem sourceMap_eq_of_residue
    (presentation : Presentation (p := p) (Rh := Rh))
    (A : category p)
    (f : (sourceDiagram p).obj A ⟶ sourceTarget (p := p) (Rh := Rh))
    (hres :
      (residue Rh).comp f.hom.toRingHom =
        (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).toRingHom.comp
          (CommAlgCat.Over.Target.map A.obj)) :
    f = sourceMap (p := p) (Rh := Rh) presentation A := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  let q := CommAlgCat.Over.Target.kernel A.obj
  letI : q.IsPrime := CommAlgCat.Over.Target.kernel_isPrime A.obj
  have hq : q = Ideal.comap f.hom.toRingHom (maximalIdeal Rh) := by
    ext a
    change CommAlgCat.Over.Target.map A.obj a = 0 ↔
      f.hom.toRingHom a ∈ maximalIdeal Rh
    constructor
    · intro ha
      apply (IsLocalRing.residue_eq_zero_iff (R := Rh) _).mp
      have ha' := RingHom.congr_fun hres a
      calc
        residue Rh (f.hom.toRingHom a) =
            (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
              (CommAlgCat.Over.Target.map A.obj a) := ha'
        _ = (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)) 0 :=
          congrArg _ ha
        _ = 0 := map_zero _
    · intro ha
      have ha0 : residue Rh (f.hom.toRingHom a) = 0 :=
        (IsLocalRing.residue_eq_zero_iff (R := Rh) _).mpr ha
      have ha' := RingHom.congr_fun hres a
      apply (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).injective
      calc
        (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
              (CommAlgCat.Over.Target.map A.obj a) =
            residue Rh (f.hom.toRingHom a) := ha'.symm
        _ = 0 := ha0
        _ = (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)) 0 :=
          (map_zero _).symm
  have hunit (s : q.primeCompl) : IsUnit (f.hom.toRingHom (s : A.obj.left)) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (R := Rh) _).mp
    intro hs
    apply s.property
    change CommAlgCat.Over.Target.map A.obj (s : A.obj.left) = 0
    have hs' := RingHom.congr_fun hres (s : A.obj.left)
    apply (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).injective
    calc
      (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
            (CommAlgCat.Over.Target.map A.obj (s : A.obj.left)) =
          residue Rh (f.hom.toRingHom (s : A.obj.left)) := hs'.symm
      _ = 0 := hs
      _ = (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)) 0 :=
        (map_zero _).symm
  let F : Localization.AtPrime q →+* Rh :=
    IsLocalization.lift (M := q.primeCompl) hunit
  have hcomm : F.comp (CommAlgCat.Over.Target.Localization.map
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj) =
      algebraMap (Localization.AtPrime p) Rh := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro r
    change F (Localization.localRingHom p q (algebraMap R A.obj.left) _
      (algebraMap R (Localization.AtPrime p) r)) = _
    rw [Localization.localRingHom_to_map]
    change IsLocalization.lift hunit
      (algebraMap A.obj.left (Localization.AtPrime q)
        (algebraMap R A.obj.left r)) = _
    rw [IsLocalization.lift_eq]
    exact f.hom.commutes _
  let g : CommAlgCat.Over.Target.Localization.object
      (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
      localizedTarget (p := p) (Rh := Rh) :=
    CommAlgCat.ofHom
      { toRingHom := F
        commutes' := fun r => RingHom.congr_fun hcomm r }
  have hresF :
      (residue Rh).comp F =
        ((residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).toRingHom.comp
          (pointedResidueMap A)).comp (residue (Localization.AtPrime q)) := by
    apply IsLocalization.ringHom_ext q.primeCompl
    apply RingHom.ext
    intro a
    change residue Rh (IsLocalization.lift hunit
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
      (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
        ((Ideal.ResidueField.lift (CommAlgCat.Over.Target.kernel A.obj)
          (CommAlgCat.Over.Target.map A.obj) le_rfl
          (fun _ ha => isUnit_iff_ne_zero.mpr ha))
          (algebraMap A.obj.left
            (CommAlgCat.Over.Target.kernel A.obj).ResidueField a))
    rw [IsLocalization.lift_eq, Ideal.ResidueField.lift_algebraMap]
    exact RingHom.congr_fun hres a
  have hg : IsLift (p := p) A g := by
    change maximalIdeal (Localization.AtPrime q) =
      Ideal.comap F (maximalIdeal Rh)
    ext z
    change z ∈ maximalIdeal (Localization.AtPrime q) ↔ F z ∈ maximalIdeal Rh
    rw [← residue_eq_zero_iff, ← residue_eq_zero_iff]
    have hz := RingHom.congr_fun hresF z
    change residue Rh (F z) =
      (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
        (pointedResidueMap A (residue _ z)) at hz
    constructor
    · intro hzero
      calc
        residue Rh (F z) =
            (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
              (pointedResidueMap A (residue _ z)) := hz
        _ = (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
              (pointedResidueMap A 0) := congrArg _ (congrArg _ hzero)
        _ = (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)) 0 :=
          congrArg _ (map_zero _)
        _ = 0 := map_zero _
    · intro hzero
      have hz' :
          (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh))
              (pointedResidueMap A (residue _ z)) = 0 :=
        hz.symm.trans hzero
      have : pointedResidueMap A (residue _ z) = 0 := by
        apply (residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)).injective
        exact hz'.trans (map_zero _).symm
      let τ : (CommAlgCat.Over.Target.kernel A.obj).ResidueField →+* p.ResidueField :=
        pointedResidueMap A
      have hτ : Function.Injective τ := RingHom.injective τ
      change τ (residue _ z) = 0 at this
      apply hτ
      simpa using this
  have hfg : g = (presentation.lift A).hom :=
    (presentation.lift A).unique g hg
  apply CommAlgCat.hom_ext
  apply AlgHom.coe_ringHom_injective
  apply RingHom.ext
  intro a
  have hfg' := congrArg (ringHom (p := p) A) hfg
  have hfg'' := congrArg
    (fun k => k (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) hfg'
  change F (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a) = _ at hfg''
  rw [IsLocalization.lift_eq] at hfg''
  exact hfg''

/- The ind-etale field on the chosen henselization supplies an actual
filtered etale presentation.  Re-reading an element of that presentation
through its residue point gives an object of the *specified* pointed-etale
category, and `sourceMap_eq_of_residue` identifies its map with the prescribed
source map. -/
@[stacks 04GV "source pointed-etale maps cover the henselization"]
theorem sourceMap_surjective
    (presentation : Presentation (p := p) (Rh := Rh)) (z : Rh) :
    ∃ A : category p, ∃ a : A.obj.left,
      (sourceMap (p := p) (Rh := Rh) presentation A).hom a = z := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  let hEt : RingHom.IndEtale
      (@algebraMap R Rh _ _ (sourceAlgebra (p := p))) :=
    sourceAlgebra_indEtale (p := p)
  let D : CommAlgCat.IndEtale.{u} R :=
    CommAlgCat.IndEtale.of R Rh hEt
  let P := CommAlgCat.IndEtale.rawPresentation D
  letI : IsFiltered P.Index := P.filtered
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (CommRingCat.{u})) P.isColimit) (ULift.up z)
  letI : Algebra R (P.stage i) := P.stageAlgebra i
  let e := residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)
  let f : P.stage i →ₐ[R] Rh := P.stageToTarget i
  let τ : P.stage i →ₐ[R] p.ResidueField :=
    { toRingHom := e.symm.toRingHom.comp ((residue Rh).comp f.toRingHom)
      commutes' := fun r => by
        apply e.injective
        have h := congrArg (residue Rh) (f.commutes r)
        change e (e.symm (residue Rh (f (algebraMap R (P.stage i) r)))) =
          e (algebraMap R p.ResidueField r)
        rw [e.apply_symm_apply]
        rw [h]
        dsimp [e]
        rfl }
  let A : category p :=
    { obj := CategoryTheory.Over.mk (CommAlgCat.ofHom τ)
      property := by
        exact RingHom.etale_algebraMap.mpr (P.stageEtale i) }
  have hfres : (residue Rh).comp f.toRingHom =
      e.toRingHom.comp τ.toRingHom := by
    apply RingHom.ext
    intro a
    change residue Rh (f a) = e (e.symm (residue Rh (f a)))
    exact (e.apply_symm_apply _).symm
  let f' : (sourceDiagram p).obj A ⟶ sourceTarget (p := p) (Rh := Rh) :=
    CommAlgCat.ofHom f
  have hmap : f' = sourceMap (p := p) (Rh := Rh) presentation A := by
    apply sourceMap_eq_of_residue (p := p) (Rh := Rh) presentation A f'
    exact hfres
  have hx' : f x = z := by
    change ULift.ringEquiv ((P.toTarget.app i).hom x) = z
    have hx'' :
        ULift.ringEquiv ((P.toTarget.app i).hom x) =
          ULift.ringEquiv (ULift.up z) :=
      congrArg (ULift.ringEquiv (R := Rh)) hx
    exact hx''.trans rfl
  refine ⟨A, x, ?_⟩
  have hmap' := congrArg (fun g : (sourceDiagram p).obj A ⟶
      sourceTarget (p := p) (Rh := Rh) => g.hom x) hmap
  exact hmap'.symm.trans hx'

/-- Naturality of the induced source-diagram maps. -/
@[stacks 04GV "source pointed-etale presentation naturality"]
theorem sourceMap_naturality
    {A B : category p}
    (presentation : Presentation (p := p) (Rh := Rh))
    (f : A ⟶ B) :
    (sourceDiagram p).map f ≫ sourceMap (p := p) (Rh := Rh) presentation B =
      sourceMap (p := p) (Rh := Rh) presentation A ≫
        ((Functor.const (category p)).obj
          (sourceTarget (p := p) (Rh := Rh))).map f := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  change (sourceDiagram p).map f ≫ sourceMap (p := p) (Rh := Rh) presentation B =
    sourceMap (p := p) (Rh := Rh) presentation A ≫ 𝟙 (sourceTarget (p := p) (Rh := Rh))
  rw [Category.comp_id]
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (ringHom (p := p) B (presentation.lift B).hom)
      (algebraMap B.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel B.obj))
        (CommAlgCat.Over.Target.hom f.hom x)) =
    (ringHom (p := p) A (presentation.lift A).hom)
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) x)
  have h := congrArg
    (fun g : CommAlgCat.Over.Target.Localization.object
        (Ideal.ker_algebraMap_residueField (I := p)) A.obj ⟶
        localizedTarget (p := p) (Rh := Rh) =>
      ringHom (p := p) A g
        (algebraMap A.obj.left
          (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) x))
    (presentation.naturality f)
  change (ringHom (p := p) B (presentation.lift B).hom)
      ((CommAlgCat.Over.Target.Localization.hom f.hom)
        (algebraMap A.obj.left
          (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) x)) =
    (ringHom (p := p) A (presentation.lift A).hom)
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) x) at h
  simpa only [CommAlgCat.Over.Target.Localization.hom,
    Localization.localRingHom_to_map] using h

/-- The source cocone obtained by restricting the localized presentation to
the original `R`-algebra diagram. -/
@[stacks 04GV "source pointed-etale henselization cocone"]
noncomputable def sourceCocone
    (presentation : Presentation (p := p) (Rh := Rh)) :
    Cocone (sourceDiagram p) where
  pt := sourceTarget (p := p) (Rh := Rh)
  ι :=
    { app := fun A => sourceMap (p := p) (Rh := Rh) presentation A
      naturality := fun {_ _} f =>
        sourceMap_naturality (p := p) (Rh := Rh) presentation f }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality in the henselization is witnessed at a common pointed-etale
stage. Unlike the type-colimit characterization below, this proof uses only
the given ind-etale presentation, not a colimit certificate for `sourceCocone`. -/
theorem sourceMap_exists_common_stage
    (presentation : Presentation (p := p) (Rh := Rh))
    {A B : category p} (a : A.obj.left) (b : B.obj.left)
    (hab : (sourceMap presentation A).hom a = (sourceMap presentation B).hom b) :
    ∃ (C : category p) (f : A ⟶ C) (g : B ⟶ C),
      ((sourceDiagram p).map f).hom a = ((sourceDiagram p).map g).hom b := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  let D : CommAlgCat.IndEtale.{u} R :=
    CommAlgCat.IndEtale.of R Rh (sourceAlgebra_indEtale (p := p))
  let P := CommAlgCat.IndEtale.rawPresentation D
  letI : IsFiltered P.Index := P.filtered
  let α : (Functor.const P.Index).obj (CommRingCat.of R) ⟶ P.diagram :=
    { app i := CommRingCat.ofHom (algebraMap R (P.stage i))
      naturality := fun {i j} f => by
        ext r
        exact congrArg (fun g => g.hom (ULift.up r)) (P.fromBase.naturality f) }
  have factor (A : category p) :
      ∃ (i : P.Index) (q : A.obj.left →ₐ[R] P.stage i),
        (P.stageToTarget i).comp q = (sourceMap presentation A).hom := by
    letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
    let g : CommRingCat.of A.obj.left ⟶ CommRingCat.of (ULift.{u} D) :=
      CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        (sourceMap presentation A).hom.toRingHom)
    obtain ⟨i, q, hq, hq'⟩ :=
      RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
        (CommRingCat.of R) P.diagram α
        (CommRingCat.ofHom (algebraMap R A.obj.left))
        (Cocone.mk _ P.toTarget) P.isColimit
        (RingHom.finitePresentation_algebraMap.mpr inferInstance) g (by
          intro i
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro r
          have hi := congrArg (fun f => f.hom (ULift.up r)) (P.comm i)
          exact (congrArg (fun z : Rh => (ULift.up z : ULift.{u} Rh))
            (sourceMap_commutes presentation A r)).trans hi.symm)
    let q' : A.obj.left →ₐ[R] P.stage i :=
      { toRingHom := q.hom
        commutes' := fun r => congrArg (fun f => f.hom r) hq }
    refine ⟨i, q', ?_⟩
    ext x
    exact (congrArg (fun f => ULift.down (f.hom x)) hq').symm
  obtain ⟨i, qA, hA⟩ := factor A
  obtain ⟨j, qB, hB⟩ := factor B
  have heq : (P.toTarget.app i).hom (qA a) =
      (P.toTarget.app j).hom (qB b) := by
    apply (ULift.ringEquiv : ULift.{u} D ≃+* D).injective
    exact (congrArg (fun f => f a) hA).trans
      (hab.trans (congrArg (fun f => f b) hB).symm)
  obtain ⟨k, f, g, hfg⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves (forget CommRingCat) P.isColimit)).mp heq
  let e := residueFieldEquiv (R := Localization.AtPrime p) (S := Rh)
  let τ : P.stage k →ₐ[R] p.ResidueField :=
    { toRingHom := e.symm.toRingHom.comp
        ((residue Rh).comp (P.stageToTarget k).toRingHom)
      commutes' := fun r => by
        apply e.injective
        change e (e.symm (residue Rh
          ((P.stageToTarget k) (algebraMap R (P.stage k) r)))) =
          e (algebraMap R p.ResidueField r)
        rw [e.apply_symm_apply, (P.stageToTarget k).commutes]
        dsimp [e]
        rfl }
  let C : category p :=
    { obj := CategoryTheory.Over.mk (CommAlgCat.ofHom τ)
      property := RingHom.etale_algebraMap.mpr (P.stageEtale k) }
  have trans_comm {i j : P.Index} (f : i ⟶ j) (x : P.stage i) :
      P.stageToTarget j ((P.diagram.map f).hom x) = P.stageToTarget i x :=
    congrArg (fun f => ULift.down (f.hom x)) (P.toTarget.naturality f)
  let qA' : A.obj.left →ₐ[R] P.stage k :=
    { toRingHom := (P.diagram.map f).hom.comp qA.toRingHom
      commutes' := fun r => by
        change (P.diagram.map f).hom (qA (algebraMap R A.obj.left r)) =
          algebraMap R (P.stage k) r
        exact (congrArg (P.diagram.map f).hom (qA.commutes r)).trans
          (congrArg (fun f => f.hom r) (α.naturality f)).symm }
  let qB' : B.obj.left →ₐ[R] P.stage k :=
    { toRingHom := (P.diagram.map g).hom.comp qB.toRingHom
      commutes' := fun r => by
        change (P.diagram.map g).hom (qB (algebraMap R B.obj.left r)) =
          algebraMap R (P.stage k) r
        exact (congrArg (P.diagram.map g).hom (qB.commutes r)).trans
          (congrArg (fun f => f.hom r) (α.naturality g)).symm }
  have point_comm (A : category p) (q : A.obj.left →ₐ[R] P.stage k)
      (hq : ∀ x, P.stageToTarget k (q x) = (sourceMap presentation A).hom x) :
      CommAlgCat.ofHom q ≫ C.obj.hom = A.obj.hom := by
    apply CommAlgCat.hom_ext
    ext x
    apply e.injective
    change e (e.symm (residue Rh (P.stageToTarget k (q x)))) =
      e (CommAlgCat.Over.Target.map A.obj x)
    rw [e.apply_symm_apply, hq]
    exact IsLift.residue_eq (presentation.lift A).spec x
  let f' : A ⟶ C := ObjectProperty.homMk
    (Over.homMk (CommAlgCat.ofHom qA') (point_comm A qA'
      (fun x => (trans_comm f (qA x)).trans (congrArg (fun f => f x) hA))))
  let g' : B ⟶ C := ObjectProperty.homMk
    (Over.homMk (CommAlgCat.ofHom qB') (point_comm B qB'
      (fun x => (trans_comm g (qB x)).trans (congrArg (fun f => f x) hB))))
  exact ⟨C, f', g', hfg⟩

/-- Coverage and relations certify the underlying Type cocone of the specified
source diagram. The certificate is asserted in Prop; no presentation stage or
colimit data are selected to define a new object. -/
theorem sourceTypeIsColimit
    (presentation : Presentation (p := p) (Rh := Rh)) :
    Nonempty (IsColimit
      ((forget (CommAlgCat.{u} R)).mapCocone (sourceCocone (p := p) presentation))) := by
  refine ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩
  · intro z
    obtain ⟨A, a, ha⟩ := sourceMap_surjective presentation z
    exact ⟨A, a, ha.symm⟩
  · intro A B a b hab
    exact sourceMap_exists_common_stage presentation a b hab

/-- Equality in the target is exactly equality at a common stage of the
specified pointed-etale source diagram. -/
@[stacks 04GV "source pointed-etale relation identification"]
theorem sourceMap_eq_iff_common_stage
    (presentation : Presentation (p := p) (Rh := Rh))
    {A B : category p} (a : A.obj.left) (b : B.obj.left) :
    (sourceMap (p := p) (Rh := Rh) presentation A).hom a =
        (sourceMap (p := p) (Rh := Rh) presentation B).hom b ↔
      ∃ (C : category p) (f : A ⟶ C) (g : B ⟶ C),
        ((sourceDiagram p).map f).hom a = ((sourceDiagram p).map g).hom b := by
  letI : Small.{u} R := Small.mk' (Equiv.ulift : ULift.{u} R ≃ R).symm
  letI : IsFiltered (category p) := CommAlgCat.Over.Etale.instIsFiltered
  obtain ⟨hsourceType⟩ := sourceTypeIsColimit presentation
  constructor
  · intro hab
    obtain ⟨C, f, g, hfg⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff
        (sourceDiagram p ⋙ forget (CommAlgCat.{u} R))
        hsourceType).mp hab
    exact ⟨C, f, g, hfg⟩
  · rintro ⟨C, f, g, hfg⟩
    have hf := congrArg (fun k => k.hom a)
      (sourceMap_naturality (p := p) (Rh := Rh) presentation f)
    have hg := congrArg (fun k => k.hom b)
      (sourceMap_naturality (p := p) (Rh := Rh) presentation g)
    have hf' :
        (sourceMap (p := p) (Rh := Rh) presentation C).hom
            (((sourceDiagram p).map f).hom a) =
          (sourceMap (p := p) (Rh := Rh) presentation A).hom a := by
      change (sourceMap (p := p) (Rh := Rh) presentation C).hom
          (((sourceDiagram p).map f).hom a) =
        (sourceMap (p := p) (Rh := Rh) presentation A).hom a at hf
      exact hf
    have hg' :
        (sourceMap (p := p) (Rh := Rh) presentation C).hom
            (((sourceDiagram p).map g).hom b) =
          (sourceMap (p := p) (Rh := Rh) presentation B).hom b := by
      change (sourceMap (p := p) (Rh := Rh) presentation C).hom
          (((sourceDiagram p).map g).hom b) =
        (sourceMap (p := p) (Rh := Rh) presentation B).hom b at hg
      exact hg
    calc
      (sourceMap (p := p) (Rh := Rh) presentation A).hom a =
          (sourceMap (p := p) (Rh := Rh) presentation C).hom
            (((sourceDiagram p).map f).hom a) := hf'.symm
      _ = (sourceMap (p := p) (Rh := Rh) presentation C).hom
            (((sourceDiagram p).map g).hom b) := by rw [hfg]
      _ = (sourceMap (p := p) (Rh := Rh) presentation B).hom b := by
        exact hg'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An actual universal property for the specified source cocone. The ring
comparison is formed in a larger universe and reflected along the fully
faithful universe embedding, so no small-universe colimit is assumed. -/
noncomputable def sourceColimit
    (presentation : Presentation (p := p) (Rh := Rh)) :
    IsColimit (sourceCocone (p := p) presentation) := by
  letI : Algebra R Rh := sourceAlgebra (p := p)
  letI : Small.{u} R := Small.mk' (Equiv.ulift : ULift.{u} R ≃ R).symm
  letI : IsFiltered (category p) := CommAlgCat.Over.Etale.instIsFiltered
  letI : Nonempty (category p) := IsFiltered.nonempty
  let c := sourceCocone presentation
  let h : IsColimit ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c) := by
    let L : CommRingCat.{u} ⥤ CommRingCat.{u + 1} :=
      { obj := fun A => CommRingCat.of (ULift.{u + 1} A)
        map := fun f => CommRingCat.ofHom f.hom.ulift }
    let hL : L.FullyFaithful :=
      { preimage := fun f => CommRingCat.ofHom
          (ULift.ringEquiv.toRingHom.comp
            (f.hom.comp ULift.ringEquiv.symm.toRingHom)) }
    letI : L.Full := hL.full
    letI : L.Faithful := hL.faithful
    letI : HasColimitsOfSize.{u, u + 1} CommRingCat.{u + 1} :=
      hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
    letI : PreservesFilteredColimitsOfSize.{u, u + 1}
        (forget CommRingCat.{u + 1}) :=
      preservesFilteredColimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} _
    let D := sourceDiagram p ⋙ forget₂ (CommAlgCat R) CommRingCat ⋙ L
    let t := L.mapCocone ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c)
    let hc := colimit.isColimit D
    let comparison := hc.desc t
    have hfac (A : category p) (a : A.obj.left) :
        comparison.hom ((colimit.ι D A).hom (ULift.up a)) =
          ULift.up ((c.ι.app A).hom a) :=
      congrArg (fun f => f.hom (ULift.up a)) (hc.fac t A)
    have htype := isColimitOfPreserves (forget CommRingCat) hc
    have hbij : Function.Bijective comparison := by
      constructor
      · intro x y hxy
        obtain ⟨A, a, rfl⟩ := Types.jointly_surjective_of_isColimit htype x
        obtain ⟨B, b, rfl⟩ := Types.jointly_surjective_of_isColimit htype y
        change comparison.hom ((colimit.ι D A).hom (ULift.up a.down)) =
          comparison.hom ((colimit.ι D B).hom (ULift.up b.down)) at hxy
        rw [hfac, hfac] at hxy
        obtain ⟨C, f, g, heq⟩ := sourceMap_exists_common_stage presentation a.down b.down
          (congrArg ULift.down hxy)
        apply (Types.FilteredColimit.isColimit_eq_iff _ htype).mpr
        exact ⟨C, f, g, congrArg ULift.up heq⟩
      · intro z
        obtain ⟨A, a, ha⟩ := sourceMap_surjective presentation z.down
        exact ⟨(colimit.ι D A).hom (ULift.up a),
          (hfac A a).trans (congrArg ULift.up ha)⟩
    letI : IsIso comparison := (ConcreteCategory.isIso_iff_bijective comparison).mpr hbij
    exact isColimitOfReflects L (hc.ofPointIso (t := t))
  refine
    { desc := fun s => CommAlgCat.ofHom
        { toRingHom := (h.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
          commutes' := ?_ }
      fac := ?_
      uniq := ?_ }
  · rename_i s
    intro r
    obtain ⟨A⟩ := ‹Nonempty (category p)›
    have hf := congrArg (fun f => f.hom (algebraMap R ((sourceDiagram p).obj A) r))
      (h.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) A)
    change (h.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
        ((c.ι.app A).hom (algebraMap R ((sourceDiagram p).obj A) r)) =
      (s.ι.app A).hom (algebraMap R ((sourceDiagram p).obj A) r) at hf
    rw [(c.ι.app A).hom.commutes, (s.ι.app A).hom.commutes] at hf
    exact hf
  · intro s A
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom
      (h.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) A)
  · intro s m hm
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom (h.uniq
      ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)
      (CommRingCat.ofHom m.hom.toRingHom)
      (fun A => congrArg (fun f => CommRingCat.ofHom f.hom.toRingHom) (hm A)))

/-- The source cocone is colimiting. -/
@[stacks 04GV "source pointed-etale henselization colimit"]
theorem sourceIsColimit
    (presentation : Presentation (p := p) (Rh := Rh)) :
    Nonempty (IsColimit (sourceCocone (p := p) presentation)) :=
  ⟨sourceColimit presentation⟩

section LocalizedColimit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Restrict a localized cocone to the source algebras using their actual
localization maps. The scalar action on its point is restriction along `R → Rₚ`. -/
noncomputable def sourceCoconeOfLocalized (c : Cocone (localizedDiagram p)) :
    Cocone (sourceDiagram p) := by
  letI : Algebra R c.pt := Algebra.restrictScalars R (Localization.AtPrime p) c.pt
  refine
    { pt := CommAlgCat.of R c.pt
      ι :=
        { app := fun A => CommAlgCat.ofHom
            { toRingHom := (c.ι.app A).hom.toRingHom.comp
                (algebraMap A.obj.left
                  (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)))
              commutes' := fun r => by
                letI := CommAlgCat.Over.Target.Localization.algebra
                  (Ideal.ker_algebraMap_residueField (I := p)) A.obj
                change (c.ι.app A).hom
                  (algebraMap A.obj.left
                    (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj))
                    (algebraMap R A.obj.left r)) =
                  algebraMap (Localization.AtPrime p) c.pt
                    (algebraMap R (Localization.AtPrime p) r)
                rw [← Localization.localRingHom_to_map p
                  (CommAlgCat.Over.Target.kernel A.obj) (algebraMap R A.obj.left)
                  (CommAlgCat.Over.Target.baseComap
                    (Ideal.ker_algebraMap_residueField (I := p)) A.obj) r]
                exact (c.ι.app A).hom.commutes _ }
          naturality := ?_ } }
  intro A B f
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  have h := congrArg (fun g => g.hom
    (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) (c.w f)
  change (c.ι.app B).hom
    ((CommAlgCat.Over.Target.Localization.hom f.hom)
      (algebraMap A.obj.left
        (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) =
    (c.ι.app A).hom (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a) at h
  change (c.ι.app B).hom
    (algebraMap B.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel B.obj))
      (CommAlgCat.Over.Target.hom f.hom a)) =
    (c.ι.app A).hom (algebraMap A.obj.left
      (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)
  simpa only [CommAlgCat.Over.Target.Localization.hom,
    Localization.localRingHom_to_map] using h

/-- A source colimit certificate supplies the localized descent map. Its
underlying ring map is exactly descent of `sourceCoconeOfLocalized`. -/
noncomputable def localizedDescOfSource
    (presentation : Presentation (p := p) (Rh := Rh))
    (hsource : IsColimit presentation.sourceCocone)
    (c : Cocone (localizedDiagram p)) : presentation.cocone.pt ⟶ c.pt := by
  let f := hsource.desc (sourceCoconeOfLocalized c)
  refine CommAlgCat.ofHom
    { toRingHom := f.hom.toRingHom
      commutes' := ?_ }
  have he : f.hom.toRingHom.comp (algebraMap (Localization.AtPrime p) Rh) =
      algebraMap (Localization.AtPrime p) c.pt := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro r
    exact f.hom.commutes r
  exact RingHom.congr_fun he

/-- The descended localized map has the prescribed component at every stage. -/
theorem localizedDescOfSource_fac
    (presentation : Presentation (p := p) (Rh := Rh))
    (hsource : IsColimit presentation.sourceCocone)
    (c : Cocone (localizedDiagram p)) (A : category p) :
    presentation.cocone.ι.app A ≫ localizedDescOfSource presentation hsource c =
      c.ι.app A := by
  letI := CommAlgCat.Over.Target.Localization.algebra
    (Ideal.ker_algebraMap_residueField (I := p)) A.obj
  apply CommAlgCat.hom_ext
  apply AlgHom.coe_ringHom_injective
  change ((localizedDescOfSource presentation hsource c).hom.toRingHom.comp
      (ringHom (p := p) A (presentation.lift A).hom)) =
    ((c.ι.app A).hom.toRingHom :
      Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj) →+* c.pt)
  apply IsLocalization.ringHom_ext (CommAlgCat.Over.Target.kernel A.obj).primeCompl
  apply RingHom.ext
  intro a
  exact congrArg (fun g => g.hom a) (hsource.fac (sourceCoconeOfLocalized c) A)

/-- Transfer an actual source universal property to the actual localized
cocone. No colimit object or existence witness is selected in this construction. -/
noncomputable def localizedIsColimitOfSource
    (presentation : Presentation (p := p) (Rh := Rh))
    (hsource : IsColimit presentation.sourceCocone) : IsColimit presentation.cocone where
  desc := localizedDescOfSource presentation hsource
  fac := localizedDescOfSource_fac presentation hsource
  uniq c m hm := by
    letI : Algebra R Rh := sourceAlgebra (p := p)
    letI : Algebra R c.pt := Algebra.restrictScalars R (Localization.AtPrime p) c.pt
    let m' : presentation.sourceCocone.pt ⟶ (sourceCoconeOfLocalized c).pt :=
      CommAlgCat.ofHom
        { toRingHom := m.hom.toRingHom
          commutes' := fun r => m.hom.commutes (algebraMap R (Localization.AtPrime p) r) }
    have he : m' = hsource.desc (sourceCoconeOfLocalized c) := by
      apply hsource.uniq
      intro A
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro a
      exact congrArg (fun g => g.hom
        (algebraMap A.obj.left
          (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) a)) (hm A)
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    exact congrArg (fun g => g.hom z) he

/-- The actual localized universal property, obtained from the actual source
universal property by restriction and localization descent. -/
noncomputable def localizedColimit
    (presentation : Presentation (p := p) (Rh := Rh)) :
    IsColimit (cocone (p := p) presentation) :=
  localizedIsColimitOfSource presentation (sourceColimit presentation)

/-- The localized colimit assertion follows from the source colimit assertion
through the explicit descent construction. -/
@[stacks 04GV "localized pointed-etale henselization colimit"]
theorem isColimit (presentation : Presentation (p := p) (Rh := Rh)) :
    Nonempty (IsColimit (cocone (p := p) presentation)) :=
  ⟨localizedColimit presentation⟩

end LocalizedColimit

end Presentation

/-- Any family of local lifts is natural, by uniqueness and locality of the
localized transition maps. -/
theorem lifts_naturality
    (lifts : ∀ A : category p, Lift (p := p) (Rh := Rh) A)
    {A B : category p} (f : A ⟶ B) :
    CommAlgCat.Over.Target.Localization.morphism
        (Ideal.ker_algebraMap_residueField (I := p)) f.hom ≫
        (lifts B).hom = (lifts A).hom := by
  apply (lifts A).unique
  change maximalIdeal (Localization.AtPrime (CommAlgCat.Over.Target.kernel A.obj)) =
    Ideal.comap ((ringHom (p := p) B (lifts B).hom).comp
      (CommAlgCat.Over.Target.Localization.hom f.hom)) (maximalIdeal Rh)
  rw [← Ideal.comap_comap, ← (lifts B).comap_maximalIdeal,
    CommAlgCat.Over.Target.Localization.hom_comap_maximalIdeal]

/-- The presentation obtained from the constructed local stage maps. -/
noncomputable def presentation : Presentation (p := p) (Rh := Rh) where
  lift := liftOfHenselization
  naturality := lifts_naturality _

/-- Presentation data exist for a chosen henselization target. -/
@[stacks 04GV "existence of pointed-etale henselization presentation"]
theorem exists_presentation :
    Nonempty (Presentation (p := p) (Rh := Rh)) := ⟨presentation⟩

end Target

end IsHenselizationOf.PointedEtale
