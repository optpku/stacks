module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalRepresentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

attribute [local instance] SheafOfModules.CochainComplex.restrictionToOver_additive
  SheafOfModules.CochainComplex.restrictionToOverMap_additive

/-!
# Local homotopy and lifting for strictly perfect complexes

The cover-wise predicates in this file are the reusable ringed-site layer.  They are independent
of the presentation of a ringed space as an opens site; the corresponding open-cover views live
in the ringed-space facade.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open RingedSite (ModuleCat)
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.CochainComplex

variable {X : RingedSite.{u, v, w}}
variable [UnivLE.{max u v, w}]

/- The cover-wise lifting predicate is kept separate from the null-homotopy predicate so that
   later mapping-cone and descent arguments can use it without unfolding either presentation. -/
/-- A morphism `α : E ⟶ F` locally lifts through `f : G ⟶ F` at `U` when, on every member of a
cover of `U`, there is a lift whose composite with the restricted `f` is homotopic to the
restricted `α`. -/
@[stacks 08FQ "cover-wise local lifting"]
def IsLocallyLiftableAt
    {E F G : _root_.CochainComplex (ModuleCat.{w} X) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : X.carrier) : Prop :=
  ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow,
    ∃ β : (localizedRestrictionComplex.{w} X I.Y).obj E ⟶
        (localizedRestrictionComplex.{w} X I.Y).obj G,
      Nonempty (Homotopy
        ((localizedRestrictionComplex.{w} X I.Y).map α)
        (β ≫ (localizedRestrictionComplex.{w} X I.Y).map f))

omit [UnivLE.{max u v, w}] in
/-- The cover-wise lifting predicate is definitionally the displayed restriction-and-homotopy
criterion. -/
theorem isLocallyLiftableAt_iff
    {E F G : _root_.CochainComplex (ModuleCat.{w} X) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : X.carrier) :
    IsLocallyLiftableAt α f U ↔
      ∃ T : X.siteTopology.Cover U, ∀ I : T.Arrow,
        ∃ β : (localizedRestrictionComplex.{w} X I.Y).obj E ⟶
            (localizedRestrictionComplex.{w} X I.Y).obj G,
          Nonempty (Homotopy
            ((localizedRestrictionComplex.{w} X I.Y).map α)
            (β ≫ (localizedRestrictionComplex.{w} X I.Y).map f)) := Iff.rfl

namespace IsStrictlyPerfect

variable [HasWeakSheafify X.siteTopology AddCommGrpCat.{w}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.carrier, HasWeakSheafify (X.localization U).siteTopology AddCommGrpCat.{w}]
variable [∀ U : X.carrier,
  (X.localization U).siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]

/- The bounds and vanishing hypotheses below are intentionally stated at the homology-map level.
   This keeps the API usable for any later source of acyclic or truncated complexes. -/
namespace NullHomotopy
/-- A strictly perfect source maps locally null-homotopically into an acyclic complex. -/
@[stacks 08FP "strictly perfect source and acyclic target"]
theorem at_of_acyclic
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ}
    (hE : IsStrictlyPerfect E) (α : E ⟶ F) (hF : F.Acyclic) (U : X.carrier) :
    IsLocallyNullHomotopicAt α U := sorry

/-- A strictly perfect source bounded below by `a` maps locally null-homotopically into a complex
whose homology vanishes in all degrees at least `a`. -/
@[stacks 08FP "bounded-below local null homotopy"]
theorem at_of_isStrictlyGE
    {E F : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE_ge : E.IsStrictlyGE a) (α : E ⟶ F)
    (hF : ∀ i : ℤ, a ≤ i → IsZero (F.homology i)) (U : X.carrier) :
    IsLocallyNullHomotopicAt α U := sorry

end NullHomotopy

namespace Lift
/-- A bounded-below strictly perfect source locally lifts through a map that is an isomorphism
above `a` and an epimorphism in degree `a`, up to homotopy. -/
@[stacks 08FQ "bounded-below local lifting"]
theorem at_of_isStrictlyGE
    {E F G : _root_.CochainComplex (ModuleCat.{w} X) ℤ} (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE_ge : E.IsStrictlyGE a)
    (α : E ⟶ F) (f : G ⟶ F)
    (hf_iso : ∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap f j))
    (hf_epi : Epi (HomologicalComplex.homologyMap f a)) (U : X.carrier) :
    IsLocallyLiftableAt α f U := sorry

end Lift

end IsStrictlyPerfect

end RingedSite.CochainComplex


namespace SheafOfModules.CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

/-- A chain map of actual module sheaves lifts through another chain map on a slice, up to
homotopy, without changing its coefficient universe. -/
def IsLiftableOn
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : C) : Prop :=
  ∃ β : (restrictionToOver R U).obj E ⟶ (restrictionToOver R U).obj G,
    Nonempty (Homotopy ((restrictionToOver R U).map α)
      (β ≫ (restrictionToOver R U).map f))

/-- Cover-wise lifting up to homotopy for actual module sheaves. In particular one can take
`C` to be a slice of a large site and keep `SheafOfModules.{w}` throughout. -/
def IsLocallyLiftableAt
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : C) : Prop :=
  ∃ T : J.Cover U, ∀ I : T.Arrow, IsLiftableOn α f I.Y

/-- The actual-sheaf lifting predicate exposes its covering, lifts and homotopies. -/
theorem isLocallyLiftableAt_iff
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : C) :
    IsLocallyLiftableAt α f U ↔
      ∃ T : J.Cover U, ∀ I : T.Arrow,
        ∃ β : (restrictionToOver R I.Y).obj E ⟶ (restrictionToOver R I.Y).obj G,
          Nonempty (Homotopy ((restrictionToOver R I.Y).map α)
            (β ≫ (restrictionToOver R I.Y).map f)) := Iff.rfl

end SheafOfModules.CochainComplex

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Finitely many sections lift simultaneously through an epimorphism on one covering. The
cover is the finite intersection of the image-sieve covers, including the empty family case.
Neither its construction nor the coefficient universe requires a bound on the site universe. -/
theorem exists_cover_lifts_finite_sections
    {F G : SheafOfModules.{w} R} (p : G ⟶ F) [Epi p]
    {ι : Type*} [Finite ι] (U : C) (s : ι → F.val.obj (Opposite.op U)) :
    ∃ T : J.Cover U, ∀ I : T.Arrow, ∀ i : ι,
      ∃ t : G.val.obj (Opposite.op I.Y),
        p.val.app (Opposite.op I.Y) t = F.val.map I.f.op (s i) := by
  classical
  letI := Fintype.ofFinite ι
  letI : Presheaf.IsLocallySurjective J ((toSheaf R).map p).hom :=
    UniverseLift.FixedCoefficients.isLocallySurjective_of_epi R p
  let S : ι → J.Cover U := fun i ↦
    ⟨Presheaf.imageSieve ((toSheaf R).map p).hom (s i),
      Presheaf.imageSieve_mem J ((toSheaf R).map p).hom (s i)⟩
  refine ⟨Finset.univ.inf S, ?_⟩
  intro I i
  have hle : Finset.univ.inf S ≤ S i := Finset.inf_le (Finset.mem_univ i)
  exact hle I.f I.hf


/-- A map from a finite free module sheaf lifts through an epimorphism on a cover. The proof
lifts the images of all basis vectors on a finite common refinement and uses the restricted
coproduct's universal property to construct the module morphism. -/
@[stacks 08FN "finite free source"]
theorem exists_cover_lift_from_free
    {F G : SheafOfModules.{w} R} (p : G ⟶ F) [Epi p]
    {ι : Type w} [Finite ι] (α : free ι ⟶ F) (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : (free (R := R) ι).over I.Y ⟶ G.over I.Y,
        β ≫ p.over I.Y = α.over I.Y := by
  classical
  let b := F.freeHomEquiv α
  obtain ⟨T, hT⟩ := exists_cover_lifts_finite_sections p U
    (fun i ↦ (b i).val (Opposite.op U))
  refine ⟨T, ?_⟩
  intro I
  choose t ht using hT I
  let H := overFunctor R I.Y
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget I.Y) (𝟙 (R.over I.Y))).Additive
  letI : PreservesFiniteCoproducts H := Functor.preservesFiniteCoproductsOfAdditive H
  let c : Cofan (fun _ : ι ↦ H.obj (unit R)) :=
    Cofan.mk (G.over I.Y) (fun i ↦ (G.over I.Y).unitHomEquiv.symm
      ((sectionsOverEquiv G I.Y).symm (t i)))
  let hc := isColimitOfPreserves H (isColimitFreeCofan (R := R) ι)
  let β := hc.desc c
  refine ⟨β, ?_⟩
  apply hc.hom_ext
  rintro ⟨i⟩
  change H.map (ιFree i) ≫ (β ≫ p.over I.Y) = H.map (ιFree i) ≫ H.map α
  rw [← Category.assoc]
  have hβ : H.map (ιFree i) ≫ β = c.inj i := hc.fac c (Discrete.mk i)
  rw [hβ, ← H.map_comp]
  apply (F.over I.Y).unitHomEquiv.injective
  apply (sectionsOverEquiv F I.Y).injective
  change sectionsOverEquiv F I.Y
    ((F.over I.Y).unitHomEquiv
      (((G.over I.Y).unitHomEquiv.symm
        ((sectionsOverEquiv G I.Y).symm (t i))) ≫ p.over I.Y)) = _
  rw [unitHomEquiv_comp_apply, Equiv.apply_symm_apply,
    sectionsOverEquiv_sectionsMap, Equiv.apply_symm_apply]
  change p.val.app (Opposite.op I.Y) (t i) = (b i).val (Opposite.op I.Y)
  rw [ht i]
  exact (b i).property I.f.op

/-- Local lifting passes from a finite free module to any explicitly specified retract. The
lift is the composite of the restricted split inclusion and the finite-free lift. -/
@[stacks 08FN "retract of a finite free source"]
theorem exists_cover_lift_of_retract_free
    {E F G : SheafOfModules.{w} R} (p : G ⟶ F) [Epi p]
    {ι : Type w} [Finite ι] (r : Retract E (free ι)) (α : E ⟶ F) (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : E.over I.Y ⟶ G.over I.Y,
        β ≫ p.over I.Y = α.over I.Y := by
  obtain ⟨T, hT⟩ := exists_cover_lift_from_free p (r.r ≫ α) U
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, hβ⟩ := hT I
  refine ⟨r.i.over I.Y ≫ β, ?_⟩
  rw [Category.assoc, hβ, ← Functor.map_comp]
  simp only [← Category.assoc, r.retract, Category.id_comp]

/-- The finite-free retract property suffices for local lifting of a module-sheaf map. All
maps and coefficients are those of the actual module-sheaf category, even on a large site. -/
@[stacks 08FN]
theorem exists_cover_lift_of_finiteFreeRetract
    {E F G : SheafOfModules.{w} R}
    (hE : finiteFreeRetractModuleProperty R E) (p : G ⟶ F) [Epi p]
    (α : E ⟶ F) (U : C) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : E.over I.Y ⟶ G.over I.Y,
        β ≫ p.over I.Y = α.over I.Y := by
  obtain ⟨M, hM, ⟨r⟩⟩ := hE
  obtain ⟨ι, hι, ⟨e⟩⟩ := hM.exists_iso_free
  letI := hι
  exact exists_cover_lift_of_retract_free p (r.trans (Retract.ofIso e)) α U


set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local lifting also applies to a map specified only on a slice; the source and the
surjection are the restrictions of the specified ambient modules. -/
theorem exists_cover_lift_on_from_free
    {F G : SheafOfModules.{w} R} (p : G ⟶ F) [Epi p]
    {ι : Type w} [Finite ι] (U : C)
    (α : (free (R := R) ι).over U ⟶ F.over U) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : (free (R := R) ι).over I.Y ⟶ G.over I.Y,
        β ≫ p.over I.Y = (overMap R I.f).map α := by
  classical
  let HU := overFunctor R U
  let b (i : ι) := (F.over U).unitHomEquiv (HU.map (ιFree i) ≫ α)
  let s (i : ι) := sectionsOverEquiv F U (b i)
  obtain ⟨T, hT⟩ := exists_cover_lifts_finite_sections p U s
  refine ⟨T, ?_⟩
  intro I
  choose t ht using hT I
  let H := overFunctor R I.Y
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget I.Y) (𝟙 (R.over I.Y))).Additive
  letI : PreservesFiniteCoproducts H := Functor.preservesFiniteCoproductsOfAdditive H
  let c : Cofan (fun _ : ι ↦ H.obj (unit R)) :=
    Cofan.mk (G.over I.Y) (fun i ↦ (G.over I.Y).unitHomEquiv.symm
      ((sectionsOverEquiv G I.Y).symm (t i)))
  let hc := isColimitOfPreserves H (isColimitFreeCofan (R := R) ι)
  let β := hc.desc c
  refine ⟨β, ?_⟩
  apply hc.hom_ext
  rintro ⟨i⟩
  change H.map (ιFree i) ≫ (β ≫ p.over I.Y) = H.map (ιFree i) ≫ (overMap R I.f).map α
  rw [← Category.assoc]
  have hβ : H.map (ιFree i) ≫ β = c.inj i := hc.fac c (Discrete.mk i)
  rw [hβ]
  apply (F.over I.Y).unitHomEquiv.injective
  apply (sectionsOverEquiv F I.Y).injective
  change sectionsOverEquiv F I.Y
    ((F.over I.Y).unitHomEquiv
      (((G.over I.Y).unitHomEquiv.symm
        ((sectionsOverEquiv G I.Y).symm (t i))) ≫ p.over I.Y)) = _
  rw [unitHomEquiv_comp_apply, Equiv.apply_symm_apply,
    sectionsOverEquiv_sectionsMap, Equiv.apply_symm_apply]
  change p.val.app (Opposite.op I.Y) (t i) =
    (b i).val (Opposite.op (Over.mk ((𝟙 I.Y) ≫ I.f)))
  rw [ht i, Category.id_comp]
  have h := (b i).property
    ((Over.homMk I.f (Category.comp_id I.f) : Over.mk I.f ⟶ Over.mk (𝟙 U)).op)
  exact h

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Slice-wise lifting from a finite-free retract is compatible with the prescribed
restriction along every covering arrow. -/
theorem exists_cover_lift_on_of_finiteFreeRetract
    {E F G : SheafOfModules.{w} R}
    (hE : finiteFreeRetractModuleProperty R E) (p : G ⟶ F) [Epi p]
    (U : C) (α : E.over U ⟶ F.over U) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : E.over I.Y ⟶ G.over I.Y,
        β ≫ p.over I.Y = (overMap R I.f).map α := by
  obtain ⟨M, hM, ⟨r⟩⟩ := hE
  obtain ⟨ι, hι, ⟨e⟩⟩ := hM.exists_iso_free
  letI := hι
  let r' := r.trans (Retract.ofIso e)
  obtain ⟨T, hT⟩ := exists_cover_lift_on_from_free p U (r'.r.over U ≫ α)
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, hβ⟩ := hT I
  let αV : E.over I.Y ⟶ F.over I.Y := (overMap R I.f).map α
  have hβ' : β ≫ p.over I.Y = r'.r.over I.Y ≫ αV :=
    hβ.trans ((overMap R I.f).map_comp (r'.r.over U) α)
  refine ⟨r'.i.over I.Y ≫ β, ?_⟩
  rw [Category.assoc]
  change r'.i.over I.Y ≫ β ≫ p.over I.Y = αV
  rw [hβ']
  calc
    _ = ((overFunctor R I.Y).map r'.i ≫ (overFunctor R I.Y).map r'.r) ≫ αV :=
      (Category.assoc _ _ _).symm
    _ = (overFunctor R I.Y).map (r'.i ≫ r'.r) ≫ αV :=
      congrArg (fun t ↦ t ≫ αV) ((overFunctor R I.Y).map_comp r'.i r'.r).symm
    _ = αV := by rw [r'.retract, CategoryTheory.Functor.map_id, Category.id_comp]


set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cycle-valued map from a finite-free retract has local primitives whenever the target
complex is exact in that degree. The factor through cycles uses the canonical kernel fork
and the proved pointwise preservation of finite limits by restriction. -/
theorem exists_cover_local_primitive
    {M : SheafOfModules.{w} R} (hM : finiteFreeRetractModuleProperty R M)
    (F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ) (n : ℤ)
    (hF : F.ExactAt n) (U : C) (α : M.over U ⟶ (F.X n).over U)
    (hα : α ≫ (F.d n (n + 1)).over U = 0) :
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ β : M.over I.Y ⟶ (F.X (n - 1)).over I.Y,
        β ≫ (F.d (n - 1) n).over I.Y = (overMap R I.f).map α := by
  letI : F.HasHomology n := hF.hasHomology
  let p := F.toCycles (n - 1) n
  have hF' : (F.sc' (n - 1) n (n + 1)).Exact :=
    (F.exactAt_iff' (n - 1) n (n + 1)
      ((up ℤ).prev_eq' (by simp)) ((up ℤ).next_eq' (by simp))).mp hF
  letI : (F.sc' (n - 1) n (n + 1)).HasHomology := hF'.hasHomology
  let e := F.cyclesIsoSc' (n - 1) n (n + 1)
    ((up ℤ).prev_eq' (by simp)) ((up ℤ).next_eq' (by simp))
  letI : Epi p := by
    apply (epi_comp_iff_of_isIso p e.hom).mp
    change Epi (F.toCycles (n - 1) n ≫ e.hom)
    rw [F.toCycles_cyclesIsoSc'_hom]
    exact hF'.epi_toCycles
  let H := overFunctor R U
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  letI : PreservesFiniteLimits H :=
    CochainComplex.moduleRestriction_preservesFiniteLimits R U
  let k := KernelFork.mapIsLimit _ (F.cyclesIsKernel n (n + 1) ((up ℤ).next_eq' (by simp))) H
  let c := KernelFork.ofι α hα
  let a : M.over U ⟶ (F.cycles n).over U := k.lift c
  have ha : a ≫ (F.iCycles n).over U = α := k.fac c WalkingParallelPair.zero
  obtain ⟨T, hT⟩ := exists_cover_lift_on_of_finiteFreeRetract hM p U a
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨β, hβ⟩ := hT I
  refine ⟨β, ?_⟩
  have hp : p ≫ F.iCycles n = F.d (n - 1) n := F.toCycles_i (n - 1) n
  let aV : M.over I.Y ⟶ (F.cycles n).over I.Y := (overMap R I.f).map a
  let αV : M.over I.Y ⟶ (F.X n).over I.Y := (overMap R I.f).map α
  have hβ' : β ≫ p.over I.Y = aV := hβ
  have hpV : (F.d (n - 1) n).over I.Y = p.over I.Y ≫ (F.iCycles n).over I.Y :=
    (congrArg (overFunctor R I.Y).map hp).symm.trans
      ((overFunctor R I.Y).map_comp p (F.iCycles n))
  have haV : aV ≫ (F.iCycles n).over I.Y = αV := by
    calc
      _ = (overMap R I.f).map (a ≫ (F.iCycles n).over U) :=
        ((overMap R I.f).map_comp a ((F.iCycles n).over U)).symm
      _ = αV := congrArg (overMap R I.f).map ha
  change β ≫ (F.d (n - 1) n).over I.Y = αV
  rw [hpV, ← Category.assoc, hβ', haV]

end SheafOfModules


namespace SheafOfModules.CochainComplex

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

-- Use the canonical biproducts obtained from the pointwise finite products of actual sheaves.
-- This is local: no change to the bundled RingedSite instances is needed.
local instance actualSheafBinaryBiproducts : HasBinaryBiproducts (SheafOfModules.{w} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- Exactness of the mapping-cone triangle in the homotopy category gives precisely the
obstruction to lifting a chain map, with no projectivity or size hypothesis. -/
theorem homotopyLift_iff_nullHomotopyCone
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) :
    (∃ β : E ⟶ G, Nonempty (Homotopy α (β ≫ f))) ↔
      Nonempty (Homotopy (α ≫ _root_.CochainComplex.mappingCone.inr f) 0) := by
  let q := HomotopyCategory.quotient (SheafOfModules.{w} R) (up ℤ)
  let T := _root_.CochainComplex.mappingCone.triangleh f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hzero : q.map f ≫ q.map (_root_.CochainComplex.mappingCone.inr f) = 0 :=
    CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₁₂ T hT
  constructor
  · rintro ⟨β, ⟨h⟩⟩
    apply (HomotopyCategory.quotient_map_eq_zero_iff _).mp
    change q.map (α ≫ _root_.CochainComplex.mappingCone.inr f) = 0
    have hα : q.map α = q.map β ≫ q.map f := by
      simpa only [q, Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _ h
    rw [q.map_comp, hα, Category.assoc, hzero, comp_zero]
  · intro h
    have hα : q.map α ≫ q.map (_root_.CochainComplex.mappingCone.inr f) = 0 := by
      rw [← q.map_comp]
      exact (HomotopyCategory.quotient_map_eq_zero_iff _).mpr h
    obtain ⟨β, hβ⟩ := CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ T hT
      (q.map α) hα
    obtain ⟨β', hβ'⟩ := q.map_surjective β
    refine ⟨β', ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
    change q.map α = q.map (β' ≫ f)
    rw [q.map_comp, hβ']
    exact hβ

/-- The obstruction criterion commutes with the canonical slice restriction. The cone
comparison is mathlib's comparison for the specified map and the specified restriction
functor; no comparison isomorphism is supplied or selected by the caller. -/
theorem isLiftableOn_iff_nullHomotopicConeOn
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : C) :
    IsLiftableOn α f U ↔
      IsNullHomotopicOn (α ≫ _root_.CochainComplex.mappingCone.inr f) U := by
  let H := overFunctor R U
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  let L := restrictionToOver R U
  let e := _root_.CochainComplex.mappingCone.mapHomologicalComplexIso f H
  have he : L.map (_root_.CochainComplex.mappingCone.inr f) ≫ e.hom =
      _root_.CochainComplex.mappingCone.inr (L.map f) :=
    _root_.CochainComplex.mappingCone.map_inr f H
  have hfac : L.map (α ≫ _root_.CochainComplex.mappingCone.inr f) ≫ e.hom =
      L.map α ≫ _root_.CochainComplex.mappingCone.inr (L.map f) := by
    rw [L.map_comp, Category.assoc, he]
  have hfac' : (L.map α ≫ _root_.CochainComplex.mappingCone.inr (L.map f)) ≫ e.inv =
      L.map (α ≫ _root_.CochainComplex.mappingCone.inr f) := by
    rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]
  change (∃ β, Nonempty (Homotopy (L.map α) (β ≫ L.map f))) ↔ _
  rw [homotopyLift_iff_nullHomotopyCone]
  constructor
  · rintro ⟨h⟩
    have h' := h.compRight e.inv
    simp only [zero_comp] at h'
    change Homotopy ((L.map α ≫ _root_.CochainComplex.mappingCone.inr (L.map f)) ≫ e.inv) 0 at h'
    rw [hfac'] at h'
    exact ⟨h'⟩
  · rintro ⟨h⟩
    have h' := h.compRight e.hom
    simp only [zero_comp] at h'
    change Homotopy (L.map (α ≫ _root_.CochainComplex.mappingCone.inr f) ≫ e.hom) 0 at h'
    rw [hfac] at h'
    exact ⟨h'⟩

/-- Cover-wise lifting has the same canonical mapping-cone obstruction, on the same cover. -/
theorem isLocallyLiftableAt_iff_locallyNullHomotopicConeAt
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (f : G ⟶ F) (U : C) :
    IsLocallyLiftableAt α f U ↔
      IsLocallyNullHomotopicAt (α ≫ _root_.CochainComplex.mappingCone.inr f) U := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun I ↦ (isLiftableOn_iff_nullHomotopicConeOn α f I.Y).mp (hT I)⟩
  · rintro ⟨T, hT⟩
    exact ⟨T, fun I ↦ (isLiftableOn_iff_nullHomotopicConeOn α f I.Y).mpr (hT I)⟩


open _root_.CochainComplex.HomComplex

/-- A prescribed primitive in degree `n` defines a null-homotopic correction. It changes
only degrees `n` and `n - 1`, so it can be used for downward induction on a finite interval. -/
theorem exists_nullHomotopic_correction
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (n : ℤ) (t : E.X n ⟶ F.X (n - 1)) :
    ∃ δ : E ⟶ F, Nonempty (Homotopy δ 0) ∧
      δ.f n = t ≫ F.d (n - 1) n ∧ ∀ i : ℤ, n < i → δ.f i = 0 := by
  classical
  let z : Cochain E F (-1) := Cochain.single t (-1)
  let h : ∀ i j : ℤ, (up ℤ).Rel j i → (E.X i ⟶ F.X j) :=
    fun i j hij ↦ z.v i j (by change j + 1 = i at hij; omega)
  let δ := Homotopy.nullHomotopicMap' h
  have hδ : Cochain.ofHom δ = Cochain.single (t ≫ F.d (n - 1) n) 0 +
      Cochain.single (E.d (n - 1) n ≫ t) 0 := by
    change Cochain.ofHom (Homotopy.nullHomotopicMap' h) = _
    rw [← δ_neg_one_cochain z]
    rw [Cochain.δ_single t (-1) 0 (by omega) (n - 1) n (by omega) (by omega)]
    simp only [Int.negOnePow_zero, one_smul]
  refine ⟨δ, ⟨Homotopy.nullHomotopy' h⟩, ?_, ?_⟩
  · have e := Cochain.congr_v hδ n n (add_zero n)
    have hz : (Cochain.single (E.d (n - 1) n ≫ t) 0).v n n (add_zero n) = 0 :=
      Cochain.single_v_eq_zero (E.d (n - 1) n ≫ t) 0 n n (add_zero n) (by omega)
    simpa only [Cochain.ofHom_v, Cochain.add_v, Cochain.single_v, hz, add_zero] using e
  · intro i hi
    have e := Cochain.congr_v hδ i i (add_zero i)
    have hz₁ : (Cochain.single (t ≫ F.d (n - 1) n) 0).v i i (add_zero i) = 0 :=
      Cochain.single_v_eq_zero (t ≫ F.d (n - 1) n) 0 i i (add_zero i) (by omega)
    have hz₂ : (Cochain.single (E.d (n - 1) n ≫ t) 0).v i i (add_zero i) = 0 :=
      Cochain.single_v_eq_zero (E.d (n - 1) n ≫ t) 0 i i (add_zero i) (by omega)
    simpa only [Cochain.ofHom_v, Cochain.add_v, hz₁, hz₂, zero_add] using e

/-- For a source concentrated in one degree, a primitive of that component gives a
null-homotopy. The homotopy is the single cochain with that prescribed component. -/
theorem nullHomotopic_of_primitive_of_concentrated
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (n : ℤ) (hE : ∀ i : ℤ, i ≠ n → IsZero (E.X i))
    (t : E.X n ⟶ F.X (n - 1)) (ht : t ≫ F.d (n - 1) n = α.f n) :
    Nonempty (Homotopy α 0) := by
  classical
  refine ⟨(Cochain.equivHomotopy α 0).symm ⟨Cochain.single t (-1), ?_⟩⟩
  have hd : E.d (n - 1) n = 0 := (hE (n - 1) (by omega)).eq_of_src _ _
  rw [Cochain.ofHom_zero, add_zero,
    Cochain.δ_single t (-1) 0 (by omega) (n - 1) n (by omega) (by omega),
    hd, zero_comp, Cochain.single_zero, smul_zero, add_zero, ht]
  apply Cochain.ext₀
  intro i
  by_cases hi : i = n
  · subst i
    simp
  · simp only [Cochain.ofHom_v, Cochain.single_v_eq_zero _ _ i i (add_zero i) hi]
    exact (hE i hi).eq_of_src _ _

/-- The one-degree case of local null-homotopy for strictly perfect sources, proved in the
original coefficient universe. Only exactness at the occupied degree is used. -/
@[stacks 08FP "one-degree source"]
theorem locallyNullHomotopicAt_of_concentrated
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (α : E ⟶ F) (n : ℤ) (hE : ∀ i : ℤ, i ≠ n → IsZero (E.X i))
    (hn : finiteFreeRetractModuleProperty R (E.X n))
    (hF : F.ExactAt n) (U : C) : IsLocallyNullHomotopicAt α U := by
  let H := overFunctor R U
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  have hd : E.d n (n + 1) = 0 := (hE (n + 1) (by omega)).eq_of_tgt _ _
  have hα : (α.f n).over U ≫ (F.d n (n + 1)).over U = 0 := by
    change H.map (α.f n) ≫ H.map (F.d n (n + 1)) = 0
    rw [← H.map_comp, α.comm, hd, zero_comp, H.map_zero]
  obtain ⟨T, hT⟩ := exists_cover_local_primitive hn F n hF U ((α.f n).over U) hα
  refine ⟨T, ?_⟩
  intro I
  obtain ⟨t, ht⟩ := hT I
  let K := overFunctor R I.Y
  letI : K.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget I.Y) (𝟙 (R.over I.Y))).Additive
  apply nullHomotopic_of_primitive_of_concentrated
    ((restrictionToOver R I.Y).map α) n
    (fun i hi ↦ K.map_isZero (hE i hi)) t
  exact ht


set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Downward induction on the number of possibly nonzero components. At each step a local
primitive removes the highest component by a single-cochain null-homotopic correction. -/
theorem locallyNullHomotopicOver_of_finite_interval
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (a : ℤ) (hElo : ∀ i : ℤ, i < a → IsZero (E.X i))
    (hterms : ∀ i : ℤ, finiteFreeRetractModuleProperty R (E.X i))
    (hF : ∀ i : ℤ, a ≤ i → F.ExactAt i) (n : ℕ) :
    ∀ (U : C) (γ : (restrictionToOver R U).obj E ⟶ (restrictionToOver R U).obj F),
      (∀ i : ℤ, a + (n : ℤ) ≤ i → γ.f i = 0) →
      ∃ T : J.Cover U, ∀ I : T.Arrow,
        Nonempty (Homotopy ((restrictionToOverMap R I.f).map γ) 0) := by
  induction n with
  | zero =>
    intro U γ hγ
    let H := overFunctor R U
    letI : H.Additive :=
      inferInstanceAs (SheafOfModules.pushforward.{w}
        (F := Over.forget U) (𝟙 (R.over U))).Additive
    have hzero : γ = 0 := by
      ext i : 1
      by_cases hi : a ≤ i
      · exact hγ i (by simpa using hi)
      · exact (H.map_isZero (hElo i (by omega))).eq_of_src _ _
    refine ⟨⊤, ?_⟩
    intro I
    refine ⟨Homotopy.ofEq ?_⟩
    rw [hzero, Functor.map_zero]
  | succ n ih =>
    intro U γ hγ
    let k : ℤ := a + (n : ℤ)
    have hcycle : γ.f k ≫ (F.d k (k + 1)).over U = 0 := by
      change γ.f k ≫ ((restrictionToOver R U).obj F).d k (k + 1) = 0
      rw [γ.comm, hγ (k + 1) (by dsimp [k]; omega), comp_zero]
    obtain ⟨T, hT⟩ := exists_cover_local_primitive (hterms k) F k
      (hF k (by dsimp [k]; omega)) U (γ.f k) hcycle
    have hstep : ∀ I : T.Arrow, ∃ S : J.Cover I.Y, ∀ K : S.Arrow,
        Nonempty (Homotopy
          ((restrictionToOverMap R K.f).map ((restrictionToOverMap R I.f).map γ)) 0) := by
      intro I
      letI : (overMap.{w} R I.f).Additive := by dsimp only [overMap]; infer_instance
      obtain ⟨t, ht⟩ := hT I
      let γV : (restrictionToOver R I.Y).obj E ⟶ (restrictionToOver R I.Y).obj F :=
        (restrictionToOverMap R I.f).map γ
      obtain ⟨δ, hδ, hδk, hδhi⟩ := exists_nullHomotopic_correction
        (E := (restrictionToOver R I.Y).obj E)
        (F := (restrictionToOver R I.Y).obj F) k t
      let γ' := γV - δ
      have hhigh : ∀ i : ℤ, a + (n : ℤ) ≤ i → γ'.f i = 0 := by
        intro i hi
        change γV.f i - δ.f i = 0
        by_cases hik : i = k
        · subst i
          rw [hδk]
          exact sub_eq_zero.mpr ht.symm
        · have hki : k < i := by dsimp [k] at *; omega
          rw [hδhi i hki]
          change (overMap R I.f).map (γ.f i) - 0 = 0
          rw [hγ i (by dsimp [k] at *; omega), Functor.map_zero, sub_self]
      obtain ⟨S, hS⟩ := ih I.Y γ' hhigh
      refine ⟨S, ?_⟩
      intro K
      obtain ⟨hγ'⟩ := hS K
      obtain ⟨hδ'⟩ := hδ
      let A := overMap R K.f
      letI : A.Additive := by dsimp only [A, overMap]; infer_instance
      have hd := A.mapHomotopy hδ'
      have hsum := hγ'.add hd
      have heq : (restrictionToOverMap R K.f).map γ' +
          (restrictionToOverMap R K.f).map δ =
          (restrictionToOverMap R K.f).map γV := by
        rw [show γ' = γV - δ from rfl, Functor.map_sub, sub_add_cancel]
      refine ⟨?_⟩
      simp only [Functor.map_zero, zero_add] at hsum
      change Homotopy ((restrictionToOverMap R K.f).map γ' +
        (restrictionToOverMap R K.f).map δ) 0 at hsum
      rw [heq] at hsum
      exact hsum
    choose S hS using hstep
    refine ⟨T.bind S, ?_⟩
    intro I
    obtain ⟨h⟩ := hS I.fromMiddle I.toMiddle
    have heq : (restrictionToOverMap R I.toMiddleHom).map
        ((restrictionToOverMap R I.fromMiddleHom).map γ) =
        (restrictionToOverMap R I.f).map γ := by
      ext i : 1
      change (overMap R I.toMiddleHom).map ((overMap R I.fromMiddleHom).map (γ.f i)) =
        (overMap R I.f).map (γ.f i)
      rw [overMap_comp_on_restrictions, I.middle_spec]
    change Homotopy ((restrictionToOverMap R I.toMiddleHom).map
      ((restrictionToOverMap R I.fromMiddleHom).map γ)) 0 at h
    rw [heq] at h
    exact ⟨h⟩

namespace IsStrictlyPerfect.NullHomotopy

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance actualModuleSheafify : HasSheafify J AddCommGrpCat.{w} :=
  PullbackExactness.hasSheafify_of_weak J

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded strictly perfect sources are locally null-homotopic against a target exact in
every degree at or above the specified lower bound. -/
theorem at_of_exactAt_ge
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ} (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE_ge : E.IsStrictlyGE a) (α : E ⟶ F)
    (hF : ∀ i : ℤ, a ≤ i → F.ExactAt i) (U : C) :
    IsLocallyNullHomotopicAt α U := by
  obtain ⟨⟨⟨a', ha'⟩, b, hb⟩, hterms⟩ := hE
  let n := (b - a + 1).toNat
  have hlo : ∀ i : ℤ, i < a → IsZero (E.X i) :=
    fun i hi ↦ (E.isStrictlyGE_iff a).mp hE_ge i hi
  let H := overFunctor R U
  letI : H.Additive :=
    inferInstanceAs (SheafOfModules.pushforward.{w}
      (F := Over.forget U) (𝟙 (R.over U))).Additive
  letI := hb
  have hhigh : ∀ i : ℤ, a + (n : ℤ) ≤ i →
      ((restrictionToOver R U).map α).f i = 0 := by
    intro i hi
    apply (H.map_isZero (E.isZero_of_isStrictlyLE b i (by dsimp [n] at *; omega))).eq_of_src
  obtain ⟨T, hT⟩ := locallyNullHomotopicOver_of_finite_interval a hlo hterms hF n U
    ((restrictionToOver R U).map α) hhigh
  refine ⟨T, ?_⟩
  intro I
  change Nonempty (Homotopy ((restrictionToOver R I.Y).map α) 0)
  simpa only [restrictionToOverMap_map_restrictionToOver] using hT I

/-- A strictly perfect source maps locally null-homotopically into an acyclic target, in
its original coefficient universe. -/
@[stacks 08FP "(1), actual module sheaves"]
theorem at_of_acyclic
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : IsStrictlyPerfect E) (α : E ⟶ F) (hF : F.Acyclic) (U : C) :
    IsLocallyNullHomotopicAt α U := by
  obtain ⟨⟨⟨a, ha⟩, hb⟩, ht⟩ := hE
  exact at_of_exactAt_ge a ⟨⟨⟨a, ha⟩, hb⟩, ht⟩ ha α (fun i _ ↦ hF i) U

/-- The bounded-below local null-homotopy criterion phrased in terms of homology vanishing. -/
@[stacks 08FP "(2), actual module sheaves"]
theorem at_of_isStrictlyGE
    {E F : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE_ge : E.IsStrictlyGE a) (α : E ⟶ F)
    (hF : ∀ i : ℤ, a ≤ i → IsZero (F.homology i)) (U : C) :
    IsLocallyNullHomotopicAt α U :=
  at_of_exactAt_ge a hE hE_ge α
    (fun i hi ↦ (F.exactAt_iff_isZero_homology i).mpr (hF i hi)) U

end IsStrictlyPerfect.NullHomotopy


namespace IsStrictlyPerfect.Lift

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

-- The given weak reflector is left exact by its locally bijective units. This supplies
-- the standard abelian category at the same coefficient universe, including on large sites.
local instance actualModuleSheafify : HasSheafify J AddCommGrpCat.{w} :=
  PullbackExactness.hasSheafify_of_weak J

/-- The homology of a mapping cone vanishes in degree `i` when the map is epic in degree `i`
and monic in degree `i + 1`. This is the two adjacent exactness steps in the homotopy-category
triangle's long exact homology sequence. -/
theorem isZero_homology_mappingCone_of_epi_of_mono
    {F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ} (f : G ⟶ F) (i : ℤ)
    [Epi (HomologicalComplex.homologyMap f i)]
    [Mono (HomologicalComplex.homologyMap f (i + 1))] :
    IsZero ((_root_.CochainComplex.mappingCone f).homology i) := by
  let A := SheafOfModules.{w} R
  let q := HomotopyCategory.quotient A (up ℤ)
  let H := HomotopyCategory.homologyFunctor A (up ℤ) 0
  let T := _root_.CochainComplex.mappingCone.triangleh f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have he (j : ℤ) : (H.shift j).map (q.map f) =
      (HomotopyCategory.homologyFunctorFactors A (up ℤ) j).hom.app G ≫
        HomologicalComplex.homologyMap f j ≫
          (HomotopyCategory.homologyFunctorFactors A (up ℤ) j).inv.app F := by
    let e := HomotopyCategory.homologyFunctorFactors A (up ℤ) j
    change (q ⋙ HomotopyCategory.homologyFunctor A (up ℤ) j).map f =
      e.hom.app G ≫ (HomologicalComplex.homologyFunctor A (up ℤ) j).map f ≫ e.inv.app F
    calc
      _ = ((q ⋙ HomotopyCategory.homologyFunctor A (up ℤ) j).map f ≫
          e.hom.app F) ≫ e.inv.app F := by
        rw [Category.assoc, e.hom_inv_id_app, Category.comp_id]
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun t ↦ t ≫ e.inv.app F) (e.hom.naturality f)
  haveI : Epi ((H.shift i).map T.mor₁) := by
    change Epi ((H.shift i).map (q.map f))
    rw [he i]
    let e := HomotopyCategory.homologyFunctorFactors A (up ℤ) i
    change Epi (e.hom.app G ≫ HomologicalComplex.homologyMap f i ≫ e.inv.app F)
    have hG : Epi (e.hom.app G) :=
      (show SplitEpi (e.hom.app G) from
        { section_ := e.inv.app G, id := e.inv_hom_id_app G }).epi
    have hF : Epi (e.inv.app F) :=
      (show SplitEpi (e.inv.app F) from
        { section_ := e.hom.app F, id := e.hom_inv_id_app F }).epi
    exact CategoryTheory.epi_comp' hG
      (CategoryTheory.epi_comp' (inferInstance : Epi (HomologicalComplex.homologyMap f i)) hF)
  haveI : Mono ((H.shift (i + 1)).map T.mor₁) := by
    change Mono ((H.shift (i + 1)).map (q.map f))
    rw [he (i + 1)]
    let e := HomotopyCategory.homologyFunctorFactors A (up ℤ) (i + 1)
    change Mono (e.hom.app G ≫ HomologicalComplex.homologyMap f (i + 1) ≫ e.inv.app F)
    have hG : Mono (e.hom.app G) :=
      (show SplitMono (e.hom.app G) from
        { retraction := e.inv.app G, id := e.hom_inv_id_app G }).mono
    have hF : Mono (e.inv.app F) :=
      (show SplitMono (e.inv.app F) from
        { retraction := e.hom.app F, id := e.inv_hom_id_app F }).mono
    exact CategoryTheory.mono_comp' hG
      (CategoryTheory.mono_comp'
        (inferInstance : Mono (HomologicalComplex.homologyMap f (i + 1))) hF)
  have hz : IsZero ((H.shift i).obj T.obj₃) :=
    (H.homologySequence_exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros
      ((H.homologySequence_epi_shift_map_mor₁_iff T hT i).mp inferInstance)
      ((H.homologySequence_mono_shift_map_mor₁_iff T hT i (i + 1) rfl).mp inferInstance)
  exact hz.of_iso
    ((HomotopyCategory.homologyFunctorFactors A (up ℤ) i).app
      (_root_.CochainComplex.mappingCone f)).symm

/-- A bounded-below strictly perfect source lifts locally through a homology isomorphism
above the bound and an epimorphism at the bound, in the original coefficient universe. -/
@[stacks 08FQ "actual module sheaves"]
theorem at_of_isStrictlyGE
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ} (a : ℤ)
    (hE : IsStrictlyPerfect E) (hE_ge : E.IsStrictlyGE a)
    (α : E ⟶ F) (f : G ⟶ F)
    (hf_iso : ∀ j : ℤ, a < j → IsIso (HomologicalComplex.homologyMap f j))
    (hf_epi : Epi (HomologicalComplex.homologyMap f a)) (U : C) :
    IsLocallyLiftableAt α f U := by
  apply (isLocallyLiftableAt_iff_locallyNullHomotopicConeAt α f U).mpr
  apply NullHomotopy.at_of_isStrictlyGE a hE hE_ge
  intro i hi
  haveI : Epi (HomologicalComplex.homologyMap f i) := by
    by_cases hia : i = a
    · subst i
      exact hf_epi
    · letI := hf_iso i (by omega)
      infer_instance
  letI := hf_iso (i + 1) (by omega)
  exact isZero_homology_mappingCone_of_epi_of_mono f i

/-- In particular every chain map from a strictly perfect source lifts locally, up to
homotopy, through any specified quasi-isomorphism. -/
theorem at_of_quasiIso
    {E F G : _root_.CochainComplex (SheafOfModules.{w} R) ℤ}
    (hE : IsStrictlyPerfect E) (α : E ⟶ F) (f : G ⟶ F) [QuasiIso f] (U : C) :
    IsLocallyLiftableAt α f U := by
  obtain ⟨⟨⟨a, ha⟩, hb⟩, ht⟩ := hE
  apply at_of_isStrictlyGE a ⟨⟨⟨a, ha⟩, hb⟩, ht⟩ ha α f
  · intro j _
    infer_instance
  · infer_instance

end IsStrictlyPerfect.Lift

end SheafOfModules.CochainComplex
