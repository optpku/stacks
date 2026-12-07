module

public import ReasLib.CategoryTheory.Filtration.Complete
public import ReasLib.CategoryTheory.Filtration.Complex.Cohomology
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Complex.InfinityPage
public import ReasLib.CategoryTheory.Filtration.Complex.Representatives
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.LimitStages
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FromPage
public import ReasLib.CategoryTheory.Filtration.Morphism.LimitRepresentatives
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Homology.Refinements

/-!
# Convergence of Spectral Sequences of Filtered Complexes

@stack 012U
@stack 012W

Convergence is first defined relative to explicit eventual cycle and boundary representatives
`Z_∞`, `B_∞` of the filtered complex (Stacks 012Q).  Weak convergence (Stacks 012U) asks that the
identification of `gr^p H^n` as a subquotient of `E_∞^{p,n-p}` be an equality; following
Stacks 012V this is expressed by equality of the eventual and intrinsic representatives, not by
an abstract isomorphism of objects.  This reusable core does not require every subobject lattice
in the ambient category to be complete.  The unqualified predicates record the existence of the
eventual representatives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace FilteredComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Cohomology.Convergence

/-- Explicit eventual boundary and cycle representatives of a filtered complex in every degree.
In degree `n`, the boundary representatives are those of the incoming differential
`K^{n-1} → K^n` and the cycle representatives are those of the outgoing differential
`K^n → K^{n+1}`; both are subobjects of `K^n`.  These are the objects `B_∞` and `Z_∞` whose
existence is assumed in Stacks 012Q.  By `DecreasingFilteredObject.Hom.LimitRepresentatives.eq` such a
package is unique when it exists. -/
@[stacks 012Q "explicit eventual cycle and boundary representatives of a filtered complex"]
structure LimitRepresentatives (K : FilteredComplex C) where
  /-- The eventual boundary representatives of the differential entering degree `n`. -/
  boundary : ∀ n : ℤ, DecreasingFilteredObject.Hom.LimitRepresentatives (K.d (n - 1) n)
  /-- The eventual cycle representatives of the differential leaving degree `n`. -/
  cycle : ∀ n : ℤ, DecreasingFilteredObject.Hom.LimitRepresentatives (K.d n (n + 1))

/-- Relative to explicit eventual representatives `R`, weak convergence means that `E` is
associated to `K` and that the identification of `gr^p H^n(K)` with a subquotient of
`E_∞^{p,n-p}` from Stacks 012Q is an equality: the inclusions (012T) of eventual boundaries in
intrinsic boundaries and (012S) of intrinsic cycles in eventual cycles are equalities in every
degree `n` and filtration index `p`. -/
@[stacks 012U "weak convergence relative to explicit eventual representatives"]
def IsWeakAlong
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0)
    (R : LimitRepresentatives K) : Prop :=
  FilteredComplex.IsAssociated K E ∧
    ∀ n p : ℤ,
      (R.boundary n).boundary p = Cohomology.Representative.boundary K n p ∧
        Cohomology.Representative.cycle K n p = (R.cycle n).cycle p

namespace IsWeakAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

/-- Weak convergence along `R` includes the assertion that the spectral sequence is associated
to the filtered complex. -/
@[stacks 012U "associated spectral sequence from weak convergence"]
theorem isAssociated (h : IsWeakAlong K E R) : FilteredComplex.IsAssociated K E :=
  h.1

/-- Weak convergence along `R` makes the eventual boundary representative equal to the
intrinsic boundary representative. -/
@[stacks 012V "eventual boundary equality from weak convergence"]
theorem boundary_eq (h : IsWeakAlong K E R) (n p : ℤ) :
    (R.boundary n).boundary p = Cohomology.Representative.boundary K n p :=
  (h.2 n p).1

/-- Weak convergence along `R` makes the intrinsic cycle representative equal to the eventual
cycle representative. -/
@[stacks 012V "eventual cycle equality from weak convergence"]
theorem cycle_eq (h : IsWeakAlong K E R) (n p : ℤ) :
    Cohomology.Representative.cycle K n p = (R.cycle n).cycle p :=
  (h.2 n p).2

/-- Assemble weak convergence along `R` from association and the boundary and cycle
equalities. -/
@[stacks 012V "weak convergence from representative equalities"]
theorem of_equalities (hAssoc : FilteredComplex.IsAssociated K E)
    (hB : ∀ n p : ℤ,
      (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    (hZ : ∀ n p : ℤ,
      Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    IsWeakAlong K E R :=
  ⟨hAssoc, fun n p ↦ ⟨hB n p, hZ n p⟩⟩

/-- Under weak convergence, every graded piece of cohomology is isomorphic to the corresponding
infinity-page entry computed from any explicit limit stages of the spectral sequence. -/
@[stacks 012U "weak convergence graded-piece comparison"]
theorem isIsomorphic (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    IsIsomorphic ((K.inducedCohomologyFiltration n).gradedPiece p)
      (L.infinityPage (p, n - p)) := sorry

end IsWeakAlong

/-- A spectral sequence weakly converges to filtered-complex cohomology when it is associated to
the filtered complex, the eventual representatives `Z_∞` and `B_∞` exist in every degree, and
they agree with the intrinsic cycle and boundary representatives. -/
@[stacks 012U "weak convergence to filtered-complex cohomology"]
def IsWeak
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0) : Prop :=
  ∃ R : LimitRepresentatives K, IsWeakAlong K E R

namespace IsWeak

/-- Weak convergence relative to specified eventual representatives supplies the unqualified existence
predicate. -/
theorem of_along
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K}
    (hR : IsWeakAlong K E R) : IsWeak K E :=
  ⟨R, hR⟩

/-- Weak convergence supplies explicit eventual representatives along which the representative equalities
hold. -/
theorem exists_along
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (h : IsWeak K E) :
    ∃ R : LimitRepresentatives K, IsWeakAlong K E R :=
  h

/-- A weakly convergent spectral sequence is associated to the filtered complex. -/
@[stacks 012U "associated spectral sequence from weak convergence"]
theorem isAssociated
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (h : IsWeak K E) : FilteredComplex.IsAssociated K E := by
  obtain ⟨R, hR⟩ := h
  exact hR.isAssociated

end IsWeak

/-- Relative to explicit eventual representatives, abutment is weak convergence together with separated and
exhaustive cohomology filtrations. -/
@[stacks 012U "abutment relative to explicit eventual representatives"]
def AbutsAlong
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0)
    (R : LimitRepresentatives K) : Prop :=
  IsWeakAlong K E R ∧
    Cohomology.Filtration.IsSeparatedExhaustive K

namespace AbutsAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

/-- Abutment along specified eventual representatives supplies weak convergence along those same representatives. -/
theorem isWeak (h : AbutsAlong K E R) : IsWeakAlong K E R :=
  h.1

/-- Abutment along specified eventual representatives supplies separatedness and exhaustiveness of the
induced cohomology filtrations. -/
theorem isSeparatedExhaustive (h : AbutsAlong K E R) :
    Cohomology.Filtration.IsSeparatedExhaustive K :=
  h.2

/-- Assemble abutment along specified eventual representatives from weak convergence along those representatives and
the intrinsic filtration condition. -/
theorem of_isWeak
    (hweak : IsWeakAlong K E R)
    (hfiltration : Cohomology.Filtration.IsSeparatedExhaustive K) :
    AbutsAlong K E R :=
  ⟨hweak, hfiltration⟩

end AbutsAlong

/-- A spectral sequence abuts to cohomology when it weakly converges and the induced cohomology
filtrations are separated and exhaustive.  The existential choice of eventual representatives is owned once
by `IsWeak`; the filtration condition is independent of that choice. -/
@[stacks 012U "abutment to filtered-complex cohomology"]
def Abuts
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0) : Prop :=
  IsWeak K E ∧ Cohomology.Filtration.IsSeparatedExhaustive K

namespace Abuts

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

/-- An abutment supplies weak convergence. -/
theorem isWeak (h : Abuts K E) : IsWeak K E :=
  h.1

/-- An abutment supplies separatedness and exhaustiveness of the induced cohomology
filtrations. -/
theorem isSeparatedExhaustive (h : Abuts K E) :
    Cohomology.Filtration.IsSeparatedExhaustive K :=
  h.2

/-- Assemble abutment from weak convergence and the intrinsic filtration condition. -/
theorem of_isWeak
    (hweak : IsWeak K E)
    (hfiltration : Cohomology.Filtration.IsSeparatedExhaustive K) :
    Abuts K E :=
  ⟨hweak, hfiltration⟩

/-- Abutment relative to specified eventual representatives supplies the unqualified abutment predicate. -/
theorem of_along
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K}
    (hR : AbutsAlong K E R) : Abuts K E :=
  ⟨IsWeak.of_along hR.1, hR.2⟩

/-- Abutment supplies explicit eventual representatives along which weak convergence holds. -/
@[stacks 012U "explicit eventual representatives from abutment"]
theorem exists_along
    (h : Abuts K E) :
    ∃ R : LimitRepresentatives K, AbutsAlong K E R := by
  obtain ⟨R, hR⟩ := h.1
  exact ⟨R, hR, h.2⟩

end Abuts

/-- Relative to explicit eventual representatives, convergence consists of regularity, abutment, and
completeness of the induced cohomology filtrations. -/
@[stacks 012U "convergence relative to explicit eventual representatives"]
def ConvergesAlong
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0)
    (R : LimitRepresentatives K) : Prop :=
  E.IsRegular ∧ AbutsAlong K E R ∧ Cohomology.Filtration.IsComplete K

namespace ConvergesAlong

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
  {R : LimitRepresentatives K}

/-- Convergence along specified eventual representatives supplies regularity of the spectral sequence. -/
theorem isRegular (h : ConvergesAlong K E R) : E.IsRegular :=
  h.1

/-- Convergence along specified eventual representatives supplies abutment along those same representatives. -/
theorem abuts (h : ConvergesAlong K E R) : AbutsAlong K E R :=
  h.2.1

/-- Convergence along specified eventual representatives supplies completeness of the induced cohomology
filtrations. -/
theorem isComplete (h : ConvergesAlong K E R) :
    Cohomology.Filtration.IsComplete K :=
  h.2.2

/-- Assemble convergence along specified eventual representatives from regularity, abutment along those
representatives, and completeness. -/
theorem of_abuts
    (hregular : E.IsRegular) (habuts : AbutsAlong K E R)
    (hcomplete : Cohomology.Filtration.IsComplete K) :
    ConvergesAlong K E R :=
  ⟨hregular, habuts, hcomplete⟩

end ConvergesAlong

/-- A spectral sequence converges to filtered-complex cohomology when it is regular, abuts, and
the induced cohomology filtrations are complete.  Only the weak-convergence component of
`Abuts` retains an existential choice of eventual representatives. -/
@[stacks 012U]
def Converges
    (K : FilteredComplex C) (E : CohomologicalSpectralSequence C 0) : Prop :=
  E.IsRegular ∧ Abuts K E ∧ Cohomology.Filtration.IsComplete K

namespace Converges

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

/-- Convergence supplies regularity of the spectral sequence. -/
theorem isRegular (h : Converges K E) : E.IsRegular :=
  h.1

/-- Convergence supplies abutment to filtered-complex cohomology. -/
theorem abuts (h : Converges K E) : Abuts K E :=
  h.2.1

/-- Convergence supplies completeness of the induced cohomology filtrations. -/
theorem isComplete (h : Converges K E) : Cohomology.Filtration.IsComplete K :=
  h.2.2

/-- Assemble convergence from regularity, abutment, and completeness. -/
theorem of_abuts
    (hregular : E.IsRegular) (habuts : Abuts K E)
    (hcomplete : Cohomology.Filtration.IsComplete K) :
    Converges K E :=
  ⟨hregular, habuts, hcomplete⟩

/-- Convergence relative to specified eventual representatives supplies the unqualified convergence predicate. -/
theorem of_along
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K}
    (hR : ConvergesAlong K E R) : Converges K E :=
  ⟨hR.1, Abuts.of_along hR.2.1, hR.2.2⟩

/-- Convergence supplies explicit eventual representatives along which all its convergence conditions hold. -/
@[stacks 012U "explicit eventual representatives from convergence"]
theorem exists_along
    (h : Converges K E) :
    ∃ R : LimitRepresentatives K, ConvergesAlong K E R := by
  obtain ⟨R, hR⟩ := h.abuts.exists_along
  exact ⟨R, h.1, hR, h.2.2⟩

end Converges

/-! ## Comparisons on the specified ambient representatives

These quotients live in `Kⁿ`, as in the last displayed formula in the proof of Stacks 012Q.
They are kept separate from the infinity page formed inside `E₁`; identifying those two
constructions also requires the association's successor-page coherence.
-/

namespace StableQuotient

/-- Actual cycles in the `p`-th filtration stage, before adjoining `Fᵖ⁺¹ Kⁿ`. -/
abbrev strictCycles (K : FilteredComplex C) (n p : ℤ) : Subobject (K.X n).obj :=
  kernelSubobject (K.d n (n + 1)).hom ⊓ (K.X n).filtration.stage p

/-- The stable quotient of the explicitly supplied ambient representatives. -/
abbrev obj {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ) : C :=
  Subobject.intersectionQuotient ((R.boundary n).boundary p) ((R.cycle n).cycle p)

/-- The specified projection from the eventual cycle representative. -/
abbrev π {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ) :
    ((R.cycle n).cycle p : C) ⟶ obj R n p :=
  cokernel.π (Subobject.ofLE _ _ _root_.inf_le_right)

/-- A kernel is contained in the inverse image of any subobject. -/
theorem kernel_le_pullback {X Y : C} (f : X ⟶ Y) (P : Subobject Y) :
    kernelSubobject f ≤ (Subobject.pullback f).obj P := by
  apply Subobject.le_of_factors
  apply pullback_factors
  rw [kernelSubobject_arrow_comp]
  exact Subobject.factors_zero

/-- Intrinsic strict cycles lie in every finite strict-cycle representative. -/
theorem strictCycles_le_page (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    strictCycles K n p ≤ Page.Representative.strictCycle K r n p := by
  exact le_inf _root_.inf_le_right
    (_root_.inf_le_left.trans (kernel_le_pullback _ _))

/-- Intrinsic strict cycles lie in the specified eventual cycle representative. -/
theorem strictCycles_le_limit {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ) :
    strictCycles K n p ≤ (R.cycle n).cycle p := by
  apply (R.cycle n).cycle_isGLB p |>.2
  rintro _ ⟨r, rfl⟩
  exact (strictCycles_le_page K r n p).trans _root_.le_sup_left

/-- The next filtration stage lies in every finite boundary representative, hence in the
eventual boundary representative. -/
theorem nextStage_le_boundary {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ) :
    (K.X n).filtration.stage (p + 1) ≤ (R.boundary n).boundary p := by
  exact (_root_.le_sup_right : (K.X n).filtration.stage (p + 1) ≤
    Page.Representative.boundary K 0 n p).trans
      ((R.boundary n).boundary_isLUB p |>.1 (Set.mem_range_self 0))

/-- The cycle inclusion of the actual stage complex, regarded as a map into `Kⁿ`. -/
def stageCycleι (K : FilteredComplex C) (n p : ℤ) :
    (K.stage p).cycles n ⟶ (K.X n).obj :=
  (K.stage p).iCycles n ≫ (K.stageInclusion p).f n

@[reassoc]
theorem stageCycleι_d (K : FilteredComplex C) (n p : ℤ) :
    stageCycleι K n p ≫ (K.d n (n + 1)).hom = 0 := by
  change ((K.stage p).iCycles n ≫ (K.stageInclusion p).f n) ≫
    K.underlying.d n (n + 1) = 0
  rw [Category.assoc, (K.stageInclusion p).comm,
    ← Category.assoc, HomologicalComplex.iCycles_d, zero_comp]

/-- The cycle inclusion factors through the intersection defining strict intrinsic cycles.
Both factors are supplied by the kernel and the filtration-stage inclusion. -/
theorem stageCycleι_factors (K : FilteredComplex C) (n p : ℤ) :
    (strictCycles K n p).Factors (stageCycleι K n p) := by
  apply (Subobject.inf_factors _).mpr
  constructor
  · exact kernelSubobject_factors _ _ (stageCycleι_d K n p)
  · exact (Subobject.factors_iff _ _).mpr ⟨(K.stage p).iCycles n, rfl⟩

/-- The canonical map from stage-complex cycles to intrinsic strict cycles. Its factorization
certificate is proved, rather than selected from an admitted existence assertion. -/
def stageCyclesToStrict (K : FilteredComplex C) (n p : ℤ) :
    (K.stage p).cycles n ⟶ (strictCycles K n p : C) :=
  (strictCycles K n p).factorThru (stageCycleι K n p) (stageCycleι_factors K n p)

@[reassoc (attr := simp)]
theorem stageCyclesToStrict_arrow (K : FilteredComplex C) (n p : ℤ) :
    stageCyclesToStrict K n p ≫ (strictCycles K n p).arrow = stageCycleι K n p :=
  Subobject.factorThru_arrow _ _ _

/-- The inclusion of strict intrinsic cycles into the actual stage complex. -/
def strictToStage (K : FilteredComplex C) (n p : ℤ) :
    (strictCycles K n p : C) ⟶ (K.stage p).X n :=
  Subobject.ofLE _ _ _root_.inf_le_right

@[reassoc]
theorem strictToStage_d (K : FilteredComplex C) (n p : ℤ) :
    strictToStage K n p ≫ (K.stage p).d n (n + 1) = 0 := by
  apply (cancel_mono ((K.X (n + 1)).filtration.stage p).arrow).1
  change (Subobject.ofLE _ _ _root_.inf_le_right ≫
    (K.d n (n + 1)).stageMap p) ≫ _ = 0 ≫ _
  rw [Category.assoc, DecreasingFilteredObject.Hom.stageMap_arrow,
    ← Category.assoc, Subobject.ofLE_arrow, zero_comp]
  rw [← Subobject.ofLE_arrow (_root_.inf_le_left : strictCycles K n p ≤
      kernelSubobject (K.d n (n + 1)).hom),
    Category.assoc, kernelSubobject_arrow_comp, comp_zero]

/-- The reverse identification uses the kernel universal property of stage-complex cycles. -/
def strictToStageCycles (K : FilteredComplex C) (n p : ℤ) :
    (strictCycles K n p : C) ⟶ (K.stage p).cycles n :=
  (K.stage p).liftCycles (strictToStage K n p) (n + 1)
    (CochainComplex.next ℤ n) (strictToStage_d K n p)

@[reassoc (attr := simp)]
theorem strictToStageCycles_stageCycleι (K : FilteredComplex C) (n p : ℤ) :
    strictToStageCycles K n p ≫ stageCycleι K n p = (strictCycles K n p).arrow := by
  simp only [strictToStageCycles, stageCycleι, ← Category.assoc,
    HomologicalComplex.liftCycles_i]
  exact Subobject.ofLE_arrow _

theorem stageCyclesToStrict_comp (K : FilteredComplex C) (n p : ℤ) :
    stageCyclesToStrict K n p ≫ strictToStageCycles K n p = 𝟙 _ := by
  apply (cancel_mono ((K.stage p).iCycles n)).1
  apply (cancel_mono ((K.X n).filtration.stage p).arrow).1
  change (_ ≫ _) ≫ (K.stageInclusion p).f n = _
  simp only [Category.id_comp, Category.assoc]
  change stageCyclesToStrict K n p ≫ (strictToStageCycles K n p ≫ stageCycleι K n p) = _
  rw [strictToStageCycles_stageCycleι, stageCyclesToStrict_arrow]
  rfl

theorem strictToStageCycles_comp (K : FilteredComplex C) (n p : ℤ) :
    strictToStageCycles K n p ≫ stageCyclesToStrict K n p = 𝟙 _ := by
  apply (cancel_mono (strictCycles K n p).arrow).1
  simp only [Category.assoc, stageCyclesToStrict_arrow,
    strictToStageCycles_stageCycleι, Category.id_comp]

/-- The stage cycles and the strict intrinsic representatives are identified by explicit
inverse kernel maps. -/
def stageCyclesIsoStrict (K : FilteredComplex C) (n p : ℤ) :
    (K.stage p).cycles n ≅ (strictCycles K n p : C) where
  hom := stageCyclesToStrict K n p
  inv := strictToStageCycles K n p
  hom_inv_id := stageCyclesToStrict_comp K n p
  inv_hom_id := strictToStageCycles_comp K n p

/-- The fixed class of a stage cycle in the eventual representative quotient. -/
def cyclesToQuotient {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ) :
    (K.stage p).cycles n ⟶ obj R n p :=
  stageCyclesToStrict K n p ≫
    Subobject.ofLE _ _ (strictCycles_le_limit R n p) ≫ π R n p

/-- The fixed projection of stage cycles to the actual induced graded cohomology piece. -/
def cyclesToGraded (K : FilteredComplex C) (n p : ℤ) :
    (K.stage p).cycles n ⟶ (K.inducedCohomologyFiltration n).gradedPiece p :=
  (K.stage p).homologyπ n ≫ factorThruImageSubobject (K.cohomologyMap p n) ≫
    cokernel.π ((K.inducedCohomologyFiltration n).succInclusion p)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed source representatives cover the induced graded cohomology piece. Every
factor is a genuine homology, image, or cokernel projection from mathlib. -/
theorem cyclesToGraded_epi (K : FilteredComplex C) (n p : ℤ) :
    Epi (cyclesToGraded K n p) := by
  unfold cyclesToGraded
  infer_instance

/-- If a summand is killed in an intersection quotient, the other summand covers that
quotient. This proof uses cancellation on the sum and the actual cokernel projection. -/
theorem summandToQuotient_epi {X : C} (P N B : Subobject X) (hN : N ≤ B) :
    Epi (Subobject.ofLE P (P ⊔ N) _root_.le_sup_left ≫
      cokernel.π (Subobject.ofLE (B ⊓ (P ⊔ N)) (P ⊔ N) _root_.inf_le_right)) := by
  apply Preadditive.epi_of_cancel_zero
  intro T f hf
  apply (cancel_epi (cokernel.π
    (Subobject.ofLE (B ⊓ (P ⊔ N)) (P ⊔ N) _root_.inf_le_right))).1
  rw [comp_zero]
  apply Page.Representative.sup_cancel_zero P N
  · exact (Category.assoc _ _ _).symm.trans hf
  · have hI : N ≤ B ⊓ (P ⊔ N) := le_inf hN _root_.le_sup_right
    rw [← Category.assoc, ← Subobject.ofLE_comp_ofLE N (B ⊓ (P ⊔ N))
      (P ⊔ N) hI _root_.inf_le_right]
    simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

/-- Equality of intrinsic and eventual cycles makes the prescribed cycle projection epi.
In particular no admitted surjectivity assertion is used to construct the inverse comparison. -/
theorem cyclesToQuotient_epi {K : FilteredComplex C} (R : LimitRepresentatives K)
    (n p : ℤ) (hZ : Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    Epi (cyclesToQuotient R n p) := by
  have he : Epi (Subobject.ofLE (strictCycles K n p) ((R.cycle n).cycle p)
      (strictCycles_le_limit R n p) ≫ π R n p) := by
    change Epi (Subobject.ofLE _ _ _ ≫ cokernel.π (Subobject.ofLE _ _ _root_.inf_le_right))
    have hP : strictCycles K n p ≤ (R.cycle n).cycle p := strictCycles_le_limit R n p
    have aux (Z : Subobject (K.X n).obj) (hP : strictCycles K n p ≤ Z)
        (hZ : strictCycles K n p ⊔ (K.X n).filtration.stage (p + 1) = Z) :
        Epi (Subobject.ofLE _ Z hP ≫ cokernel.π
          (Subobject.ofLE ((R.boundary n).boundary p ⊓ Z) Z _root_.inf_le_right)) := by
      subst Z
      exact summandToQuotient_epi _ _ _ (nextStage_le_boundary R n p)
    exact aux _ hP hZ
  letI : IsIso (stageCyclesToStrict K n p) := (stageCyclesIsoStrict K n p).isIso_hom
  haveI : Epi (stageCyclesToStrict K n p) := inferInstance
  letI := he
  change Epi (stageCyclesToStrict K n p ≫ _)
  exact epi_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- A stage cycle whose ambient representative is an intrinsic boundary has zero class in
the actual induced graded cohomology. This uses the image-defined filtration, rather than
replacing it by a formal quotient filtration. -/
theorem cyclesToGraded_eq_zero_of_boundary (K : FilteredComplex C) (n p : ℤ)
    {T : C} (x : T ⟶ (K.stage p).cycles n)
    (hx : (Cohomology.Representative.boundary K n p).Factors (x ≫ stageCycleι K n p)) :
    x ≫ cyclesToGraded K n p = 0 := by
  let I := imageSubobject (K.d (n - 1) n).hom ⊓ (K.X n).filtration.stage p
  let N := (K.X n).filtration.stage (p + 1)
  let B := I ⊔ N
  let z : T ⟶ (B : C) := B.factorThru (x ≫ stageCycleι K n p) hx
  obtain ⟨A, π, hπ, a, b, hab⟩ := Page.Representative.sup_refinement I N z
  have hraw : π ≫ x ≫ stageCycleι K n p = a ≫ I.arrow + b ≫ N.arrow := by
    simpa only [B, z, Category.assoc, Subobject.factorThru_arrow,
      Preadditive.add_comp, Subobject.ofLE_arrow] using congrArg (fun t ↦ t ≫ B.arrow) hab
  obtain ⟨A', σ, hσ, w, hw⟩ := surjective_up_to_refinements_of_epi
    (factorThruImageSubobject (K.d (n - 1) n).hom)
    (a ≫ Subobject.ofLE I (imageSubobject (K.d (n - 1) n).hom) _root_.inf_le_left)
  have hwD : σ ≫ a ≫ I.arrow = w ≫ (K.d (n - 1) n).hom := by
    simpa only [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp] using
      congrArg (fun t ↦ t ≫ (imageSubobject (K.d (n - 1) n).hom).arrow) hw
  have hraw' : (σ ≫ π) ≫ x ≫ stageCycleι K n p =
      w ≫ (K.d (n - 1) n).hom + (σ ≫ b) ≫ N.arrow := by
    have hr := congrArg (fun t ↦ σ ≫ t) hraw
    simpa only [Category.assoc, Preadditive.comp_add, hwD] using hr
  have hdd : (K.d (n - 1) n).hom ≫ (K.d n (n + 1)).hom = 0 :=
    K.underlying.d_comp_d (n - 1) n (n + 1)
  have hd : (σ ≫ b) ≫ (K.stage (p + 1)).d n (n + 1) = 0 := by
    apply (cancel_mono ((K.X (n + 1)).filtration.stage (p + 1)).arrow).1
    change ((σ ≫ b) ≫ (K.d n (n + 1)).stageMap (p + 1)) ≫ _ = 0 ≫ _
    rw [Category.assoc, DecreasingFilteredObject.Hom.stageMap_arrow, zero_comp]
    have hr := congrArg (fun t ↦ t ≫ (K.d n (n + 1)).hom) hraw'
    simpa only [Preadditive.add_comp, Category.assoc, stageCycleι_d,
      hdd, comp_zero, zero_add] using hr.symm
  let y := (K.stage (p + 1)).liftCycles (σ ≫ b) (n + 1) (CochainComplex.next ℤ n) hd
  have hy : y ≫ stageCycleι K n (p + 1) = (σ ≫ b) ≫ N.arrow := by
    simp only [y, stageCycleι, ← Category.assoc, HomologicalComplex.liftCycles_i]
    rfl
  have hcyc : (σ ≫ π) ≫ x ≫ HomologicalComplex.cyclesMap (K.stageInclusion p) n =
      w ≫ K.underlying.toCycles (n - 1) n +
        y ≫ HomologicalComplex.cyclesMap (K.stageInclusion (p + 1)) n := by
    apply (cancel_mono (K.underlying.iCycles n)).1
    simp only [Preadditive.add_comp, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i]
    rw [show K.underlying.d (n - 1) n = (K.d (n - 1) n).hom from rfl]
    simpa only [stageCycleι, Category.assoc] using
      hraw'.trans (congrArg (fun t ↦ w ≫ (K.d (n - 1) n).hom + t) hy.symm)
  have hH : (σ ≫ π) ≫ x ≫ HomologicalComplex.cyclesMap (K.stageInclusion p) n ≫
      K.underlying.homologyπ n =
        y ≫ HomologicalComplex.cyclesMap (K.stageInclusion (p + 1)) n ≫
          K.underlying.homologyπ n := by
    simpa only [Preadditive.add_comp, Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ, comp_zero, zero_add] using
      congrArg (fun t ↦ t ≫ K.underlying.homologyπ n) hcyc
  let c := HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles K n p
  let c' := HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles K n (p + 1)
  have he : (σ ≫ π) ≫ x ≫ c = y ≫ c' ≫ (K.inducedCohomologyFiltration n).succInclusion p := by
    apply (cancel_mono ((K.inducedCohomologyFiltration n).stage p).arrow).1
    simpa only [c, c', Category.assoc, DecreasingFiltration.succInclusion_arrow,
      HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles_arrow] using hH
  have hz : ((σ ≫ π) ≫ x ≫ c) ≫
      cokernel.π ((K.inducedCohomologyFiltration n).succInclusion p) = 0 := by
    rw [he]
    simp only [Category.assoc, cokernel.condition, comp_zero]
  apply (cancel_epi (σ ≫ π)).1
  rw [comp_zero]
  simpa only [cyclesToGraded, c,
    HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles, Category.assoc] using hz

set_option backward.isDefEq.respectTransparency false in
/-- A specified eventual boundary has zero class under the fixed quotient projection. -/
theorem cyclesToQuotient_eq_zero_of_boundary {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ) {T : C}
    (x : T ⟶ (K.stage p).cycles n)
    (hx : ((R.boundary n).boundary p).Factors (x ≫ stageCycleι K n p)) :
    x ≫ cyclesToQuotient R n p = 0 := by
  let B := (R.boundary n).boundary p
  let Z := (R.cycle n).cycle p
  let f := x ≫ stageCyclesToStrict K n p ≫
    Subobject.ofLE _ _ (strictCycles_le_limit R n p)
  have hB : B.Factors (f ≫ Z.arrow) := by
    simpa only [f, B, Z, Category.assoc, Subobject.ofLE_arrow, stageCyclesToStrict_arrow] using hx
  have hI := (Subobject.inf_factors (f ≫ Z.arrow)).mpr
    ⟨hB, (Subobject.factors_iff _ _).mpr ⟨f, rfl⟩⟩
  let g := (B ⊓ Z).factorThru (f ≫ Z.arrow) hI
  have hg : g ≫ Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right = f := by
    apply (cancel_mono Z.arrow).1
    simp only [g, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
  have hz : f ≫ cokernel.π (Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right) = 0 := by
    rw [← hg, Category.assoc, cokernel.condition, comp_zero]
  simpa only [f, cyclesToQuotient, π, B, Z, Category.assoc] using hz

set_option backward.isDefEq.respectTransparency false in
/-- The actual graded-cohomology relations kill the prescribed eventual quotient class.
Refinements are eliminated in this proposition; none are selected as comparison data. -/
theorem cyclesToQuotient_eq_zero_of_graded_of_boundary_eq
    {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    {T : C} (x : T ⟶ (K.stage p).cycles n) (hx : x ≫ cyclesToGraded K n p = 0) :
    x ≫ cyclesToQuotient R n p = 0 := by
  let F := K.inducedCohomologyFiltration n
  let c := HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles K n p
  let c' := HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles K n (p + 1)
  have hxc : (x ≫ c) ≫ cokernel.π (F.succInclusion p) = 0 := by
    simpa only [cyclesToGraded, c,
      HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles, Category.assoc] using hx
  let y0 := Abelian.monoLift (F.succInclusion p) (x ≫ c) hxc
  have hy0 : y0 ≫ F.succInclusion p = x ≫ c := Abelian.monoLift_comp _ _ _
  haveI : Epi c' := by
    dsimp only [c', HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles]
    infer_instance
  obtain ⟨A, π, hπ, z, hz⟩ := surjective_up_to_refinements_of_epi c' y0
  have he : π ≫ x ≫ c = z ≫ c' ≫ F.succInclusion p := by
    calc
      π ≫ x ≫ c = π ≫ (x ≫ c) := rfl
      _ = π ≫ (y0 ≫ F.succInclusion p) := by rw [hy0]
      _ = (π ≫ y0) ≫ F.succInclusion p := (Category.assoc _ _ _).symm
      _ = z ≫ c' ≫ F.succInclusion p := by rw [hz, Category.assoc]
  have hH : (π ≫ x ≫ HomologicalComplex.cyclesMap (K.stageInclusion p) n) ≫
      K.underlying.homologyπ n =
        (z ≫ HomologicalComplex.cyclesMap (K.stageInclusion (p + 1)) n) ≫
          K.underlying.homologyπ n := by
    have hr := congrArg (fun t ↦ t ≫ (F.stage p).arrow) he
    simpa only [c, c', F, Category.assoc, DecreasingFiltration.succInclusion_arrow,
      HomologicalComplex.Filtered.Homology.Filtration.fromStageCycles_arrow] using hr
  obtain ⟨A', σ, hσ, w, hw⟩ :=
    (K.underlying.comp_homologyπ_eq_iff_up_to_refinements (n - 1) n
      (CochainComplex.prev ℤ n)
      (π ≫ x ≫ HomologicalComplex.cyclesMap (K.stageInclusion p) n)
      (z ≫ HomologicalComplex.cyclesMap (K.stageInclusion (p + 1)) n)).mp hH
  have hraw : (σ ≫ π) ≫ x ≫ stageCycleι K n p =
      (σ ≫ z) ≫ stageCycleι K n (p + 1) + w ≫ (K.d (n - 1) n).hom := by
    have hr := congrArg (fun t ↦ t ≫ K.underlying.iCycles n) hw
    simp only [Preadditive.add_comp, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i] at hr
    rw [show K.underlying.d (n - 1) n = (K.d (n - 1) n).hom from rfl] at hr
    simpa only [stageCycleι, Category.assoc] using hr
  have hX : ((K.X n).filtration.stage p).Factors ((σ ≫ π) ≫ x ≫ stageCycleι K n p) := by
    exact (Subobject.factors_iff _ _).mpr
      ⟨(σ ≫ π) ≫ x ≫ (K.stage p).iCycles n, by simp only [stageCycleι, Category.assoc]; rfl⟩
  have hN : ((K.X n).filtration.stage (p + 1)).Factors
      ((σ ≫ z) ≫ stageCycleι K n (p + 1)) := by
    exact (Subobject.factors_iff _ _).mpr
      ⟨(σ ≫ z) ≫ (K.stage (p + 1)).iCycles n,
        by simp only [stageCycleι, Category.assoc]; rfl⟩
  have hNP : ((K.X n).filtration.stage p).Factors ((σ ≫ z) ≫ stageCycleι K n (p + 1)) :=
    Subobject.factors_of_le _ ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1)) hN
  have hsum : ((K.X n).filtration.stage p).Factors
      ((σ ≫ z) ≫ stageCycleι K n (p + 1) + w ≫ (K.d (n - 1) n).hom) := hraw ▸ hX
  have hBP : ((K.X n).filtration.stage p).Factors (w ≫ (K.d (n - 1) n).hom) :=
    Subobject.factors_right_of_factors_add _ _ hsum hNP
  have hBI : (imageSubobject (K.d (n - 1) n).hom ⊓ (K.X n).filtration.stage p).Factors
      (w ≫ (K.d (n - 1) n).hom) :=
    (Subobject.inf_factors _).mpr ⟨imageSubobject_factors_comp_self _ w, hBP⟩
  have hrep : (Cohomology.Representative.boundary K n p).Factors
      ((σ ≫ π) ≫ x ≫ stageCycleι K n p) := by
    rw [hraw]
    apply Subobject.factors_add
    · exact Subobject.factors_of_le _ _root_.le_sup_right hN
    · exact Subobject.factors_of_le _ _root_.le_sup_left hBI
  apply (cancel_epi (σ ≫ π)).1
  rw [comp_zero]
  rw [← Category.assoc]
  apply cyclesToQuotient_eq_zero_of_boundary
  rw [hB]
  simpa only [Category.assoc] using hrep

/-- Weak convergence supplies the boundary equality for the representative descent. -/
theorem cyclesToQuotient_eq_zero_of_graded
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ)
    {T : C} (x : T ⟶ (K.stage p).cycles n) (hx : x ≫ cyclesToGraded K n p = 0) :
    x ≫ cyclesToQuotient R n p = 0 :=
  cyclesToQuotient_eq_zero_of_graded_of_boundary_eq R n p (h.boundary_eq n p) x hx

/-- Well-definedness of the prescribed class under the graded-cohomology relations.
This is an equation about already defined maps, not an existence or invertibility certificate. -/
theorem kernel_cyclesToGraded_comp_cyclesToQuotient
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    kernel.ι (cyclesToGraded K n p) ≫ cyclesToQuotient R n p = 0 := by
  exact cyclesToQuotient_eq_zero_of_graded h n p _ (kernel.condition _)

/-- The canonical descent needs only the pointwise boundary equality, independently of
association or any spectral sequence. -/
def homOfBoundaryEq {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p) :
    (K.inducedCohomologyFiltration n).gradedPiece p ⟶ obj R n p :=
  letI := cyclesToGraded_epi K n p
  Abelian.epiDesc (cyclesToGraded K n p) (cyclesToQuotient R n p)
    (cyclesToQuotient_eq_zero_of_graded_of_boundary_eq R n p hB _ (kernel.condition _))

@[reassoc]
theorem cyclesToGraded_homOfBoundaryEq {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p) :
    cyclesToGraded K n p ≫ homOfBoundaryEq R n p hB = cyclesToQuotient R n p := by
  letI := cyclesToGraded_epi K n p
  exact Abelian.comp_epiDesc _ _ _

/-- The fixed comparison from induced graded cohomology to the ambient stable quotient.
It is the cokernel descent along the genuine representative projection `cyclesToGraded`. -/
def hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    (K.inducedCohomologyFiltration n).gradedPiece p ⟶ obj R n p :=
  homOfBoundaryEq R n p (h.boundary_eq n p)

/-- The comparison sends every cycle of `FᵖK` to its specified eventual quotient class. -/
@[reassoc]
theorem cyclesToGraded_hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    cyclesToGraded K n p ≫ hom h n p = cyclesToQuotient R n p := by
  letI := cyclesToGraded_epi K n p
  exact Abelian.comp_epiDesc _ _ _

/-- The representative computation uniquely determines the comparison. -/
theorem hom_ext {K : FilteredComplex C} (n p : ℤ) {T : C}
    {f g : (K.inducedCohomologyFiltration n).gradedPiece p ⟶ T}
    (hfg : cyclesToGraded K n p ≫ f = cyclesToGraded K n p ≫ g) : f = g := by
  letI := cyclesToGraded_epi K n p
  exact (cancel_epi (cyclesToGraded K n p)).1 hfg

set_option backward.isDefEq.respectTransparency false in
/-- A zero eventual quotient class is represented by the specified eventual boundary. -/
theorem cyclesToQuotient_factors_boundary {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ) {T : C}
    (x : T ⟶ (K.stage p).cycles n) (hx : x ≫ cyclesToQuotient R n p = 0) :
    ((R.boundary n).boundary p).Factors (x ≫ stageCycleι K n p) := by
  let B := (R.boundary n).boundary p
  let Z := (R.cycle n).cycle p
  let i := Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right
  let f := x ≫ stageCyclesToStrict K n p ≫
    Subobject.ofLE _ _ (strictCycles_le_limit R n p)
  have hf : f ≫ cokernel.π i = 0 := by
    simpa only [f, cyclesToQuotient, π, Category.assoc] using hx
  let t := Abelian.monoLift i f hf
  have hfac : B.Factors (f ≫ Z.arrow) := by
    apply (Subobject.factors_iff _ _).mpr
    refine ⟨t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left, ?_⟩
    change (t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left) ≫ B.arrow = f ≫ Z.arrow
    rw [Category.assoc, Subobject.ofLE_arrow,
      ← Subobject.ofLE_arrow (X := B ⊓ Z) (Y := Z) _root_.inf_le_right,
      ← Category.assoc]
    exact congrArg (fun z ↦ z ≫ Z.arrow) (Abelian.monoLift_comp i f hf)
  simpa only [f, B, Z, Category.assoc, Subobject.ofLE_arrow, stageCyclesToStrict_arrow] using hfac

/-- The reverse relation law only uses the pointwise boundary equality. -/
theorem kernel_cyclesToQuotient_comp_cyclesToGraded_of_boundary_eq
    {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p) :
    kernel.ι (cyclesToQuotient R n p) ≫ cyclesToGraded K n p = 0 := by
  apply cyclesToGraded_eq_zero_of_boundary
  rw [← hB]
  exact cyclesToQuotient_factors_boundary R n p _ (kernel.condition _)

/-- Well-definedness in the reverse direction: an eventual boundary has zero induced graded
cohomology class. The maps and the epi certificate are independent of this proof obligation. -/
theorem kernel_cyclesToQuotient_comp_cyclesToGraded
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    kernel.ι (cyclesToQuotient R n p) ≫ cyclesToGraded K n p = 0 :=
  kernel_cyclesToQuotient_comp_cyclesToGraded_of_boundary_eq R n p (h.boundary_eq n p)

/-- The reverse cokernel descent is defined directly from the two pointwise representative
equalities, independently of association or an existence assertion. -/
def backOfEqualities {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    (hZ : Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    obj R n p ⟶ (K.inducedCohomologyFiltration n).gradedPiece p :=
  letI := cyclesToQuotient_epi R n p hZ
  Abelian.epiDesc (cyclesToQuotient R n p) (cyclesToGraded K n p)
    (kernel_cyclesToQuotient_comp_cyclesToGraded_of_boundary_eq R n p hB)

@[reassoc]
theorem cyclesToQuotient_backOfEqualities {K : FilteredComplex C}
    (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    (hZ : Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    cyclesToQuotient R n p ≫ backOfEqualities R n p hB hZ = cyclesToGraded K n p := by
  letI := cyclesToQuotient_epi R n p hZ
  exact Abelian.comp_epiDesc _ _ _

/-- The reverse comparison is a second cokernel descent of the prescribed representative
classes. It uses the proved cycle-cover theorem, not an inverse chosen from `IsIso`. -/
def back {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    obj R n p ⟶ (K.inducedCohomologyFiltration n).gradedPiece p :=
  backOfEqualities R n p (h.boundary_eq n p) (h.cycle_eq n p)

@[reassoc]
theorem cyclesToQuotient_back {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} {R : LimitRepresentatives K}
    (h : IsWeakAlong K E R) (n p : ℤ) :
    cyclesToQuotient R n p ≫ back h n p = cyclesToGraded K n p := by
  letI := cyclesToQuotient_epi R n p (h.cycle_eq n p)
  exact Abelian.comp_epiDesc _ _ _

theorem hom_back {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    hom h n p ≫ back h n p = 𝟙 _ := by
  apply hom_ext n p
  rw [← Category.assoc, cyclesToGraded_hom, cyclesToQuotient_back, Category.comp_id]

theorem back_hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    back h n p ≫ hom h n p = 𝟙 _ := by
  letI := cyclesToQuotient_epi R n p (h.cycle_eq n p)
  apply (cancel_epi (cyclesToQuotient R n p)).1
  rw [← Category.assoc, cyclesToQuotient_back, cyclesToGraded_hom, Category.comp_id]

/-- The isomorphism has two specified cokernel descents as its data fields. -/
def iso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    (K.inducedCohomologyFiltration n).gradedPiece p ≅ obj R n p where
  hom := hom h n p
  inv := back h n p
  hom_inv_id := hom_back h n p
  inv_hom_id := back_hom h n p

/-- Invertibility follows from the specified reverse descent. This theorem is not used to
select the data of either comparison. -/
theorem hom_isIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} (h : IsWeakAlong K E R) (n p : ℤ) :
    IsIso (hom h n p) :=
  (iso h n p).isIso_hom

/-! ### Naturality of this same representative comparison -/

set_option backward.isDefEq.respectTransparency false in
/-- A filtered-complex map preserves the selected eventual cycle representative. -/
theorem limitCycleMap_factors {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    ((S.cycle n).cycle p).Factors (((R.cycle n).cycle p).arrow ≫ (α.f n).hom) := by
  let f := ((R.cycle n).cycle p).arrow ≫ (α.f n).hom
  have hZ : imageSubobject f ≤ (S.cycle n).cycle p := by
    apply (S.cycle n).cycle_isGLB p |>.2
    rintro _ ⟨r, rfl⟩
    let i := Subobject.ofLE ((R.cycle n).cycle p) (Page.Representative.cycle K r n p)
      ((R.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self r))
    exact imageSubobject_le f (i ≫ Association.IsCompatible.cycleMap α r n p) (by
      dsimp only [i, f]
      rw [Category.assoc, Association.IsCompatible.cycleMap_arrow,
        ← Category.assoc, Subobject.ofLE_arrow])
  have hfac : (factorThruImageSubobject f ≫ Subobject.ofLE _ _ hZ) ≫
      ((S.cycle n).cycle p).arrow = f := by
    rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  exact (Subobject.factors_iff _ _).mpr
    ⟨factorThruImageSubobject f ≫ Subobject.ofLE _ _ hZ, hfac⟩

/-- A filtered-complex map preserves the selected eventual boundary representative. -/
theorem limitBoundaryMap_factors {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    ((S.boundary n).boundary p).Factors
      (((R.boundary n).boundary p).arrow ≫ (α.f n).hom) := by
  apply (pullback_factors_iff (α.f n).hom _ _).mp
  apply Subobject.factors_of_le _ _ (Subobject.factors_self _)
  apply (R.boundary n).boundary_isLUB p |>.2
  rintro _ ⟨r, rfl⟩
  apply Subobject.le_of_factors
  apply pullback_factors
  exact Subobject.factors_of_le _
    ((S.boundary n).boundary_isLUB p |>.1 (Set.mem_range_self r))
    (Association.IsCompatible.boundaryMap_factors α r n p)

/-- Restrict the original degreewise map to the eventual cycles. -/
def cycleMap {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    ((R.cycle n).cycle p : C) ⟶ ((S.cycle n).cycle p : C) :=
  ((S.cycle n).cycle p).factorThru _ (limitCycleMap_factors α R S n p)

@[reassoc (attr := simp)]
theorem cycleMap_arrow {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    cycleMap α R S n p ≫ ((S.cycle n).cycle p).arrow =
      ((R.cycle n).cycle p).arrow ≫ (α.f n).hom :=
  Subobject.factorThru_arrow _ _ _

/-- The original map also preserves the intersection defining the relations. -/
theorem relationMap_factors {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    ((S.boundary n).boundary p ⊓ (S.cycle n).cycle p).Factors
      (((R.boundary n).boundary p ⊓ (R.cycle n).cycle p).arrow ≫ (α.f n).hom) :=
  Association.IsCompatible.map_inf_factors _ _ _ _ _
    (limitBoundaryMap_factors α R S n p) (limitCycleMap_factors α R S n p)

/-- The induced map on the relations, restricted from the original degreewise map. -/
def relationMap {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    (((R.boundary n).boundary p ⊓ (R.cycle n).cycle p : Subobject _) : C) ⟶
      (((S.boundary n).boundary p ⊓ (S.cycle n).cycle p : Subobject _) : C) :=
  ((S.boundary n).boundary p ⊓ (S.cycle n).cycle p).factorThru _
    (relationMap_factors α R S n p)

/-- The two restrictions form the square needed by the cokernel functor. -/
theorem map_comm {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    Subobject.ofLE _ ((R.cycle n).cycle p) _root_.inf_le_right ≫ cycleMap α R S n p =
      relationMap α R S n p ≫ Subobject.ofLE _ ((S.cycle n).cycle p) _root_.inf_le_right := by
  apply (cancel_mono ((S.cycle n).cycle p).arrow).1
  simp only [Category.assoc, cycleMap_arrow, Subobject.ofLE_arrow,
    relationMap, Subobject.factorThru_arrow, Subobject.ofLE_arrow_assoc]

/-- The map on stable ambient quotients is a cokernel map, fixed by the original complex map. -/
def map {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    obj R n p ⟶ obj S n p :=
  cokernel.map _ _ (relationMap α R S n p) (cycleMap α R S n p) (map_comm α R S n p)

@[reassoc]
theorem π_map {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    π R n p ≫ map α R S n p = cycleMap α R S n p ≫ π S n p := by
  exact cokernel.π_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Stage-cycle inclusions commute with the original filtered-complex map. -/
@[reassoc]
theorem stageCycleι_naturality {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    HomologicalComplex.cyclesMap (K.stageMap α p) n ≫ stageCycleι L n p =
      stageCycleι K n p ≫ (α.f n).hom := by
  simp only [stageCycleι, ← Category.assoc, HomologicalComplex.cyclesMap_i]
  change ((K.stage p).iCycles n ≫ (α.f n).stageMap p) ≫
    ((L.X n).filtration.stage p).arrow = _
  rw [Category.assoc, DecreasingFilteredObject.Hom.stageMap_arrow]
  exact (Category.assoc _ _ _).symm

/-- The fixed cycle classes are natural for every filtered-complex morphism. -/
@[reassoc]
theorem cyclesToQuotient_naturality {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (n p : ℤ) :
    cyclesToQuotient R n p ≫ map α R S n p =
      HomologicalComplex.cyclesMap (K.stageMap α p) n ≫ cyclesToQuotient S n p := by
  simp only [cyclesToQuotient, Category.assoc, π_map]
  suffices stageCyclesToStrict K n p ≫
      Subobject.ofLE _ _ (strictCycles_le_limit R n p) ≫ cycleMap α R S n p =
        HomologicalComplex.cyclesMap (K.stageMap α p) n ≫ stageCyclesToStrict L n p ≫
          Subobject.ofLE _ _ (strictCycles_le_limit S n p) by
    simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ π S n p) this
  apply (cancel_mono ((S.cycle n).cycle p).arrow).1
  simp only [Category.assoc, cycleMap_arrow, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc, stageCyclesToStrict_arrow,
    stageCyclesToStrict_arrow_assoc, stageCycleι_naturality]

/-- The cohomology square used for the map on induced filtration stages. -/
theorem cohomologyMap_comm {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    HomologicalComplex.homologyMap (K.stageMap α p) n ≫ L.cohomologyMap p n =
      K.cohomologyMap p n ≫ HomologicalComplex.homologyMap (K.underlyingMap α) n := by
  simpa only [cohomologyMap, HomologicalComplex.Filtered.Homology.map,
    HomologicalComplex.homologyMap_comp] using
    congrArg (fun f ↦ HomologicalComplex.homologyMap f n) (stageMap_comp_stageInclusion α p)

/-- The canonical image map on the induced cohomology-filtration stages. -/
def cohomologyStageMap {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    ((K.inducedCohomologyFiltration n).stage p : C) ⟶
      ((L.inducedCohomologyFiltration n).stage p : C) :=
  imageSubobjectMap (Arrow.homMk'
    (HomologicalComplex.homologyMap (K.stageMap α p) n)
    (HomologicalComplex.homologyMap (K.underlyingMap α) n)
    (cohomologyMap_comm α n p))

@[reassoc (attr := simp)]
theorem cohomologyStageMap_arrow {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    cohomologyStageMap α n p ≫ ((L.inducedCohomologyFiltration n).stage p).arrow =
      ((K.inducedCohomologyFiltration n).stage p).arrow ≫
        HomologicalComplex.homologyMap (K.underlyingMap α) n :=
  imageSubobjectMap_arrow _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem factorThruImage_cohomologyStageMap {K L : FilteredComplex C}
    (α : K ⟶ L) (n p : ℤ) :
    factorThruImageSubobject (K.cohomologyMap p n) ≫ cohomologyStageMap α n p =
      HomologicalComplex.homologyMap (K.stageMap α p) n ≫
        factorThruImageSubobject (L.cohomologyMap p n) := by
  apply (cancel_mono ((L.inducedCohomologyFiltration n).stage p).arrow).1
  change (factorThruImageSubobject (K.cohomologyMap p n) ≫ cohomologyStageMap α n p) ≫
      (imageSubobject (L.cohomologyMap p n)).arrow =
    (HomologicalComplex.homologyMap (K.stageMap α p) n ≫
      factorThruImageSubobject (L.cohomologyMap p n)) ≫
        (imageSubobject (L.cohomologyMap p n)).arrow
  have hc : cohomologyStageMap α n p ≫ (imageSubobject (L.cohomologyMap p n)).arrow =
      (imageSubobject (K.cohomologyMap p n)).arrow ≫
        HomologicalComplex.homologyMap (K.underlyingMap α) n :=
    cohomologyStageMap_arrow α n p
  rw [Category.assoc, hc, ← Category.assoc, imageSubobject_arrow_comp,
    Category.assoc, imageSubobject_arrow_comp]
  exact (cohomologyMap_comm α n p).symm

/-- The maps on induced cohomology stages commute with the successor inclusion. -/
theorem cohomologyStageMap_comm {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    (K.inducedCohomologyFiltration n).succInclusion p ≫ cohomologyStageMap α n p =
      cohomologyStageMap α n (p + 1) ≫ (L.inducedCohomologyFiltration n).succInclusion p := by
  apply (cancel_mono ((L.inducedCohomologyFiltration n).stage p).arrow).1
  simp only [Category.assoc, cohomologyStageMap_arrow, DecreasingFiltration.succInclusion,
    Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc]

/-- The canonical cokernel map on the actual induced graded cohomology pieces. -/
def gradedMap {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    (K.inducedCohomologyFiltration n).gradedPiece p ⟶
      (L.inducedCohomologyFiltration n).gradedPiece p :=
  cokernel.map _ _ (cohomologyStageMap α n (p + 1)) (cohomologyStageMap α n p)
    (cohomologyStageMap_comm α n p)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed projection to induced graded cohomology is natural. -/
@[reassoc]
theorem cyclesToGraded_naturality {K L : FilteredComplex C} (α : K ⟶ L) (n p : ℤ) :
    cyclesToGraded K n p ≫ gradedMap α n p =
      HomologicalComplex.cyclesMap (K.stageMap α p) n ≫ cyclesToGraded L n p := by
  simp only [cyclesToGraded, gradedMap, Category.assoc, cokernel.π_desc]
  rw [← Category.assoc (factorThruImageSubobject (K.cohomologyMap p n)),
    factorThruImage_cohomologyStageMap, Category.assoc,
    ← Category.assoc ((K.stage p).homologyπ n),
    HomologicalComplex.homologyπ_naturality, Category.assoc]

/-- Naturality of the same fixed cokernel comparison at both endpoints. No comparisons
are reselected for individual morphisms. -/
@[reassoc]
theorem hom_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} {S : LimitRepresentatives L}
    (hK : IsWeakAlong K E R) (hL : IsWeakAlong L E' S) (α : K ⟶ L) (n p : ℤ) :
    hom hK n p ≫ map α R S n p = gradedMap α n p ≫ hom hL n p := by
  apply hom_ext n p
  rw [← Category.assoc, cyclesToGraded_hom, cyclesToQuotient_naturality,
    ← cyclesToGraded_hom hL n p, ← Category.assoc, ← cyclesToGraded_naturality,
    Category.assoc]

/-- Naturality of the explicitly descended reverse comparison. -/
@[reassoc]
theorem back_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {R : LimitRepresentatives K} {S : LimitRepresentatives L}
    (hK : IsWeakAlong K E R) (hL : IsWeakAlong L E' S) (α : K ⟶ L) (n p : ℤ) :
    map α R S n p ≫ back hL n p = back hK n p ≫ gradedMap α n p := by
  letI := cyclesToQuotient_epi R n p (hK.cycle_eq n p)
  apply (cancel_epi (cyclesToQuotient R n p)).1
  rw [← Category.assoc, cyclesToQuotient_naturality, Category.assoc,
    cyclesToQuotient_back, ← Category.assoc, cyclesToQuotient_back,
    cyclesToGraded_naturality]

/-! ### Specified stable pages of an explicit association -/

/-- Identify the ambient stable quotient with a specified finite quotient when its two
representatives have stabilized. This is transport of those subobjects, not selection of an
isomorphism from an existence proposition. -/
def pageQuotientIso {K : FilteredComplex C} (R : LimitRepresentatives K) (r : ℕ) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Page.Representative.boundary K r n p)
    (hZ : (R.cycle n).cycle p = Page.Representative.cycle K r n p) :
    obj R n p ≅ Page.Representative.quotient K r n p :=
  cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (congrArg₂ (fun B Z : Subobject (K.X n).obj ↦ B ⊓ Z) hB hZ))
    (Subobject.isoOfEq _ _ hZ) (by
      apply (cancel_mono (Page.Representative.cycle K r n p).arrow).1
      simp [Subobject.isoOfEq])

@[reassoc]
theorem π_pageQuotientIso {K : FilteredComplex C} (R : LimitRepresentatives K)
    (r : ℕ) (n p : ℤ) (hB : (R.boundary n).boundary p = Page.Representative.boundary K r n p)
    (hZ : (R.cycle n).cycle p = Page.Representative.cycle K r n p) :
    π R n p ≫ (pageQuotientIso R r n p hB hZ).hom =
      (Subobject.isoOfEq _ _ hZ).hom ≫ Page.Representative.toQuotient K r n p := by
  exact cokernel.π_desc _ _ _

/-- The fixed comparison with a specified stable entry of an explicit association. -/
def toPage {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p) :
    (K.inducedCohomologyFiltration (p + q)).gradedPiece p ⟶ (E.page r).X (p, q) :=
  hom h (p + q) p ≫ (pageQuotientIso R r (p + q) p hB hZ).hom ≫
    (A.toPresentation.entryIso r p q).inv

/-- Computation on the stage-cycle representatives specifies the comparison with a stable
page entry. The same source projection is used at every page. -/
@[reassoc]
theorem cyclesToGraded_toPage {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p) :
    cyclesToGraded K (p + q) p ≫ toPage A h r p q hB hZ ≫
        (A.toPresentation.entryIso r p q).hom =
      stageCyclesToStrict K (p + q) p ≫
        Subobject.ofLE _ _ ((strictCycles_le_page K r (p + q) p).trans _root_.le_sup_left) ≫
        Page.Representative.toQuotient K r (p + q) p := by
  simp only [toPage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, cyclesToGraded_hom]
  simp only [cyclesToQuotient, Category.assoc, π_pageQuotientIso]
  simp only [Subobject.isoOfEq_hom, Subobject.ofLE_comp_ofLE_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified stable successor-page comparison agrees with the association's homology
transition on strict cycle classes. Thus the family is tied to the given `E.iso` maps. -/
theorem toPage_successor {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K (r + 1) (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K (r + 1) (p + q) p) :
    cyclesToGraded K (p + q) p ≫ toPage A h (r + 1) p q hB hZ =
      stageCyclesToStrict K (p + q) p ≫
        Subobject.ofLE _ _ (strictCycles_le_page K (r + 1) (p + q) p) ≫
        A.toPresentation.successorCycleToHomology r p q ≫
        (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom := by
  apply (cancel_mono (A.toPresentation.entryIso (r + 1) p q).hom).1
  simp only [Category.assoc]
  rw [cyclesToGraded_toPage]
  simp only [A.successorCycleToHomology_comp_iso]
  change _ = stageCyclesToStrict K (p + q) p ≫ Subobject.ofLE _ _ _ ≫
    (Subobject.ofLE _ _ _root_.le_sup_left ≫ Page.Representative.toQuotient K (r + 1) (p + q) p)
  simp only [Subobject.ofLE_comp_ofLE_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport to a stable finite quotient commutes with the canonical quotient map of a
filtered-complex morphism. -/
theorem pageQuotientIso_map {K L : FilteredComplex C} (α : K ⟶ L)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L) (r : ℕ) (n p : ℤ)
    (hBK : (R.boundary n).boundary p = Page.Representative.boundary K r n p)
    (hZK : (R.cycle n).cycle p = Page.Representative.cycle K r n p)
    (hBL : (S.boundary n).boundary p = Page.Representative.boundary L r n p)
    (hZL : (S.cycle n).cycle p = Page.Representative.cycle L r n p) :
    map α R S n p ≫ (pageQuotientIso S r n p hBL hZL).hom =
      (pageQuotientIso R r n p hBK hZK).hom ≫ Association.IsCompatible.quotientMap α r n p := by
  apply (cancel_epi (π R n p)).1
  simp only [← Category.assoc, π_map, π_pageQuotientIso]
  simp only [Category.assoc, π_pageQuotientIso,
    Association.IsCompatible.toQuotient_quotientMap]
  suffices cycleMap α R S n p ≫ (Subobject.isoOfEq _ _ hZL).hom =
      (Subobject.isoOfEq _ _ hZK).hom ≫ Association.IsCompatible.cycleMap α r n p by
    simpa only [Category.assoc] using
      congrArg (fun t ↦ t ≫ Page.Representative.toQuotient L r n p) this
  apply (cancel_mono (Page.Representative.cycle L r n p).arrow).1
  simp [Subobject.isoOfEq, Category.assoc]

/-- The stable-page comparison is natural for compatible morphisms of the specified
associations. Both endpoints use `toPage`, with the same representative computation. -/
theorem toPage_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    (φ : Association.Hom A B α) {R : LimitRepresentatives K} {S : LimitRepresentatives L}
    (hK : IsWeakAlong K E R) (hL : IsWeakAlong L E' S) (r : ℕ) (p q : ℤ)
    (hBK : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZK : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p)
    (hBL : (S.boundary (p + q)).boundary p = Page.Representative.boundary L r (p + q) p)
    (hZL : (S.cycle (p + q)).cycle p = Page.Representative.cycle L r (p + q) p) :
    toPage A hK r p q hBK hZK ≫ (φ.hom.hom r).f (p, q) =
      gradedMap α (p + q) p ≫ toPage B hL r p q hBL hZL := by
  rw [Association.IsCompatible.eq_induced φ.compatible,
    Association.IsCompatible.induced_f]
  simp only [toPage, Association.IsCompatible.pageMap, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc (pageQuotientIso R r (p + q) p hBK hZK).hom,
    ← pageQuotientIso_map α R S r (p + q) p hBK hZK hBL hZL]
  simpa only [Category.assoc] using congrArg
    (fun t ↦ t ≫ (pageQuotientIso S r (p + q) p hBL hZL).hom ≫
      (B.toPresentation.entryIso r p q).inv) (hom_naturality hK hL α (p + q) p)

/-- The stable-page isomorphism retains the two explicit representative descents. -/
def toPageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p) :
    (K.inducedCohomologyFiltration (p + q)).gradedPiece p ≅ (E.page r).X (p, q) :=
  iso h (p + q) p ≪≫ pageQuotientIso R r (p + q) p hB hZ ≪≫
    (A.toPresentation.entryIso r p q).symm

@[simp]
theorem toPageIso_hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p) :
    (toPageIso A h r p q hB hZ).hom = toPage A h r p q hB hZ := rfl

/-- The fixed stable-page comparison is invertible by the displayed representative descents.
No inverse data is extracted from this certificate. -/
theorem toPage_isIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (r : ℕ) (p q : ℤ)
    (hB : (R.boundary (p + q)).boundary p = Page.Representative.boundary K r (p + q) p)
    (hZ : (R.cycle (p + q)).cycle p = Page.Representative.cycle K r (p + q) p) :
    IsIso (toPage A h r p q hB hZ) :=
  (toPageIso A h r p q hB hZ).isIso_hom

/-! ### The actual infinity page of the specified association -/

/-- Restricting the cycle universal property to positive pages changes no limit representative. -/
theorem cycle_isGLB_positive {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ) :
    IsGLB (Set.range fun r : ℕ+ ↦ Page.Representative.cycle K r n p) ((R.cycle n).cycle p) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (R.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self (r : ℕ))
  · intro W hW
    apply (R.cycle n).cycle_isGLB p |>.2
    rintro _ ⟨r, rfl⟩
    exact (hW (Set.mem_range_self (Nat.succPNat r))).trans
      (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r))

/-- Positive page boundaries are cofinal among all finite boundary representatives. -/
theorem boundary_isLUB_positive {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ) :
    IsLUB (Set.range fun r : ℕ+ ↦ Page.Representative.boundary K r n p) ((R.boundary n).boundary p) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (R.boundary n).boundary_isLUB p |>.1 (Set.mem_range_self (r : ℕ))
  · intro W hW
    apply (R.boundary n).boundary_isLUB p |>.2
    rintro _ ⟨r, rfl⟩
    exact (Page.Representative.boundary_le_successor K r n p).trans
      (hW (Set.mem_range_self (Nat.succPNat r)))

/-- The association's limit cycle has exactly the supplied eventual ambient representatives. -/
theorem limit_cycle_preimage {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
        ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle)) =
      (R.cycle n).cycle p := by
  have h := Subobject.isGLB_map_arrow (Page.Representative.cycle K 1 n p) _ _
    (HomologyPageTower.LimitStages.coverCycle_isGLB (L (p, n - p)) (A.firstPageCover n p))
  simp only [A.firstPageCover_preimage_cycle] at h
  exact h.unique (cycle_isGLB_positive R n p)

/-- The association's limit boundary has exactly the supplied eventual ambient representatives. -/
theorem limit_boundary_preimage {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    (Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
        ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).boundary)) =
      (R.boundary n).boundary p := by
  have h := Subobject.isLUB_map_arrow (Page.Representative.cycle K 1 n p) _ _
    (HomologyPageTower.LimitStages.coverBoundary_isLUB (L (p, n - p)) (A.firstPageCover n p))
  simp only [A.firstPageCover_preimage_boundary] at h
  exact h.unique (boundary_isLUB_positive R n p)

/-- Transport the eventual ambient quotient to the images of the pulled-back limit stages. -/
def limitImageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : obj R n p ≅
      Subobject.intersectionQuotient
        ((Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
          ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).boundary)))
        ((Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
          ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle))) :=
  cokernel.mapIso _ _
      (Subobject.isoOfEq _ _ (congrArg₂ (fun B Z : Subobject (K.X n).obj ↦ B ⊓ Z)
        (limit_boundary_preimage A R L n p).symm (limit_cycle_preimage A R L n p).symm))
      (Subobject.isoOfEq _ _ (limit_cycle_preimage A R L n p).symm)
      (by
        apply (cancel_mono ((Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
          ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle))).arrow).1
        simp [Subobject.isoOfEq])

@[reassoc]
theorem π_limitImageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    π R n p ≫ (limitImageIso A R L n p).hom =
      (Subobject.isoOfEq _ _ (limit_cycle_preimage A R L n p).symm).hom ≫
        Subobject.IntersectionQuotient.π
          ((Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
            ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).boundary)))
          ((Subobject.map (Page.Representative.cycle K 1 n p).arrow).obj
            ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle))) := by
  exact cokernel.π_desc _ _ _

/-- The ambient eventual quotient is identified with the actual infinity page by the fixed
first-page cover, image restrictions and explicit cokernel descents. -/
def limitPageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : obj R n p ≅ (L (p, n - p)).infinityPage :=
  limitImageIso A R L n p ≪≫
    Subobject.Quotient.isoOfMono (Page.Representative.cycle K 1 n p).arrow
      ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).boundary))
      ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle)) ≪≫
    A.limitCoverIso L n p

/-- The fixed cycle-class map into the selected limit cycle. -/
def limitCycleClass {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : ((R.cycle n).cycle p : C) ⟶ ((L (p, n - p)).cycle : C) :=
  (Subobject.isoOfEq _ _ (limit_cycle_preimage A R L n p).symm).hom ≫
    (Subobject.mapArrowIso (Page.Representative.cycle K 1 n p).arrow
      ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle))).hom ≫
    HomologyPageTower.LimitStages.coverCycleMap (L (p, n - p)) (A.firstPageCover n p)

@[reassoc]
theorem limitCycleClass_arrow {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    limitCycleClass A R L n p ≫ ((L (p, n - p)).cycle).arrow =
      Subobject.ofLE _ _ ((R.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self 1)) ≫
        A.firstPageCover n p := by
  simp only [limitCycleClass, Category.assoc, HomologyPageTower.LimitStages.coverCycleMap_arrow]
  suffices
      (Subobject.isoOfEq _ _ (limit_cycle_preimage A R L n p).symm).hom ≫
        (Subobject.mapArrowIso (Page.Representative.cycle K 1 n p).arrow
          ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle))).hom ≫
        ((Subobject.pullback (A.firstPageCover n p)).obj ((L (p, n - p)).cycle)).arrow =
      Subobject.ofLE _ _ ((R.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self 1)) by
    simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ A.firstPageCover n p) this
  apply (cancel_mono (Page.Representative.cycle K 1 n p).arrow).1
  simp [Category.assoc, Subobject.isoOfEq]

/-- On the actual eventual cycle representatives, the infinity-page comparison is the
specified first-page class followed by its fixed quotient projection. -/
@[reassoc]
theorem π_limitPageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    π R n p ≫ (limitPageIso A R L n p).hom =
      limitCycleClass A R L n p ≫ HomologyPageTower.LimitStages.InfinityPage.π (L (p, n - p)) := by
  simp only [limitPageIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, π_limitImageIso]
  simp only [Category.assoc, Subobject.Quotient.isoOfMono_π_assoc, Association.limitCoverIso_π]
  simp only [limitCycleClass, Category.assoc]

/-- The pointwise weak-convergence equalities give explicit mutually inverse descents. -/
def isoOfEqualities {K : FilteredComplex C} (R : LimitRepresentatives K) (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    (hZ : Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    (K.inducedCohomologyFiltration n).gradedPiece p ≅ obj R n p where
  hom := homOfBoundaryEq R n p hB
  inv := backOfEqualities R n p hB hZ
  hom_inv_id := by
    apply hom_ext n p
    rw [← Category.assoc, cyclesToGraded_homOfBoundaryEq, cyclesToQuotient_backOfEqualities,
      Category.comp_id]
  inv_hom_id := by
    letI := cyclesToQuotient_epi R n p hZ
    apply (cancel_epi (cyclesToQuotient R n p)).1
    rw [← Category.assoc, cyclesToQuotient_backOfEqualities, cyclesToGraded_homOfBoundaryEq,
      Category.comp_id]

/-- The representative-specified comparison with the actual infinity page under the pointwise
weak-convergence equalities. Both maps are explicit; neither uses an admitted IsIso certificate. -/
def toInfinityPageIsoOfEqualities {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p)
    (hZ : Cohomology.Representative.cycle K n p = (R.cycle n).cycle p) :
    (K.inducedCohomologyFiltration n).gradedPiece p ≅ (L (p, n - p)).infinityPage :=
  isoOfEqualities R n p hB hZ ≪≫ limitPageIso A R L n p

/-- The fixed map to the actual infinity page needs only the pointwise boundary equality.
It is the representative descent followed by the specified first-page-cover comparison. -/
def toInfinityPageOfBoundaryEq {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (R : LimitRepresentatives K)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ)
    (hB : (R.boundary n).boundary p = Cohomology.Representative.boundary K n p) :
    (K.inducedCohomologyFiltration n).gradedPiece p ⟶ (L (p, n - p)).infinityPage :=
  homOfBoundaryEq R n p hB ≫ (limitPageIso A R L n p).hom

/-- The same fixed representative map under weak convergence. -/
def toInfinityPage {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : (K.inducedCohomologyFiltration n).gradedPiece p ⟶ (L (p, n - p)).infinityPage :=
  toInfinityPageOfBoundaryEq A R L n p (h.boundary_eq n p)

/-- Weak convergence supplies exactly the representative equalities to the same constructor. -/
def toInfinityPageIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : (K.inducedCohomologyFiltration n).gradedPiece p ≅ (L (p, n - p)).infinityPage :=
  toInfinityPageIsoOfEqualities A R L n p (h.boundary_eq n p) (h.cycle_eq n p)

@[simp]
theorem toInfinityPageIso_hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : (toInfinityPageIso A h L n p).hom = toInfinityPage A h L n p := rfl

/-- The specified morphism is invertible by the two displayed cokernel descents. -/
theorem toInfinityPage_isIso {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : IsIso (toInfinityPage A h L n p) :=
  (toInfinityPageIso A h L n p).isIso_hom

/-- Representative computation for this same infinity-page comparison. -/
@[reassoc]
theorem cyclesToGraded_toInfinityPageIso {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) {R : LimitRepresentatives K} (h : IsWeakAlong K E R)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) :
    cyclesToGraded K n p ≫ (toInfinityPageIso A h L n p).hom =
      stageCyclesToStrict K n p ≫ Subobject.ofLE _ _ (strictCycles_le_limit R n p) ≫
        limitCycleClass A R L n p ≫ HomologyPageTower.LimitStages.InfinityPage.π (L (p, n - p)) := by
  simp only [toInfinityPageIso, toInfinityPageIsoOfEqualities, Iso.trans_hom,
    isoOfEqualities, ← Category.assoc]
  rw [cyclesToGraded_homOfBoundaryEq]
  simp only [cyclesToQuotient, Category.assoc, π_limitPageIso]

/-- The given association morphism, restricted to positive pages, induces the actual tower map. -/
def associationTowerMap {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0} {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} (φ : Association.Hom A B α) (n p : ℤ) :
    (CohomologicalSpectralSequence.Page.One.ofZero E).homologyPageTower (p, n - p) ⟶
      (CohomologicalSpectralSequence.Page.One.ofZero E').homologyPageTower (p, n - p) :=
  SpectralSequence.HomologyTower.map (SpectralSequence.FromPage.map zero_le_one φ.hom) (p, n - p)

set_option backward.isDefEq.respectTransparency false in
/-- The same representative cover commutes with every compatible association morphism. -/
theorem firstPageCover_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0} {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} (φ : Association.Hom A B α) (n p : ℤ) :
    Association.IsCompatible.cycleMap α 1 n p ≫ B.firstPageCover n p =
      A.firstPageCover n p ≫ (associationTowerMap φ n p).app 1 := by
  change Association.IsCompatible.cycleMap α 1 n p ≫
      (Page.Representative.toQuotient L 1 n p ≫ (B.pageIso 1 n p).inv) =
    (Page.Representative.toQuotient K 1 n p ≫ (A.pageIso 1 n p).inv) ≫
      (φ.hom.hom 1).f (p, n - p)
  rw [Association.IsCompatible.eq_induced φ.compatible]
  change Association.IsCompatible.cycleMap α 1 n p ≫
      (Page.Representative.toQuotient L 1 n p ≫ (B.pageIso 1 n p).inv) =
    (Page.Representative.toQuotient K 1 n p ≫ (A.pageIso 1 n p).inv) ≫
      Association.IsCompatible.pageMap A B α 1 p (n - p)
  rw [Association.IsCompatible.pageMap_sub A B α 1 n p]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    (congrArg (fun f ↦ f ≫ (B.pageIso 1 n p).inv)
      (Association.IsCompatible.toQuotient_quotientMap α 1 n p)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality holds already for the fixed maps to the limit cycles, before quotienting. -/
theorem limitCycleClass_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0} {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} (φ : Association.Hom A B α)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L)
    (M : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (N : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E'))
    (n p : ℤ) :
    cycleMap α R S n p ≫ limitCycleClass B S N n p =
      limitCycleClass A R M n p ≫
        HomologyPageTower.LimitStages.cycleMap (associationTowerMap φ n p)
          (M (p, n - p)) (N (p, n - p)) := by
  apply (cancel_mono ((N (p, n - p)).cycle).arrow).1
  simp only [Category.assoc, limitCycleClass_arrow,
    HomologyPageTower.LimitStages.cycleMap_arrow, limitCycleClass_arrow_assoc]
  change cycleMap α R S n p ≫ Subobject.ofLE _ _ _ ≫ B.firstPageCover n p =
    Subobject.ofLE _ _ _ ≫ A.firstPageCover n p ≫ (associationTowerMap φ n p).app 1
  have hrestrict : cycleMap α R S n p ≫
      Subobject.ofLE _ _ ((S.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self 1)) =
      Subobject.ofLE _ _ ((R.cycle n).cycle_isGLB p |>.1 (Set.mem_range_self 1)) ≫
        Association.IsCompatible.cycleMap α 1 n p := by
    apply (cancel_mono (Page.Representative.cycle L 1 n p).arrow).1
    simp [Category.assoc]
  rw [← Category.assoc, hrestrict, Category.assoc, firstPageCover_naturality φ]

/-- The ambient quotient to infinity-page comparison is natural for the same fixed family. -/
theorem limitPageIso_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0} {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} (φ : Association.Hom A B α)
    (R : LimitRepresentatives K) (S : LimitRepresentatives L)
    (M : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (N : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E'))
    (n p : ℤ) :
    map α R S n p ≫ (limitPageIso B S N n p).hom =
      (limitPageIso A R M n p).hom ≫
        HomologyPageTower.LimitStages.map (associationTowerMap φ n p)
          (M (p, n - p)) (N (p, n - p)) := by
  letI : Epi (π R n p) := coequalizer.π_epi
  apply (cancel_epi (π R n p)).1
  simp only [← Category.assoc]
  rw [π_map, π_limitPageIso]
  simp only [Category.assoc, π_limitPageIso]
  change cycleMap α R S n p ≫ limitCycleClass B S N n p ≫
      HomologyPageTower.LimitStages.InfinityPage.π (N (p, n - p)) =
    limitCycleClass A R M n p ≫ HomologyPageTower.LimitStages.InfinityPage.π (M (p, n - p)) ≫
      HomologyPageTower.LimitStages.map (associationTowerMap φ n p) (M (p, n - p)) (N (p, n - p))
  rw [HomologyPageTower.LimitStages.π_map (associationTowerMap φ n p) (M (p, n - p)) (N (p, n - p))]
  rw [← Category.assoc, limitCycleClass_naturality φ R S M N n p, Category.assoc]

/-- Naturality of the representative-specified weak-convergence comparison with the actual
infinity page. Both endpoints use `toInfinityPageIso`; no comparison is reselected for a morphism. -/
theorem toInfinityPageIso_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0} {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} (φ : Association.Hom A B α)
    {R : LimitRepresentatives K} {S : LimitRepresentatives L}
    (hK : IsWeakAlong K E R) (hL : IsWeakAlong L E' S)
    (M : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (N : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E'))
    (n p : ℤ) :
    (toInfinityPageIso A hK M n p).hom ≫
        HomologyPageTower.LimitStages.map (associationTowerMap φ n p)
          (M (p, n - p)) (N (p, n - p)) =
      gradedMap α n p ≫ (toInfinityPageIso B hL N n p).hom := by
  change (hom hK n p ≫ (limitPageIso A R M n p).hom) ≫ _ =
    gradedMap α n p ≫ hom hL n p ≫ (limitPageIso B S N n p).hom
  rw [Category.assoc, ← limitPageIso_naturality φ,
    ← Category.assoc, hom_naturality, Category.assoc]

end StableQuotient

end Cohomology.Convergence

namespace HasFiniteFiltrations

variable {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}

/-- A finite filtration on every term makes any matching zeroth-page spectral sequence bounded. -/
@[stacks 012W "boundedness from finite term filtrations"]
theorem Convergence.isBounded (hfinite : K.HasFiniteFiltrations)
    (hpageZero : Page.Zero.IsGradedPiece K E) :
    E.IsBounded := by
  obtain ⟨A⟩ := hpageZero
  intro n
  obtain ⟨a, b, ha, hb⟩ := hfinite n
  have htop (i : ℤ) (hi : i ≤ a) : (K.X n).filtration.stage i = ⊤ :=
    top_unique (ha ▸ (K.X n).filtration.antitone hi)
  have hbot (i : ℤ) (hi : b ≤ i) : (K.X n).filtration.stage i = ⊥ :=
    le_bot_iff.mp (((K.X n).filtration.antitone hi).trans hb.le)
  have hzero (p : ℤ)
      (h : (K.X n).filtration.stage (p + 1) = (K.X n).filtration.stage p) :
      IsZero ((E.page 0).X (p, n - p)) := by
    haveI : IsIso ((K.X n).filtration.succInclusion p) :=
      (Subobject.isoOfEq _ _ h).isIso_hom
    have hz : IsZero ((GradedPiece.Column.complex K p).X (n - p)) := by
      change IsZero ((K.X (p + (n - p))).gradedPiece p)
      rw [show p + (n - p) = n by omega]
      exact isZero_cokernel_of_epi ((K.X n).filtration.succInclusion p)
    exact hz.of_iso
      ((CohomologicalSpectralSequence.PageZeroColumn.xIso E p (n - p)).symm ≪≫
        HomologicalComplex.Hom.isoApp (A.columnIso p) (n - p))
  apply (Set.finite_Icc a b).subset
  intro p hp
  change ¬ IsZero ((E.page 0).X (p, n - p)) at hp
  constructor
  · change a ≤ p
    by_contra h
    exact hp (hzero p ((htop (p + 1) (by omega)).trans (htop p (by omega)).symm))
  · change p ≤ b
    by_contra h
    exact hp (hzero p ((hbot (p + 1) (by omega)).trans (hbot p (by omega)).symm))

/-- Finite term filtrations make an associated spectral sequence bounded. -/
@[stacks 012W "boundedness of an associated spectral sequence"]
theorem Convergence.isBounded_of_associated (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) : E.IsBounded := by
  obtain ⟨A⟩ := hAssoc
  exact Convergence.isBounded hfinite ⟨A.toComparison⟩

/-- Finite filtrations on the terms induce finite filtrations on all cohomology objects. -/
@[stacks 012W "finiteness of the induced cohomology filtration"]
theorem Cohomology.isFinite (hfinite : K.HasFiniteFiltrations) :
    FilteredComplex.Cohomology.Filtration.IsFinite K := by
  intro n
  obtain ⟨a', b', ha', hb'⟩ := hfinite ((ComplexShape.up ℤ).prev n)
  obtain ⟨a, b, ha, hb⟩ := hfinite n
  refine ⟨min a' a, b, ?_, ?_⟩
  · change (K.inducedCohomologyFiltration n).stage (min a' a) = ⊤
    haveI : IsIso ((K.stageInclusion (min a' a)).f ((ComplexShape.up ℤ).prev n)) := by
      change IsIso ((K.X ((ComplexShape.up ℤ).prev n)).filtration.stage (min a' a)).arrow
      apply (Subobject.isIso_arrow_iff_eq_top _).2
      exact top_unique (ha' ▸ (K.X _).filtration.antitone (min_le_left a' a))
    haveI : IsIso ((K.stageInclusion (min a' a)).f n) := by
      change IsIso ((K.X n).filtration.stage (min a' a)).arrow
      apply (Subobject.isIso_arrow_iff_eq_top _).2
      exact top_unique (ha ▸ (K.X n).filtration.antitone (min_le_right a' a))
    haveI : Mono ((K.stageInclusion (min a' a)).f ((ComplexShape.up ℤ).next n)) := by
      change Mono ((K.X _).filtration.stage (min a' a)).arrow
      infer_instance
    haveI : IsIso (K.cohomologyMap (min a' a) n) :=
      ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' _
        (inferInstanceAs (Epi ((K.stageInclusion (min a' a)).f ((ComplexShape.up ℤ).prev n))))
        (inferInstanceAs (IsIso ((K.stageInclusion (min a' a)).f n)))
        (inferInstanceAs (Mono ((K.stageInclusion (min a' a)).f ((ComplexShape.up ℤ).next n))))
    change imageSubobject (K.cohomologyMap (min a' a) n) = ⊤
    rw [imageSubobject_mono, Subobject.mk_eq_top_of_isIso]
  · change (K.inducedCohomologyFiltration n).stage b = ⊥
    have hz : IsZero ((K.stage b).X n) := by
      change IsZero (((K.X n).filtration.stage b : Subobject _) : C)
      rw [hb]
      exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
    have hzH := ((K.stage b).exactAt_iff_isZero_homology n).mp
      (HomologicalComplex.ExactAt.of_isZero hz)
    change imageSubobject (K.cohomologyMap b n) = ⊥
    rw [hzH.eq_of_src (K.cohomologyMap b n) 0, imageSubobject_zero]

/-- Finite term filtrations make every induced cohomology filtration separated. -/
theorem Cohomology.isSeparated (hfinite : K.HasFiniteFiltrations) :
    ∀ n : ℤ, IndexedFiltration.IsSeparated (K.inducedCohomologyFiltration n) := by
  intro n Y hY
  obtain ⟨a, b, ha, hb⟩ := Cohomology.isFinite hfinite n
  exact hb ▸ hY b

/-- Finite term filtrations make every induced cohomology filtration exhaustive. -/
theorem Cohomology.isExhaustive (hfinite : K.HasFiniteFiltrations) :
    ∀ n : ℤ, IndexedFiltration.IsExhaustive (K.inducedCohomologyFiltration n) := by
  intro n Y hY
  obtain ⟨a, b, ha, hb⟩ := Cohomology.isFinite hfinite n
  exact ha ▸ hY a

/-- Finite term filtrations make every induced cohomology filtration separated and exhaustive. -/
theorem Cohomology.isSeparatedExhaustive (hfinite : K.HasFiniteFiltrations) :
    FilteredComplex.Cohomology.Filtration.IsSeparatedExhaustive K :=
  ⟨Cohomology.isSeparated hfinite, Cohomology.isExhaustive hfinite⟩

/-- Finite term filtrations make every induced cohomology filtration complete. -/
theorem Cohomology.isComplete (hfinite : K.HasFiniteFiltrations) :
    FilteredComplex.Cohomology.Filtration.IsComplete K := by
  intro n
  exact DecreasingFiltration.isComplete_of_isFinite
    (K.inducedCohomologyFiltration n) (Cohomology.isFinite hfinite n)

private theorem kernel_le_pullback {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (Z : Subobject Y.obj) :
    kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj Z := by
  apply Subobject.le_of_factors
  rw [pullback_factors_iff, Subobject.factors_iff]
  exact ⟨0, zero_comp.trans (kernelSubobject_arrow_comp f.hom).symm⟩

private theorem pullback_bot_eq_kernel {X Y : DecreasingFilteredObject C} (f : X ⟶ Y) :
    (Subobject.pullback f.hom).obj ⊥ = kernelSubobject f.hom := by
  apply le_antisymm
  · show (Subobject.pullback f.hom).obj ⊥ ≤ kernelSubobject f.hom
    apply le_kernelSubobject
    rw [← (Subobject.isPullback f.hom ⊥).w, Subobject.bot_arrow, comp_zero]
  · show kernelSubobject f.hom ≤ (Subobject.pullback f.hom).obj ⊥
    exact kernel_le_pullback f ⊥

private theorem boundary_isLUB_of_finite {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (hX : X.IsFinite) (p : ℤ) :
    IsLUB (Set.range fun r : ℕ ↦ f.boundaryRepresentative r p)
      (f.imageRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.imageRepresentative p ∈ upperBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf (inf_le_right.trans (imageSubobject_comp_le _ _)) inf_le_left
  · change ∀ Z ∈ upperBounds _, f.imageRepresentative p ≤ Z
    intro Z hZ
    obtain ⟨a, _, ha, _⟩ := hX
    let r : ℕ := (p + 1 - a).toNat
    have htop : X.filtration.stage (p - r + 1) = ⊤ :=
      top_unique (ha ▸ X.filtration.antitone (by dsimp [r]; omega))
    haveI : IsIso (X.filtration.stage (p - r + 1)).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 htop
    simpa only [DecreasingFilteredObject.Hom.boundaryRepresentative,
      imageSubobject_iso_comp, DecreasingFilteredObject.Hom.imageRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

private theorem cycle_isGLB_of_finite {X Y : DecreasingFilteredObject C} (f : X ⟶ Y)
    (hY : Y.IsFinite) (p : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦ f.cycleRepresentative r p)
      (f.kernelRepresentative p) := by
  refine ⟨?_, ?_⟩
  · show f.kernelRepresentative p ∈ lowerBounds _
    rintro _ ⟨r, rfl⟩
    apply sup_le_sup_right
    exact le_inf inf_le_right (inf_le_left.trans (kernel_le_pullback f _))
  · change ∀ Z ∈ lowerBounds _, Z ≤ f.kernelRepresentative p
    intro Z hZ
    obtain ⟨_, b, _, hb⟩ := hY
    let r : ℕ := (b - p).toNat
    have hbot : Y.filtration.stage (p + r) = ⊥ :=
      le_bot_iff.mp ((Y.filtration.antitone (by dsimp [r]; omega)).trans hb.le)
    simpa only [DecreasingFilteredObject.Hom.cycleRepresentative, hbot,
      pullback_bot_eq_kernel, DecreasingFilteredObject.Hom.kernelRepresentative, inf_comm]
      using hZ (Set.mem_range_self r)

/-- For an associated spectral sequence of a complex with finite term filtrations, the eventual
representatives stabilize at the intrinsic cycles and boundaries, so weak convergence holds along
any explicit eventual representatives. -/
theorem Convergence.isWeakAlong (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E)
    (R : FilteredComplex.Cohomology.Convergence.LimitRepresentatives K) :
    FilteredComplex.Cohomology.Convergence.IsWeakAlong K E R := by
  refine ⟨hAssoc, fun n p ↦ ⟨?_, ?_⟩⟩
  · change (R.boundary n).boundary p = Cohomology.Representative.boundary K n p
    exact ((R.boundary n).boundary_isLUB p).unique
      (boundary_isLUB_of_finite (K.d (n - 1) n) (hfinite (n - 1)) p)
  · change Cohomology.Representative.cycle K n p = (R.cycle n).cycle p
    exact (cycle_isGLB_of_finite (K.d n (n + 1)) (hfinite (n + 1)) p).unique
      ((R.cycle n).cycle_isGLB p)

/-- Finite term filtrations provide eventual representatives along which the associated spectral
sequence weakly converges. -/
theorem Convergence.isWeak (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) :
    FilteredComplex.Cohomology.Convergence.IsWeak K E := by
  let L (i j : ℤ) : DecreasingFilteredObject.Hom.LimitRepresentatives (K.d i j) :=
    { boundary := (K.d i j).imageRepresentative
      cycle := (K.d i j).kernelRepresentative
      boundary_isLUB := boundary_isLUB_of_finite (K.d i j) (hfinite i)
      cycle_isGLB := cycle_isGLB_of_finite (K.d i j) (hfinite j) }
  let R : FilteredComplex.Cohomology.Convergence.LimitRepresentatives K :=
    { boundary := fun n ↦ L (n - 1) n
      cycle := fun n ↦ L n (n + 1) }
  exact ⟨R, Convergence.isWeakAlong hfinite hAssoc R⟩

/-- Finite term filtrations identify induced graded cohomology with the specified ambient
stable quotient by the same two representative descents used for weak convergence. -/
def Convergence.stableQuotientIso (hfinite : K.HasFiniteFiltrations)
    (A : Association K E) (R : FilteredComplex.Cohomology.Convergence.LimitRepresentatives K)
    (n p : ℤ) :
    (K.inducedCohomologyFiltration n).gradedPiece p ≅
      FilteredComplex.Cohomology.Convergence.StableQuotient.obj R n p :=
  FilteredComplex.Cohomology.Convergence.StableQuotient.iso
    (Convergence.isWeakAlong hfinite ⟨A⟩ R) n p

/-- The actual intrinsic representatives are eventual representatives for finite filtrations. -/
def Convergence.limitRepresentatives (hfinite : K.HasFiniteFiltrations) :
    FilteredComplex.Cohomology.Convergence.LimitRepresentatives K where
  boundary n :=
    { boundary := (K.d (n - 1) n).imageRepresentative
      cycle := (K.d (n - 1) n).kernelRepresentative
      boundary_isLUB := by exact boundary_isLUB_of_finite _ (hfinite (n - 1))
      cycle_isGLB := by exact cycle_isGLB_of_finite _ (hfinite n) }
  cycle n :=
    { boundary := (K.d n (n + 1)).imageRepresentative
      cycle := (K.d n (n + 1)).kernelRepresentative
      boundary_isLUB := by exact boundary_isLUB_of_finite _ (hfinite n)
      cycle_isGLB := by exact cycle_isGLB_of_finite _ (hfinite (n + 1)) }

/-- Finite filtrations use the same explicit comparison with the actual infinity page,
with the intrinsic representatives as the canonical eventual representative package. -/
def Convergence.infinityPageIso (hfinite : K.HasFiniteFiltrations) (A : Association K E)
    (L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E))
    (n p : ℤ) : (K.inducedCohomologyFiltration n).gradedPiece p ≅ (L (p, n - p)).infinityPage :=
  FilteredComplex.Cohomology.Convergence.StableQuotient.toInfinityPageIso A
    (Convergence.isWeakAlong hfinite ⟨A⟩ (Convergence.limitRepresentatives hfinite)) L n p

/-- Finite filtrations supply a tail of actual stable representative pages. The index is
only asserted in `Prop`; the comparison construction never chooses an index from this theorem.
All indices on that tail give the same ambient representative quotient. -/
theorem Convergence.exists_stablePage (hfinite : K.HasFiniteFiltrations)
    (A : Association K E) (R : FilteredComplex.Cohomology.Convergence.LimitRepresentatives K)
    (n p : ℤ) :
    ∃ r : ℕ, ∀ s : ℕ, r ≤ s →
      (R.boundary n).boundary p = Page.Representative.boundary K s n p ∧
      (R.cycle n).cycle p = Page.Representative.cycle K s n p := by
  obtain ⟨a, _, ha, _⟩ := hfinite (n - 1)
  obtain ⟨_, b, _, hb⟩ := hfinite (n + 1)
  refine ⟨max (p + 1 - a).toNat (b - p).toNat, fun s hs ↦ ?_⟩
  have htop : (K.X (n - 1)).filtration.stage (p - s + 1) = ⊤ :=
    top_unique (ha ▸ (K.X (n - 1)).filtration.antitone (by omega))
  have hbot : (K.X (n + 1)).filtration.stage (p + s) = ⊥ :=
    le_bot_iff.mp (((K.X (n + 1)).filtration.antitone (by omega)).trans hb.le)
  haveI : IsIso ((K.X (n - 1)).filtration.stage (p - s + 1)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 htop
  have hB : Page.Representative.boundary K s n p = Cohomology.Representative.boundary K n p := by
    simp only [Page.Representative.boundary, DecreasingFilteredObject.Hom.boundaryRepresentative,
      imageSubobject_iso_comp, Cohomology.Representative.boundary,
      DecreasingFilteredObject.Hom.imageRepresentative, inf_comm]
  have hZ : Page.Representative.cycle K s n p = Cohomology.Representative.cycle K n p := by
    simp only [Page.Representative.cycle, DecreasingFilteredObject.Hom.cycleRepresentative,
      hbot, pullback_bot_eq_kernel, Cohomology.Representative.cycle,
      DecreasingFilteredObject.Hom.kernelRepresentative, inf_comm]
  have hweak := Convergence.isWeakAlong hfinite ⟨A⟩ R
  exact ⟨(hweak.boundary_eq n p).trans hB.symm, (hweak.cycle_eq n p).symm.trans hZ.symm⟩

/-- Finite term filtrations and weak convergence assemble into convergence to cohomology.
The zeroth-page comparison needed for boundedness is already part of weak convergence through
its association component. -/
theorem Convergence.converges_of_isWeak (hfinite : K.HasFiniteFiltrations)
    (hweak : FilteredComplex.Cohomology.Convergence.IsWeak K E) :
    FilteredComplex.Cohomology.Convergence.Converges K E := by
  refine ⟨?_, ⟨hweak, Cohomology.isSeparatedExhaustive hfinite⟩,
    Cohomology.isComplete hfinite⟩
  exact (Convergence.isBounded_of_associated hfinite hweak.isAssociated).isRegular

/-- An associated spectral sequence of a termwise finitely filtered complex converges to the
cohomology of the complex. -/
@[stacks 012W, stacks 0H7W "convergence from finite term filtrations"]
theorem Convergence.converges (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) :
    FilteredComplex.Cohomology.Convergence.Converges K E :=
  Convergence.converges_of_isWeak hfinite (Convergence.isWeak hfinite hAssoc)

end HasFiniteFiltrations
end FilteredComplex
end CategoryTheory
