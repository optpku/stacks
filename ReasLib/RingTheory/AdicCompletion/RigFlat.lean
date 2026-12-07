module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import ReasLib.RingTheory.AdicCompletion.LocalizationAway.Map
public import ReasLib.RingTheory.AdicCompletion.TopologicallyFiniteType
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import ReasLib.RingTheory.Topology.Adic.Hom

/-!
# Rig-flat homomorphisms of adic Noetherian rings

A continuous homomorphism of adic Noetherian topological rings is naively
rig-flat when it is adic, topologically of finite type, and localizations of
the target at topologically nilpotent elements of the source remain flat. It is
rig-flat when every induced map of completed principal localizations is naively
rig-flat.
-/

@[expose] public section

universe u

namespace RingHom

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]

/-- A continuous homomorphism is topologically of finite type if a polynomial
algebra in finitely many variables has dense image in the target.
This uses the ambient target topology, without an adicity or completeness
assumption (Stacks, Definition 0ANS). -/
def TopologicallyFiniteType (φ : A →+* B) : Prop :=
  letI := φ.toAlgebra
  Continuous φ ∧
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B), DenseRange f

namespace TopologicallyFiniteType

/-- For the topology induced by the extended ideal, the complete pair-algebra
condition implies topological finite type. Compatibility with the ambient
target topology is essential here. -/
theorem of_algebra (φ : A →+* B) (I : Ideal A)
    (hcont : Continuous φ) (hmap : IsAdic (I.map φ))
    (h : @Algebra.TopologicallyFiniteType A _ I B _ φ.toAlgebra) :
    φ.TopologicallyFiniteType :=
  sorry

/-- Dense polynomial generation induces finite type on a special fiber whose
extended ideal defines the ambient topology. No completeness is needed. -/
theorem finiteType_quotient (φ : A →+* B) (I : Ideal A)
    (hmap : IsAdic (I.map φ)) (h : φ.TopologicallyFiniteType) :
    letI := φ.toAlgebra
    Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  letI := φ.toAlgebra
  letI : IsTopologicalRing B := by
    unfold IsAdic at hmap
    rw [hmap]
    exact (I.map φ).ringFilterBasis.isTopologicalRing
  obtain ⟨_, n, f, hf⟩ := h
  let J := I.map (algebraMap A B)
  have hJ : IsOpen (J : Set B) := by
    simpa [J, RingHom.algebraMap_toAlgebra] using (isAdic_iff.mp hmap).1 1
  have hsurj : Function.Surjective ((Ideal.Quotient.mkₐ A J).comp f) := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hopen : IsOpen {x : B | x - b ∈ J} :=
      hJ.preimage (continuous_id.sub continuous_const)
    obtain ⟨p, hp⟩ := hf.exists_mem_open hopen ⟨b, by simp⟩
    exact ⟨p, Ideal.Quotient.eq.mpr hp⟩
  haveI : Algebra.FiniteType A (B ⧸ J) :=
    Algebra.FiniteType.of_surjective ((Ideal.Quotient.mkₐ A J).comp f) hsurj
  exact Algebra.FiniteType.of_restrictScalars_finiteType A (A ⧸ I) (B ⧸ J)

/-- In the complete adic setting, dense polynomial generation is equivalent to
finite type of the special fiber. Completeness is required independently of
topological finite type; `hmap` anchors the pair to the ambient target topology.
No Noetherian hypothesis or source ideal of definition is needed. -/
theorem iff (φ : A →+* B) (I : Ideal A)
    (hcont : Continuous φ) (hmap : IsAdic (I.map φ))
    (hcomplete : letI := φ.toAlgebra; IsAdicComplete I B) :
    φ.TopologicallyFiniteType ↔
      @Algebra.TopologicallyFiniteType A _ I B _ φ.toAlgebra := by
  letI := φ.toAlgebra
  constructor
  · intro h
    exact ⟨hcomplete, finiteType_quotient φ I hmap h⟩
  · intro h
    exact of_algebra φ I hcont hmap h

end TopologicallyFiniteType

end RingHom

namespace Algebra

variable {A : Type u} [CommRing A]

/-- An algebra over the pair `(A, I)` is naively rig-flat when it is
topologically of finite type and localizations of the target away from elements
with a power in `I` remain `A`-flat. -/
class NaiveRigFlat (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] : Prop
    extends TopologicallyFiniteType I B where
  /-- Localizing the target away from an element with a power in `I` preserves
  `A`-flatness. -/
  flat_of_pow_mem :
    ∀ a : A, (∃ n : ℕ, a ^ n ∈ I) → Module.Flat A (Localization.Away (algebraMap A B a))

namespace NaiveRigFlat

/-- The identity algebra is naively rig-flat over `(A, I)` whenever `A` is
`I`-adically complete. -/
instance id (I : Ideal A) [IsAdicComplete I A] : NaiveRigFlat I A where
  toTopologicallyFiniteType := by
    refine ⟨inferInstance, ?_⟩
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_surjective
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  flat_of_pow_mem a _ := by infer_instance

/-- Naive rig-flatness unpacks as topological finite type together with flatness
of localizations away from elements with a power in `I`. -/
theorem iff (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] :
    NaiveRigFlat I B ↔
      TopologicallyFiniteType I B ∧
        ∀ a : A, (∃ n : ℕ, a ^ n ∈ I) →
          Module.Flat A (Localization.Away (algebraMap A B a)) :=
  ⟨fun h ↦ ⟨h.toTopologicallyFiniteType, h.flat_of_pow_mem⟩,
    fun h ↦ { toTopologicallyFiniteType := h.1, flat_of_pow_mem := h.2 }⟩

/-- A naively rig-flat algebra is topologically of finite type and remains flat
after localizing away from elements with a power in `I`. -/
theorem spec (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    [NaiveRigFlat I B] :
    TopologicallyFiniteType I B ∧
      ∀ a : A, (∃ n : ℕ, a ^ n ∈ I) →
        Module.Flat A (Localization.Away (algebraMap A B a)) :=
  ⟨inferInstance, NaiveRigFlat.flat_of_pow_mem⟩

/-- Localizing a naively rig-flat algebra away from an element with a power in
`I` yields a flat module. -/
theorem flat_away (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    [NaiveRigFlat I B] (a : A) (ha : ∃ n : ℕ, a ^ n ∈ I) :
    Module.Flat A (Localization.Away (algebraMap A B a)) :=
  NaiveRigFlat.flat_of_pow_mem a ha

end NaiveRigFlat

end Algebra

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

/-- A continuous homomorphism of adic Noetherian topological rings is naively
rig-flat when it is adic, topologically of finite type, and localizations of
the target at topologically nilpotent elements of the source remain flat. -/
class NaiveRigFlat (φ : A →+* B) : Prop extends Continuous φ where
  /-- The homomorphism is adic. -/
  isAdicHom : φ.IsAdicHom
  /-- The homomorphism is topologically of finite type. -/
  topologicallyFiniteType : φ.TopologicallyFiniteType
  /-- Localizing the target at the image of a topologically nilpotent element of
  the source preserves flatness. -/
  flat_of_topologicallyNilpotent :
    ∀ f : A, IsTopologicallyNilpotent f →
      ((algebraMap B (Localization.Away (φ f))).comp φ).Flat

namespace NaiveRigFlat

/-- The identity of an adic Noetherian topological ring is naively rig-flat. -/
instance id {A : Type u} [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsAdicRing A] [IsNoetherianRing A] :
    NaiveRigFlat (RingHom.id A) where
  toContinuous := continuous_id
  isAdicHom := by
    obtain ⟨I, hI, _⟩ := TopologicalRing.IsAdicRing.exists_ideal_isAdicComplete (R := A)
    have h := isAdic_iff.mp hI
    exact ⟨I, ⟨by simpa using h.1 1, h.2, inferInstance, inferInstance⟩, by simpa using hI⟩
  topologicallyFiniteType := by
    refine ⟨continuous_id, 0, MvPolynomial.aeval (fun _ : Fin 0 ↦ (0 : A)), ?_⟩
    apply Function.Surjective.denseRange
    intro a
    exact ⟨MvPolynomial.C a, by simp⟩
  flat_of_topologicallyNilpotent f _ := by
    simpa using
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (Localization.Away f) (Submonoid.powers f)))

/-- Naive rig-flatness unpacks as continuity, adicity, topological finite type,
and flatness of localizations at topologically nilpotent elements. -/
theorem iff (φ : A →+* B) :
    NaiveRigFlat φ ↔
      Continuous φ ∧ φ.IsAdicHom ∧ φ.TopologicallyFiniteType ∧
        ∀ f : A, IsTopologicallyNilpotent f →
          ((algebraMap B (Localization.Away (φ f))).comp φ).Flat :=
  ⟨fun h ↦ ⟨h.toContinuous, h.isAdicHom, h.topologicallyFiniteType,
      h.flat_of_topologicallyNilpotent⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- A naively rig-flat homomorphism is adic, topologically of finite type, and
flat after localizing at topologically nilpotent elements. -/
theorem spec (φ : A →+* B) [NaiveRigFlat φ] :
    Continuous φ ∧ φ.IsAdicHom ∧ φ.TopologicallyFiniteType ∧
      ∀ f : A, IsTopologicallyNilpotent f →
        ((algebraMap B (Localization.Away (φ f))).comp φ).Flat :=
  (NaiveRigFlat.iff φ).mp inferInstance

end NaiveRigFlat

end RingHom


namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
variable [TopologicalSpace A] [TopologicalSpace B]
variable [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

/-- A continuous homomorphism of adic Noetherian topological rings is rig-flat
when it is adic, topologically of finite type, and every induced map of
completed principal localizations is naively rig-flat. -/
class RigFlat (φ : A →+* B) : Prop extends Continuous φ where
  /-- The homomorphism is adic. -/
  isAdicHom : φ.IsAdicHom
  /-- The homomorphism is topologically of finite type. -/
  topologicallyFiniteType : φ.TopologicallyFiniteType
  /-- Every completed principal localization of `φ` is naively rig-flat over the
  extended ideal of definition. -/
  naive_completed :
    ∀ (f : A) (I : Ideal A), TopologicalRing.Ideal.IsIdealOfDefinition I →
      @Algebra.NaiveRigFlat (completedPrincipalLocalization I f) _
        (I.map (completedPrincipalLocalization.of I f))
        (completedPrincipalLocalization (I.map φ) (φ f)) _
        (completedPrincipalLocalization.map φ I f).toAlgebra

namespace RigFlat

/-- The identity of an adic Noetherian topological ring is rig-flat. -/
instance id {A : Type u} [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsAdicRing A] [IsNoetherianRing A] :
    RigFlat (RingHom.id A) :=
  sorry

/-- Rig-flatness unpacks as continuity, adicity, topological finite type, and
naive rig-flatness of every completed principal localization. -/
theorem iff (φ : A →+* B) :
    RigFlat φ ↔
      Continuous φ ∧ φ.IsAdicHom ∧ φ.TopologicallyFiniteType ∧
        ∀ (f : A) (I : Ideal A), TopologicalRing.Ideal.IsIdealOfDefinition I →
          @Algebra.NaiveRigFlat (completedPrincipalLocalization I f) _
            (I.map (completedPrincipalLocalization.of I f))
            (completedPrincipalLocalization (I.map φ) (φ f)) _
            (completedPrincipalLocalization.map φ I f).toAlgebra :=
  ⟨fun h ↦ ⟨h.toContinuous, h.isAdicHom, h.topologicallyFiniteType,
      h.naive_completed⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- A rig-flat homomorphism is adic, topologically of finite type, and induces
naively rig-flat maps on completed principal localizations. -/
theorem spec (φ : A →+* B) [RigFlat φ] :
    Continuous φ ∧ φ.IsAdicHom ∧ φ.TopologicallyFiniteType ∧
      ∀ (f : A) (I : Ideal A), TopologicalRing.Ideal.IsIdealOfDefinition I →
        @Algebra.NaiveRigFlat (completedPrincipalLocalization I f) _
          (I.map (completedPrincipalLocalization.of I f))
          (completedPrincipalLocalization (I.map φ) (φ f)) _
          (completedPrincipalLocalization.map φ I f).toAlgebra :=
  (RigFlat.iff φ).mp inferInstance

/-- Setting `f = 1` in the definition, every rig-flat homomorphism is naively
rig-flat. -/
theorem toNaive (φ : A →+* B) [RigFlat φ] : NaiveRigFlat φ := sorry

/-- Rig-flatness descends across a commutative square with `A →+* A'` flat and
`B →+* B'` faithfully flat. -/
theorem of_faithfullyFlat_square
    {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B']
    [TopologicalRing.IsAdicRing A] [TopologicalRing.IsAdicRing B]
    [TopologicalRing.IsAdicRing A'] [TopologicalRing.IsAdicRing B']
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing A'] [IsNoetherianRing B']
    (φ : A →+* B) (φ' : A' →+* B') (fA : A →+* A') (fB : B →+* B')
    (h_comm : φ'.comp fA = fB.comp φ)
    (hφ_adic : φ.IsAdicHom) (hφ'_adic : φ'.IsAdicHom)
    (hfA_adic : fA.IsAdicHom) (hfB_adic : fB.IsAdicHom)
    (hφ_tft : φ.TopologicallyFiniteType) (hφ'_tft : φ'.TopologicallyFiniteType)
    (hfA_tft : fA.TopologicallyFiniteType) (hfB_tft : fB.TopologicallyFiniteType)
    (hfA_flat : fA.Flat) (hfB_fflat : fB.FaithfullyFlat) (hφ' : RigFlat φ') :
    RigFlat φ :=
  sorry

end RigFlat

end RingHom
