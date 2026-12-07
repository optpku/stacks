module

public import ReasLib.CategoryTheory.Exact.Site

@[expose] public section

/-!
# The Canonical Exact Structure on an Abelian Category

Short exact sequences form the canonical exact structure on an abelian category.  Its admissible
monomorphisms and epimorphisms are precisely the ordinary monomorphisms and epimorphisms.  The
associated singleton-epimorphism pretopology is exposed separately as the source-facing site.
-/

open CategoryTheory Limits

universe u v

namespace CategoryTheory

namespace ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A short exact sequence in an abelian category is a kernel-cokernel pair. -/
theorem isKernelCokernelPair {S : ShortComplex A} (hS : S.ShortExact) :
    IsKernelCokernelPair S :=
  ⟨⟨hS.fIsKernel⟩, ⟨hS.gIsCokernel⟩⟩

end ShortComplex.ShortExact

namespace ExactStructure

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- For the class of short exact sequences, admissible monomorphisms are exactly ordinary
monomorphisms. -/
theorem isAdmissibleMono_shortExact_iff {X Y : A} (i : X ⟶ Y) :
    IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) i ↔ Mono i := by
  constructor
  · rintro ⟨Z, p, w, hS⟩
    exact hS.mono_f
  · intro hi
    letI : Mono i := hi
    refine ⟨cokernel i, cokernel.π i, cokernel.condition i, ?_⟩
    exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
      inferInstance inferInstance

/-- For the class of short exact sequences, admissible epimorphisms are exactly ordinary
epimorphisms. -/
theorem isAdmissibleEpi_shortExact_iff {X Y : A} (p : X ⟶ Y) :
    IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) p ↔ Epi p := by
  constructor
  · rintro ⟨X, i, w, hS⟩
    exact hS.epi_g
  · intro hp
    letI : Epi p := hp
    refine ⟨kernel p, kernel.ι p, kernel.condition p, ?_⟩
    exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      inferInstance inferInstance

namespace ofAbelian

/-- Short exactness is invariant under isomorphisms of short complexes. -/
theorem ofIso {S T : ShortComplex A} (e : S ≅ T) :
    S.ShortExact → T.ShortExact := ShortComplex.shortExact_of_iso e

/-- Identities are admissible monomorphisms for the short-exact-sequence structure. -/
theorem id_admissibleMono (X : A) :
    IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) (𝟙 X) :=
  (isAdmissibleMono_shortExact_iff (𝟙 X)).2 inferInstance

/-- Identities are admissible epimorphisms for the short-exact-sequence structure. -/
theorem id_admissibleEpi (X : A) :
    IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) (𝟙 X) :=
  (isAdmissibleEpi_shortExact_iff (𝟙 X)).2 inferInstance

/-- Admissible monomorphisms for the short-exact-sequence structure are closed under
composition. -/
theorem comp_admissibleMono {X Y Z : A} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) i)
    (hj : IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) j) :
    IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) (i ≫ j) := by
  apply (isAdmissibleMono_shortExact_iff (i ≫ j)).2
  letI : Mono i := (isAdmissibleMono_shortExact_iff i).1 hi
  letI : Mono j := (isAdmissibleMono_shortExact_iff j).1 hj
  infer_instance

/-- Admissible epimorphisms for the short-exact-sequence structure are closed under
composition. -/
theorem comp_admissibleEpi {X Y Z : A} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) p)
    (hq : IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) q) :
    IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) (p ≫ q) := by
  apply (isAdmissibleEpi_shortExact_iff (p ≫ q)).2
  letI : Epi p := (isAdmissibleEpi_shortExact_iff p).1 hp
  letI : Epi q := (isAdmissibleEpi_shortExact_iff q).1 hq
  infer_instance

/-- Pushouts preserve admissible monomorphisms for the short-exact-sequence structure. -/
theorem pushout_admissibleMono {X Y X' : A} (i : X ⟶ Y) (f : X ⟶ X')
    (hi : IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) i) :
    ∃ (_ : HasPushout i f),
      IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) (pushout.inr i f) := by
  letI : Mono i := (isAdmissibleMono_shortExact_iff i).1 hi
  letI : HasPushout i f := by infer_instance
  refine ⟨inferInstance, ?_⟩
  apply (isAdmissibleMono_shortExact_iff (pushout.inr i f)).2
  infer_instance

/-- Pullbacks preserve admissible epimorphisms for the short-exact-sequence structure. -/
theorem pullback_admissibleEpi {Y Z Z' : A} (p : Y ⟶ Z) (f : Z' ⟶ Z)
    (hp : IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) p) :
    ∃ (_ : HasPullback p f),
      IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) (pullback.snd p f) := by
  letI : Epi p := (isAdmissibleEpi_shortExact_iff p).1 hp
  letI : HasPullback p f := by infer_instance
  refine ⟨inferInstance, ?_⟩
  apply (isAdmissibleEpi_shortExact_iff (pullback.snd p f)).2
  infer_instance

end ofAbelian

/-- The canonical exact structure on an abelian category, with short exact sequences as its
admissible kernel-cokernel pairs. -/
@[stacks 05PM "canonical exact structure"]
def ofAbelian (A : Type u) [Category.{v} A] [Abelian A] : ExactStructure A where
  admissible := {S | S.ShortExact}
  isKernelCokernelPair := ShortComplex.ShortExact.isKernelCokernelPair
  ofIso := ofAbelian.ofIso
  id_admissibleMono := ofAbelian.id_admissibleMono
  id_admissibleEpi := ofAbelian.id_admissibleEpi
  comp_admissibleMono := ofAbelian.comp_admissibleMono
  comp_admissibleEpi := ofAbelian.comp_admissibleEpi
  pushout_admissibleMono := ofAbelian.pushout_admissibleMono
  pullback_admissibleEpi := ofAbelian.pullback_admissibleEpi

/-- Admissibility in the canonical abelian exact structure is short exactness. -/
theorem ofAbelian_admissible_iff (S : ShortComplex A) :
    (ofAbelian A).admissible S ↔ S.ShortExact := Iff.rfl

/-- Admissible monomorphisms in the canonical abelian exact structure are ordinary
monomorphisms. -/
theorem ofAbelian_admissibleMono_iff {X Y : A} (i : X ⟶ Y) :
    (ofAbelian A).AdmissibleMono i ↔ Mono i := by
  change IsAdmissibleMono ({S : ShortComplex A | S.ShortExact}) i ↔ Mono i
  exact isAdmissibleMono_shortExact_iff i

/-- Admissible epimorphisms in the canonical abelian exact structure are ordinary
epimorphisms. -/
theorem ofAbelian_admissibleEpi_iff {X Y : A} (p : X ⟶ Y) :
    (ofAbelian A).AdmissibleEpi p ↔ Epi p := by
  change IsAdmissibleEpi ({S : ShortComplex A | S.ShortExact}) p ↔ Epi p
  exact isAdmissibleEpi_shortExact_iff p

end ExactStructure

namespace Abelian

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Lemma 19.9.1 (05PM): the pretopology on an abelian category whose covering presieves are
single epimorphisms. -/
@[stacks 05PM]
abbrev epiPretopology : Pretopology A :=
  (ExactStructure.ofAbelian A).singletonAdmissibleEpiPretopology

/-- The Grothendieck topology generated by singleton epimorphisms in an abelian category. -/
abbrev epiTopology : GrothendieckTopology A :=
  (ExactStructure.ofAbelian A).topology

/-- A presieve covers for `epiPretopology A` exactly when it consists of one epimorphism. -/
theorem mem_epiPretopology_iff {X : A} {S : Presieve X} :
    S ∈ epiPretopology A X ↔
      ∃ (Y : A) (p : Y ⟶ X), Epi p ∧ S = Presieve.singleton p := by
  change S ∈ ExactStructure.singletonAdmissibleEpiPretopology (ExactStructure.ofAbelian A) X ↔ _
  rw [ExactStructure.mem_singletonAdmissibleEpiPretopology_iff]
  simp only [ExactStructure.ofAbelian_admissibleEpi_iff]

/-- The pretopology and coverage presentations of the epimorphism topology agree. -/
theorem epiPretopology_toGrothendieck :
    (epiPretopology A).toGrothendieck = epiTopology A :=
  ExactStructure.singletonAdmissibleEpiPretopology_toGrothendieck (ExactStructure.ofAbelian A)

end Abelian

end CategoryTheory
