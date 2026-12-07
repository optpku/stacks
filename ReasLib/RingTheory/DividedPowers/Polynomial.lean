module

public import ReasLib.RingTheory.DividedPowers.Polynomial.Canonical
public import ReasLib.RingTheory.DividedPowers.Polynomial.Lift

@[expose] public section

/-!
# Finite-subset colimits of divided-power polynomial algebras

This file re-exports the canonical divided-power structure and universal lift, constructs the
finite-subset colimit presentation, and provides the `DPPolynomial.Finite` specialization.
-/

noncomputable section

open DividedPowers

universe u v w x

namespace DPPolynomial

namespace FiniteSubset

section

variable (A : Type u) [CommSemiring A] {ι : Type v}

/-- The divided-power polynomial algebra on the variables in a finite subset `E`. -/
abbrev Ring (E : Finset ι) : Type (max u v) := DPPolynomial A E

/-- The inclusion of the subtype associated with `E ⊆ F`. -/
def inclusion {E F : Finset ι} (h : E ⊆ F) : E → F :=
  fun e ↦ ⟨e, h e.property⟩

/-- The linear map between free variable modules induced by `E ⊆ F`. -/
abbrev linearMap {E F : Finset ι} (h : E ⊆ F) : (E →₀ A) →ₗ[A] (F →₀ A) :=
  Finsupp.lmapDomain A A (inclusion h)

/-- The transition map between finite-subset divided-power polynomial algebras. -/
noncomputable def map {E F : Finset ι} (h : E ⊆ F) : Ring A E →ₐ[A] Ring A F :=
  DPPolynomial.rename A (inclusion h)

/-- The canonical map from the divided-power polynomial algebra on `E` to the algebra on all
variables indexed by `ι`. -/
noncomputable def toIndexed (E : Finset ι) : Ring A E →ₐ[A] DPPolynomial A ι :=
  DPPolynomial.rename A (fun e : E ↦ e.1)

/-- The transition map associated with a reflexive finite-subset inclusion is the identity. -/
@[simp]
theorem map_refl (E : Finset ι) :
    map A (le_refl E) = AlgHom.id A (Ring A E) := sorry

/-- Finite-subset transition maps compose according to transitivity of inclusion. -/
theorem map_trans {E F G : Finset ι} (hEF : E ⊆ F) (hFG : F ⊆ G) :
    map A (hEF.trans hFG) = (map A hFG).comp (map A hEF) := sorry

/-- The canonical map to the indexed algebra sends each finite-subset variable to the variable
with the same underlying index. -/
@[simp]
theorem toIndexed_X (E : Finset ι) (e : E) :
    toIndexed A E (DPPolynomial.X A e) = DPPolynomial.X A e.1 := sorry

/-- The finite-subset transition map sends each formal divided power along the inclusion of free
variable modules. -/
@[simp]
theorem map_apply_dp {E F : Finset ι} (h : E ⊆ F) (n : ℕ) (m : E →₀ A) :
    map A h (DividedPowerAlgebra.dp A n m) =
      DividedPowerAlgebra.dp A n (linearMap A h m) := sorry

/-- The maps from finite subsets into the indexed algebra commute with finite-subset transition
maps. -/
theorem toIndexed_comp_map {E F : Finset ι} (h : E ⊆ F) :
    (toIndexed A F).comp (map A h) = toIndexed A E := sorry

/-- The finite-subset transition map is uniquely characterized by its values on all formal
divided powers. -/
@[stacks 07H6 "finite-subset transition for divided-power polynomials"]
theorem existsUnique_map {E F : Finset ι} (h : E ⊆ F) :
    ∃! φ : Ring A E →ₐ[A] Ring A F,
      ∀ (n : ℕ) (m : E →₀ A),
        φ (DividedPowerAlgebra.dp A n m) =
          DividedPowerAlgebra.dp A n (linearMap A h m) := sorry

variable {B : Type x} [CommSemiring B] [Algebra A B]

/-- Compatibility of a family of maps from the finite-subset divided-power polynomial
algebras. -/
def IsCompatible (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B) : Prop :=
  ∀ (E F : Finset ι) (h : E ⊆ F), (φ F).comp (map A h) = φ E

/-- The compatibility predicate unfolds to commutation with every finite-subset transition. -/
theorem isCompatible_iff {φ : ∀ E : Finset ι, Ring A E →ₐ[A] B} :
    IsCompatible A φ ↔
      ∀ (E F : Finset ι) (h : E ⊆ F), (φ F).comp (map A h) = φ E := sorry

/-- Restricting a finitely supported vector to its support and then mapping it into the indexed
divided-power polynomial algebra recovers its formal divided power. -/
@[simp]
theorem toIndexed_dp_support (n : ℕ) (m : ι →₀ A) :
    toIndexed A m.support
        (DividedPowerAlgebra.dp A n
          (m.subtypeDomain fun i ↦ i ∈ m.support)) =
      DividedPowerAlgebra.dp A n m := sorry

/-- The value assigned by a finite-subset cocone to a formal divided power.  It is computed at
the support of the finitely supported vector, so the construction makes no choice of a finite
stage. -/
def descValue (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (nm : ℕ × (ι →₀ A)) : B :=
  φ nm.2.support
    (DividedPowerAlgebra.dp A nm.1
      (nm.2.subtypeDomain fun i ↦ i ∈ nm.2.support))

/-- The finite-support value of a zeroth formal divided power is one. -/
theorem descValue_zero (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B) (m : ι →₀ A) :
    descValue A φ (0, m) = 1 := sorry

/-- For a compatible cocone, finite-support values respect scalar multiplication. -/
theorem descValue_smul (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) (n : ℕ) (r : A) (m : ι →₀ A) :
    descValue A φ (n, r • m) = r ^ n • descValue A φ (n, m) := sorry

/-- Finite-support values satisfy the multiplication relation for formal divided powers. -/
theorem descValue_mul (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (n p : ℕ) (m : ι →₀ A) :
    descValue A φ (n, m) * descValue A φ (p, m) =
      (n + p).choose n • descValue A φ (n + p, m) := sorry

/-- For a compatible cocone, finite-support values satisfy the addition relation for formal
divided powers. -/
theorem descValue_add (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) (n : ℕ) (m m' : ι →₀ A) :
    descValue A φ (n, m + m') =
      (Finset.antidiagonal n).sum fun k ↦
        descValue A φ (k.1, m) * descValue A φ (k.2, m') := sorry

/-- A finite-support value may be computed in any finite stage containing the support. -/
theorem descValue_eq_of_support_subset
    (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B) (hφ : IsCompatible A φ)
    (n : ℕ) (m : ι →₀ A) {E : Finset ι} (hm : m.support ⊆ E) :
    descValue A φ (n, m) =
      φ E
        (DividedPowerAlgebra.dp A n
          (m.subtypeDomain fun i ↦ i ∈ E)) := sorry

/-- The explicit map from indexed divided-power polynomials induced by a compatible family of
finite-subset maps. -/
@[stacks 07H6 "explicit finite-subset descent map"]
noncomputable def desc (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) : DPPolynomial A ι →ₐ[A] B :=
  DividedPowerAlgebra.lift' (f := descValue A φ)
    (descValue_zero A φ) (descValue_smul A φ hφ)
    (descValue_mul A φ) (descValue_add A φ hφ)

/-- A map from the indexed divided-power polynomial algebra descends a compatible family on all
finite subsets. -/
def IsDesc (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (g : DPPolynomial A ι →ₐ[A] B) : Prop :=
  ∀ E : Finset ι, g.comp (toIndexed A E) = φ E

/-- The descent predicate unfolds to agreement after every canonical finite-subset map. -/
theorem isDesc_iff {φ : ∀ E : Finset ι, Ring A E →ₐ[A] B}
    {g : DPPolynomial A ι →ₐ[A] B} :
    IsDesc A φ g ↔ ∀ E : Finset ι, g.comp (toIndexed A E) = φ E := sorry

/-- The explicit descended map sends a formal divided power to its finite-support value. -/
@[simp]
theorem desc_apply_dp (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) (n : ℕ) (m : ι →₀ A) :
    desc A φ hφ (DividedPowerAlgebra.dp A n m) = descValue A φ (n, m) := sorry

/-- The explicit descended map agrees with the compatible family at every finite stage. -/
theorem desc_isDesc (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) :
    IsDesc A φ (desc A φ hφ) := sorry

/-- The explicit descended map restricts to the given map at each finite stage. -/
@[simp]
theorem desc_comp_toIndexed (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) (E : Finset ι) :
    (desc A φ hφ).comp (toIndexed A E) = φ E := sorry

/-- Every map agreeing with a compatible finite-subset family is the explicit descended map. -/
theorem desc_unique (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) (g : DPPolynomial A ι →ₐ[A] B)
    (hg : IsDesc A φ g) :
    g = desc A φ hφ := sorry

/-- The indexed divided-power polynomial algebra is the colimit of its finite-subset
subalgebras, expressed by its reusable `AlgHom` universal property. -/
@[stacks 07H6 "finite-subset colimit presentation of divided-power polynomials"]
theorem existsUnique_desc (φ : ∀ E : Finset ι, Ring A E →ₐ[A] B)
    (hφ : IsCompatible A φ) :
    ∃! g : DPPolynomial A ι →ₐ[A] B, IsDesc A φ g := sorry

end

section CategoricalColimit

open CategoryTheory CategoryTheory.Limits

variable (A : Type u) [CommRing A] {ι : Type v}

namespace Diagram

/-- The identity law for the finite-subset diagram in `CommAlgCat A`. -/
theorem map_id (E : Finset ι) :
    CommAlgCat.ofHom (map A (leOfHom (𝟙 E))) =
      𝟙 (CommAlgCat.of A (Ring A E)) := sorry

/-- The composition law for the finite-subset diagram in `CommAlgCat A`. -/
theorem map_comp {E F G : Finset ι} (f : E ⟶ F) (g : F ⟶ G) :
    CommAlgCat.ofHom (map A (leOfHom (f ≫ g))) =
      CommAlgCat.ofHom (map A (leOfHom f)) ≫
        CommAlgCat.ofHom (map A (leOfHom g)) := sorry

end Diagram

/-- The diagram of divided-power polynomial algebras on finite subsets of variables. -/
noncomputable abbrev diagram : Finset ι ⥤ CommAlgCat.{max u v} A where
  obj E := CommAlgCat.of A (Ring A E)
  map f := CommAlgCat.ofHom (map A (leOfHom f))
  map_id := Diagram.map_id A
  map_comp := Diagram.map_comp A

namespace Diagram

/-- Naturality of the finite-stage maps into the indexed divided-power polynomial algebra. -/
theorem naturality {E F : Finset ι} (f : E ⟶ F) :
    (diagram (ι := ι) A).map f ≫ CommAlgCat.ofHom (toIndexed A F) =
      CommAlgCat.ofHom (toIndexed A E) ≫
        ((Functor.const (Finset ι)).obj
          (CommAlgCat.of A (DPPolynomial A ι))).map f := sorry

end Diagram

/-- The canonical cocone from finite-subset divided-power polynomials to the indexed algebra. -/
noncomputable def cocone : Cocone (diagram (ι := ι) A) where
  pt := CommAlgCat.of A (DPPolynomial A ι)
  ι :=
    { app E := CommAlgCat.ofHom (toIndexed A E)
      naturality := fun {E F} f ↦ Diagram.naturality (ι := ι) A (E := E) (F := F) f }

/-- The algebra map represented by a leg of an arbitrary finite-subset cocone. -/
def coconeMap (s : Cocone (diagram (ι := ι) A)) (E : Finset ι) :
    Ring A E →ₐ[A] s.pt :=
  (s.ι.app E).hom

/-- Every cocone on the finite-subset diagram gives a compatible family of algebra maps. -/
theorem coconeMap_isCompatible (s : Cocone (diagram (ι := ι) A)) :
    IsCompatible A (coconeMap A s) := sorry

/-- The explicit morphism from the indexed algebra to the point of a finite-subset cocone. -/
noncomputable def colimitDesc (s : Cocone (diagram (ι := ι) A)) :
    (cocone (ι := ι) A).pt ⟶ s.pt :=
  CommAlgCat.ofHom
    (desc A (coconeMap A s)
      (coconeMap_isCompatible (ι := ι) A s))

/-- The explicit colimit morphism agrees with the supplied cocone at every finite stage. -/
@[simp]
theorem colimitDesc_fac (s : Cocone (diagram (ι := ι) A)) (E : Finset ι) :
    (cocone (ι := ι) A).ι.app E ≫ colimitDesc (ι := ι) A s =
      s.ι.app E := sorry

/-- A morphism out of the indexed algebra is determined by its values on all finite stages. -/
theorem colimitDesc_unique (s : Cocone (diagram (ι := ι) A))
    (m : (cocone (ι := ι) A).pt ⟶ s.pt)
    (hm : ∀ E : Finset ι, (cocone (ι := ι) A).ι.app E ≫ m = s.ι.app E) :
    m = colimitDesc (ι := ι) A s := sorry

/-- The indexed divided-power polynomial algebra is the colimit in `CommAlgCat A` of its
finite-subset polynomial algebras. -/
@[stacks 07H6 "categorical finite-subset colimit of divided-power polynomials"]
noncomputable def isColimit : IsColimit (cocone (ι := ι) A) where
  desc := colimitDesc (ι := ι) A
  fac := colimitDesc_fac (ι := ι) A
  uniq := colimitDesc_unique (ι := ι) A

end CategoricalColimit

end FiniteSubset

namespace Finite

section

variable (A : Type u) [CommSemiring A] (n : ℕ)

/-- The divided-power polynomial algebra in `n` variables. -/
abbrev Ring : Type u := DPPolynomial A (Fin n)

/-- The variable with index `i : Fin n` in the finite divided-power polynomial algebra. -/
abbrev X {n : ℕ} (i : Fin n) : Ring A n := DPPolynomial.X A i

/-- The `m`th formal divided power of the variable with index `i : Fin n`. -/
abbrev dp {n : ℕ} (m : ℕ) (i : Fin n) : Ring A n := DPPolynomial.dp A m i

/-- The positive ideal in the finite divided-power polynomial algebra. -/
abbrev positiveIdeal : Ideal (Ring A n) := DPPolynomial.positiveIdeal A (Fin n)

/-- The base ideal extended by the positive ideal in the finite divided-power polynomial
algebra. -/
abbrev ideal (I : Ideal A) : Ideal (Ring A n) := DPPolynomial.ideal A (Fin n) I

end

section

variable {A : Type u} [CommSemiring A] {n : ℕ} {I : Ideal A} {γ : DividedPowers I}
variable {C : Type w} [CommSemiring C] {K : Ideal C} {ε : DividedPowers K}

/-- The finite-variable specialization of the canonical divided-power condition. -/
abbrev IsCanonical (γ : DividedPowers I) (δ : DividedPowers (ideal A n I)) : Prop :=
  DPPolynomial.IsCanonical γ δ

/-- The explicit canonical divided-power structure on a finite divided-power polynomial
ideal. -/
@[stacks 07H5 "finite canonical divided-power structure data"]
noncomputable abbrev dividedPowers (γ : DividedPowers I) :
    DividedPowers (ideal A n I) :=
  DPPolynomial.dividedPowers γ

/-- The finite canonical divided-power structure satisfies the canonical specification. -/
theorem dividedPowers_isCanonical (γ : DividedPowers I) :
    IsCanonical (n := n) γ (dividedPowers (n := n) γ) := sorry

/-- A finite-variable divided-power structure is canonical exactly when it equals the explicit
canonical structure. -/
theorem isCanonical_iff_eq_dividedPowers (γ : DividedPowers I)
    {δ : DividedPowers (ideal A n I)} :
    IsCanonical γ δ ↔ δ = dividedPowers γ := sorry

/-- The finite-variable specialization of the explicit divided-power polynomial lift. -/
noncomputable abbrev lift (f : DPMorphism γ ε) (x : Fin n → K) : Ring A n →+* C :=
  DPPolynomial.lift f x

/-- The finite-variable canonical bundled divided-power polynomial lift. -/
noncomputable abbrev dpLift (f : DPMorphism γ ε) (x : Fin n → K) :
    DPMorphism (dividedPowers (n := n) γ) ε :=
  DPPolynomial.dpLift f x

/-- The finite-variable specialization of the lift specification. -/
abbrev IsLift (δ : DividedPowers (ideal A n I))
    (f : DPMorphism γ ε) (x : Fin n → K) (φ : Ring A n →+* C) : Prop :=
  DPPolynomial.IsLift δ f x φ

/-- There is a unique canonical divided-power structure on the finite divided-power polynomial
ideal. -/
@[stacks 07H5 "finite divided-power polynomial structure"]
theorem existsUnique_dividedPowers (γ : DividedPowers I) :
    ∃! δ : DividedPowers (ideal A n I), IsCanonical γ δ := sorry

/-- The finite canonical bundled lift is characterized uniquely by the base map and the values
of the variables. -/
theorem existsUnique_dpLift (f : DPMorphism γ ε) (x : Fin n → K) :
    ∃! φ : DPMorphism (dividedPowers γ) ε,
      φ.toRingHom.comp (algebraMap A (Ring A n)) = f.toRingHom ∧
        ∀ i : Fin n, φ (X A i) = x i := sorry

/-- The finite divided-power polynomial lift is characterized uniquely by the base map and the
values of the variables, using the explicit canonical source structure. -/
@[stacks 07H5 "finite divided-power polynomial universal property"]
theorem existsUnique_lift (f : DPMorphism γ ε) (x : Fin n → K) :
    ∃! φ : Ring A n →+* C, IsLift (dividedPowers γ) f x φ := sorry

end

end Finite

end DPPolynomial
