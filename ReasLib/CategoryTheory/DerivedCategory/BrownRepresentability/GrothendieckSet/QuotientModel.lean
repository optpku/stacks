module

public import ReasLib.CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckFactorization
public import ReasLib.CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckSet
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.Logic.Small.Set
public import Mathlib.SetTheory.Cardinal.Basic
public import ReasLib.CategoryTheory.Subobject.Cardinal
public import ReasLib.CategoryTheory.Abelian.SeparatorCoproduct.Refinement
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.Limit.CountableCoproduct
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Quotient models for Grothendieck derived categories

For a fixed object `P`, a model consists of subobjects `R n` of `P` and
differentials between the actual quotient objects `cokernel (R n).arrow`.
Thus the models form a small type even when the ambient object type is large.
Their images in the derived category form a small set, with the uniform
termwise bound `#(Subobject P)` for the size used in Stacks.

The bounded subfamily at an index type `I` has term sizes at most `#I`, with
all universe lifts explicit. The coverage theorem below proves that every
complex with this termwise bound is isomorphic to an encoded model. Establishing
a bound with the Brown detection and countable-factorization properties requires
the additional bounded-subcomplex arguments.

For a Grothendieck category we apply this construction to the coproduct of a
specified number of copies of mathlib's separator. The parameter `I` controls
the presentation size; no Brown detecting or factorization property is assumed
as a field of the models.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe s w v u

namespace CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckSet

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The fixed representative of the quotient by a relation subobject. -/
abbrev quotientObject {P : A} (R : Subobject P) : A :=
  cokernel R.arrow

/-- The comparison is anchored to the given presentation map. -/
def quotientComparison {P M : A} (p : P ⟶ M) :
    quotientObject (kernelSubobject p) ⟶ M :=
  cokernel.desc _ p (kernelSubobject_arrow_comp p)

@[reassoc (attr := simp)]
theorem quotientComparison_π {P M : A} (p : P ⟶ M) :
    cokernel.π (kernelSubobject p).arrow ≫ quotientComparison p = p :=
  cokernel.π_desc _ _ _

/-- The presentation equation uniquely determines the comparison map. -/
theorem quotientComparison_unique {P M : A} (p : P ⟶ M)
    (f : quotientObject (kernelSubobject p) ⟶ M)
    (hf : cokernel.π (kernelSubobject p).arrow ≫ f = p) :
    f = quotientComparison p := by
  apply (cancel_epi (cokernel.π (kernelSubobject p).arrow)).1
  simpa using hf

/-- An epimorphism is a cokernel of its kernel. The inverse is the actual
cokernel descent through the specified presentation map. -/
def quotientComparisonInv {P M : A} (p : P ⟶ M) [Epi p] :
    M ⟶ quotientObject (kernelSubobject p) :=
  Abelian.epiDesc p (cokernel.π (kernelSubobject p).arrow) (by
    rw [← kernelSubobject_arrow' p, Category.assoc, cokernel.condition, comp_zero])

@[reassoc (attr := simp)]
theorem comp_quotientComparisonInv {P M : A} (p : P ⟶ M) [Epi p] :
    p ≫ quotientComparisonInv p = cokernel.π (kernelSubobject p).arrow :=
  Abelian.comp_epiDesc _ _ _

/-- The canonical isomorphism between a presented object and the quotient by
the kernel of that very presentation. Both maps are explicit. -/
def quotientIso {P M : A} (p : P ⟶ M) [Epi p] :
    quotientObject (kernelSubobject p) ≅ M where
  hom := quotientComparison p
  inv := quotientComparisonInv p
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (kernelSubobject p).arrow)).1
    simp
  inv_hom_id := by
    apply (cancel_epi p).1
    simp

/-- Differential data on a fixed family of quotient objects. Only the two
complex laws are proof fields. -/
def Differentials {P : A} (R : ℤ → Subobject P) :=
  { d : ∀ i j : ℤ, quotientObject (R i) ⟶ quotientObject (R j) //
    (∀ i j, ¬ (ComplexShape.up ℤ).Rel i j → d i j = 0) ∧
      (∀ i j k, (ComplexShape.up ℤ).Rel i j →
        (ComplexShape.up ℤ).Rel j k → d i j ≫ d j k = 0) }

/-- Codes for complexes whose terms are the specified quotients of `P`. -/
abbrev Model (P : A) :=
  Σ R : ℤ → Subobject P, Differentials R

/-- Interpretation of a model; no representative complex is selected. -/
def modelComplex {P : A} (K : Model P) : CochainComplex A ℤ where
  X n := quotientObject (K.1 n)
  d := K.2.1
  shape := K.2.2.1
  d_comp_d' := K.2.2.2

@[simp]
theorem modelComplex_X {P : A} (K : Model P) (n : ℤ) :
    (modelComplex K).X n = cokernel (K.1 n).arrow := rfl

/-- Every term of every model has the same, explicit Stacks size bound. -/
theorem modelComplex_subobjectCardinal_le {P : A} (K : Model P) (n : ℤ) :
    Cardinal.mk (Subobject ((modelComplex K).X n)) ≤ Cardinal.mk (Subobject P) := by
  change Cardinal.mk (Subobject (cokernel (K.1 n).arrow)) ≤ Cardinal.mk (Subobject P)
  exact Subobject.cardinalMk_le_of_epi (cokernel.π (K.1 n).arrow)

/-- Encode an actually presented complex, transporting its differentials
along the canonical quotient comparisons. -/
def modelOfEpis {P : A} (K : CochainComplex A ℤ) (p : ∀ n : ℤ, P ⟶ K.X n)
    [∀ n : ℤ, Epi (p n)] : Model P :=
  ⟨fun n ↦ kernelSubobject (p n),
    ⟨fun i j ↦ (quotientIso (p i)).hom ≫ K.d i j ≫ (quotientIso (p j)).inv,
      ⟨by
        intro i j hij
        change (quotientIso (p i)).hom ≫ K.d i j ≫ (quotientIso (p j)).inv = 0
        simp [K.shape i j hij],
        by
        intro i j k _ _
        change ((quotientIso (p i)).hom ≫ K.d i j ≫ (quotientIso (p j)).inv) ≫
          ((quotientIso (p j)).hom ≫ K.d j k ≫ (quotientIso (p k)).inv) = 0
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (K.d i j), K.d_comp_d]
        simp⟩⟩⟩

/-- The encoded complex recovers the given complex. This is induced by its
specified epimorphisms, rather than an arbitrarily supplied isomorphism. -/
def modelOfEpisIso {P : A} (K : CochainComplex A ℤ) (p : ∀ n : ℤ, P ⟶ K.X n)
    [∀ n : ℤ, Epi (p n)] : modelComplex (modelOfEpis K p) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ quotientIso (p n)) (by
    intro i j _
    dsimp [modelComplex, modelOfEpis]
    simp)

/-- Maps between two presentations are transported by their canonical
comparisons. This makes degreewise encoding compatible with transition maps. -/
def modelOfEpisMap {P : A} {K L : CochainComplex A ℤ}
    (p : ∀ n : ℤ, P ⟶ K.X n) (q : ∀ n : ℤ, P ⟶ L.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] (f : K ⟶ L) :
    modelComplex (modelOfEpis K p) ⟶ modelComplex (modelOfEpis L q) :=
  (modelOfEpisIso K p).hom ≫ f ≫ (modelOfEpisIso L q).inv

@[reassoc (attr := simp)]
theorem modelOfEpisMap_comparison {P : A} {K L : CochainComplex A ℤ}
    (p : ∀ n : ℤ, P ⟶ K.X n) (q : ∀ n : ℤ, P ⟶ L.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] (f : K ⟶ L) :
    modelOfEpisMap p q f ≫ (modelOfEpisIso L q).hom =
      (modelOfEpisIso K p).hom ≫ f := by
  simp [modelOfEpisMap]

@[simp]
theorem modelOfEpisMap_id {P : A} {K : CochainComplex A ℤ}
    (p : ∀ n : ℤ, P ⟶ K.X n) [∀ n : ℤ, Epi (p n)] :
    modelOfEpisMap p p (𝟙 K) = 𝟙 _ := by
  simp [modelOfEpisMap]

@[simp]
theorem modelOfEpisMap_comp {P : A} {K L M : CochainComplex A ℤ}
    (p : ∀ n : ℤ, P ⟶ K.X n) (q : ∀ n : ℤ, P ⟶ L.X n)
    (r : ∀ n : ℤ, P ⟶ M.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] [∀ n : ℤ, Epi (r n)]
    (f : K ⟶ L) (g : L ⟶ M) :
    modelOfEpisMap p r (f ≫ g) = modelOfEpisMap p q f ≫ modelOfEpisMap q r g := by
  simp [modelOfEpisMap]

/-- Different termwise presentations of the same complex have a canonical
comparison induced by their maps to that complex. -/
def changePresentationIso {P : A} (K : CochainComplex A ℤ)
    (p q : ∀ n : ℤ, P ⟶ K.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] :
    modelComplex (modelOfEpis K p) ≅ modelComplex (modelOfEpis K q) :=
  modelOfEpisIso K p ≪≫ (modelOfEpisIso K q).symm

@[reassoc (attr := simp)]
theorem changePresentationIso_comparison {P : A} (K : CochainComplex A ℤ)
    (p q : ∀ n : ℤ, P ⟶ K.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] :
    (changePresentationIso K p q).hom ≫ (modelOfEpisIso K q).hom =
      (modelOfEpisIso K p).hom := by
  simp [changePresentationIso]

@[reassoc (attr := simp)]
theorem changePresentationIso_cocycle {P : A} (K : CochainComplex A ℤ)
    (p q r : ∀ n : ℤ, P ⟶ K.X n)
    [∀ n : ℤ, Epi (p n)] [∀ n : ℤ, Epi (q n)] [∀ n : ℤ, Epi (r n)] :
    (changePresentationIso K p q).hom ≫ (changePresentationIso K q r).hom =
      (changePresentationIso K p r).hom := by
  simp [changePresentationIso]

/-- Restrict the explicit codes to a prescribed bound on the subobject
lattices of their terms. This does not include all ambient isomorphic copies. -/
abbrev BoundedModel (P : A) (I : Type s) :=
  { K : Model P // ∀ n : ℤ, Nonempty (Subobject ((modelComplex K).X n) ↪ I) }

/-- The embedding bound is precisely a Stacks subobject-cardinality bound;
the lifts record the two potentially different universes. -/
theorem boundedModel_size_le {P : A} {I : Type s} (K : BoundedModel P I) (n : ℤ) :
    Cardinal.lift.{s} (Cardinal.mk (Subobject ((modelComplex K.1).X n))) ≤
      Cardinal.lift.{max u v} (Cardinal.mk I) :=
  Cardinal.lift_mk_le'.2 (K.2 n)

section Small

variable [LocallySmall.{s} A]

/-- Smallness concerns codes for quotient representatives, not all isomorphic
copies of objects in the ambient category. -/
instance small_model (P : A) [Small.{s} (Subobject P)] : Small.{s} (Model P) := by
  unfold Model Differentials
  infer_instance

instance small_boundedModel (P : A) [Small.{s} (Subobject P)] (I : Type s) :
    Small.{s} (BoundedModel P I) := by
  infer_instance

end Small

section Derived

variable [HasDerivedCategory.{w} A]

/-- The actual derived object of a quotient model. -/
def modelObject {P : A} (K : Model P) : DerivedCategory A :=
  DerivedCategory.Q.obj (modelComplex K)

/-- The image of the explicit model type, without closing it under all
isomorphic copies. -/
def objects (P : A) : Set (DerivedCategory A) :=
  Set.range (fun K : Model P ↦ modelObject K)

/-- The derived image of the termwise bounded model codes. -/
def boundedObjects (P : A) (I : Type s) : Set (DerivedCategory A) :=
  Set.range (fun K : BoundedModel P I ↦ modelObject K.1)

instance small_objects [LocallySmall.{s} A] (P : A) [Small.{s} (Subobject P)] :
    Small.{s} (objects P) := by
  unfold objects
  infer_instance

instance small_boundedObjects [LocallySmall.{s} A]
    (P : A) [Small.{s} (Subobject P)] (I : Type s) : Small.{s} (boundedObjects P I) := by
  unfold boundedObjects
  infer_instance

/-- The Hom bound comes from the chosen derived localization universe. -/
theorem modelObject_hom_small {P : A} (K : Model P) (X : DerivedCategory A) :
    Small.{w} (modelObject K ⟶ X) := by
  infer_instance

/-- A member of the model set has a representative with the uniform term bound. -/
theorem bounded_representative {P : A} {X : DerivedCategory A} (hX : X ∈ objects P) :
    ∃ K : CochainComplex A ℤ,
      (∀ n : ℤ, Cardinal.mk (Subobject (K.X n)) ≤ Cardinal.mk (Subobject P)) ∧
        DerivedCategory.Q.obj K = X := by
  obtain ⟨K, rfl⟩ := hX
  exact ⟨modelComplex K, modelComplex_subobjectCardinal_le K, rfl⟩

/-- Every complex with the specified termwise presentations is covered by the
model family up to the canonical comparison isomorphism. -/
theorem exists_model_of_termwise_epi {P : A} (K : CochainComplex A ℤ)
    (p : ∀ n : ℤ, P ⟶ K.X n) [∀ n : ℤ, Epi (p n)] :
    ∃ E ∈ objects P, Nonempty (E ≅ DerivedCategory.Q.obj K) := by
  exact ⟨modelObject (modelOfEpis K p), ⟨modelOfEpis K p, rfl⟩,
    ⟨DerivedCategory.Q.mapIso (modelOfEpisIso K p)⟩⟩

end Derived

section Presentations

/-- Stacks' bounded-presentation argument, at a specified index type.
The test-family existence used here is fully proved; it is not the admitted
bounded-object essential-smallness theorem. -/
theorem exists_epi_from_fixed_coproduct [HasCoproducts.{s} A] (U : A) (hU : IsSeparator U)
    (M : A) (I : Type s) (hM : Nonempty (Subobject M ↪ I)) :
    ∃ p : (∐ fun _ : I ↦ U) ⟶ M, Epi p := by
  classical
  obtain ⟨e⟩ := hM
  letI : Small.{s} (Subobject M) := small_of_injective e.injective
  obtain ⟨F, hF⟩ := SeparatorEpi.exists_epi_map_of_isSeparator (U := U) (M := M) hU
  let e' : Shrink.{s} (Subobject M) ↪ I :=
    (equivShrink (Subobject M)).symm.toEmbedding.trans e
  let g : I → (U ⟶ M) := Function.extend e' F.component (fun _ ↦ 0)
  let p : (∐ fun _ : I ↦ U) ⟶ M := Sigma.desc g
  have hp : Sigma.map' e' (fun _ ↦ 𝟙 U) ≫ p = F.map := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp]
    dsimp only [p, SeparatorEpi.Family.map]
    rw [Sigma.ι_desc, Sigma.ι_desc]
    exact e'.injective.extend_apply F.component (fun _ ↦ 0) i
  letI := hF
  exact ⟨p, epi_of_epi_fac hp⟩

variable [IsGrothendieckAbelian.{s} A] [HasDerivedCategory.{w} A]

/-- Every complex with terms bounded by the specified index type has a
representative in the actual bounded model set for the separator coproduct. -/
theorem exists_bounded_model (K : CochainComplex A ℤ) (I : Type s)
    (hK : ∀ n : ℤ, Nonempty (Subobject (K.X n) ↪ I)) :
    ∃ E ∈ boundedObjects (∐ fun _ : I ↦ separator A) I,
      Nonempty (E ≅ DerivedCategory.Q.obj K) := by
  classical
  have hp (n : ℤ) : ∃ p : (∐ fun _ : I ↦ separator A) ⟶ K.X n, Epi p :=
    exists_epi_from_fixed_coproduct (separator A) (isSeparator_separator A) (K.X n) I (hK n)
  choose p hp using hp
  letI := hp
  have hb (n : ℤ) :
      Nonempty (Subobject ((modelComplex (modelOfEpis K p)).X n) ↪ I) := by
    obtain ⟨e⟩ := hK n
    exact ⟨(Subobject.mapIsoToOrderIso (quotientIso (p n))).toEquiv.toEmbedding.trans e⟩
  let m : BoundedModel (∐ fun _ : I ↦ separator A) I := ⟨modelOfEpis K p, hb⟩
  exact ⟨modelObject m.1, ⟨m, rfl⟩, ⟨DerivedCategory.Q.mapIso (modelOfEpisIso K p)⟩⟩

end Presentations

section Grothendieck

variable (A) [IsGrothendieckAbelian.{s} A] (I : Type s)

/-- The presentation object is a specified coproduct of the existing separator. -/
def presentationObject : A :=
  ∐ (fun _ : I ↦ separator A)

/-- An actual family of bounded quotient complexes for a Grothendieck category. -/
abbrev grothendieckModels :=
  BoundedModel (presentationObject A I) I

variable [HasDerivedCategory.{w} A]

/-- The derived set attached to this presentation size. No existence theorem is
used to select its members. -/
def grothendieckObjects : Set (DerivedCategory A) :=
  boundedObjects (presentationObject A I) I

theorem grothendieckObjects_small : Small.{s} (grothendieckObjects A I) := by
  unfold grothendieckObjects
  infer_instance

/-- The Hom universe and the universe of presentation indices are independent. -/
theorem grothendieckObjects_hom_small (E : grothendieckObjects A I)
    (X : DerivedCategory A) : Small.{w} (E.1 ⟶ X) := by
  infer_instance

/-- Every member is represented by a complex with the prescribed term-size
bound, in the same universe as the presentation index. -/
theorem grothendieckObjects_bounded {X : DerivedCategory A}
    (hX : X ∈ grothendieckObjects A I) :
    ∃ K : CochainComplex A ℤ,
      (∀ n : ℤ, Cardinal.lift.{s} (Cardinal.mk (Subobject (K.X n))) ≤
        Cardinal.lift.{max u v} (Cardinal.mk I)) ∧ DerivedCategory.Q.obj K = X := by
  obtain ⟨K, rfl⟩ := hX
  exact ⟨modelComplex K.1, boundedModel_size_le K, rfl⟩

/-- The actual small set covers exactly the derived objects which have a
representative with this termwise size bound. -/
theorem grothendieckObjects_covers_iff (X : DerivedCategory A) :
    (∃ E ∈ grothendieckObjects A I, Nonempty (E ≅ X)) ↔
      ∃ K : CochainComplex A ℤ,
        (∀ n : ℤ, Nonempty (Subobject (K.X n) ↪ I)) ∧
          Nonempty (DerivedCategory.Q.obj K ≅ X) := by
  constructor
  · rintro ⟨E, ⟨K, rfl⟩, hE⟩
    exact ⟨modelComplex K.1, K.2, hE⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    obtain ⟨E, hE, ⟨eE⟩⟩ := exists_bounded_model K I hK
    exact ⟨E, hE, ⟨eE ≪≫ e⟩⟩

end Grothendieck

section StrictBrown

variable [IsGrothendieckAbelian.{s} A]

open GrothendieckBoundedSubcomplex

/-- A fixed presentation object for all terms below the strict Brown cutoff. -/
def strictBrownPresentation : A :=
  presentationObject A (brownBound (separator A)).out

/-- Strictness is a property of explicit quotient codes, not an assumed
factorization or detection property. -/
abbrev StrictBrownModel :=
  { M : Model (strictBrownPresentation (A := A)) //
    ∀ n, Subobject.smallCardinal.{s} ((modelComplex M).X n) <
      brownBound (separator A) }

/-- Encode a specified presentation of a strictly bounded complex. -/
def strictBrownModelOfEpis (K : CochainComplex A ℤ)
    (p : ∀ n, strictBrownPresentation (A := A) ⟶ K.X n) [∀ n, Epi (p n)]
    (hK : ∀ n, Subobject.smallCardinal.{s} (K.X n) < brownBound (separator A)) :
    StrictBrownModel (A := A) :=
  ⟨modelOfEpis K p, fun n ↦
    (Subobject.smallCardinal_le_of_mono ((quotientIso (p n)).hom)).trans_lt (hK n)⟩

/-- The size estimate gives presentations; choices are eliminated only in this
existential proof, never in a data definition. -/
theorem exists_strictBrownModel (K : CochainComplex A ℤ)
    (hK : ∀ n, Subobject.smallCardinal.{s} (K.X n) < brownBound (separator A)) :
    ∃ M : StrictBrownModel (A := A), Nonempty (modelComplex M.1 ≅ K) := by
  classical
  have hp (n : ℤ) : ∃ p : strictBrownPresentation (A := A) ⟶ K.X n, Epi p := by
    apply exists_epi_from_fixed_coproduct (separator A) (isSeparator_separator A)
    have he : Nonempty (Shrink.{s} (Subobject (K.X n)) ↪
        (brownBound (separator A)).out) :=
      Cardinal.lift_mk_le'.mp (by simpa using (hK n).le)
    obtain ⟨e⟩ := he
    exact ⟨(equivShrink (Subobject (K.X n))).toEmbedding.trans e⟩
  choose p hp using hp
  letI := hp
  exact ⟨strictBrownModelOfEpis K p hK, ⟨modelOfEpisIso K p⟩⟩

variable [HasDerivedCategory.{w} A]

/-- The image of the strict codes. It does not include every isomorphic copy. -/
def strictBrownObjects : Set (DerivedCategory A) :=
  Set.range (fun M : StrictBrownModel (A := A) ↦ modelObject M.1)

theorem strictBrownObjects_small : Small.{s} (strictBrownObjects (A := A)) := by
  unfold strictBrownObjects
  infer_instance

/-- Stalk seeds are covered up to isomorphism; this does not assert equality
of the two sets of derived objects. -/
theorem seedObjects_covered_by_strictBrownObjects {E : DerivedCategory A}
    (hE : E ∈ seedObjects A) :
    ∃ F ∈ strictBrownObjects (A := A), Nonempty (F ≅ E) := by
  obtain ⟨⟨n, R⟩, rfl⟩ := hE
  obtain ⟨K, hK, heq⟩ := seedModelObject_bounded_lt A n R
  obtain ⟨M, ⟨e⟩⟩ := exists_strictBrownModel K hK
  exact ⟨modelObject M.1, ⟨M, rfl⟩, ⟨DerivedCategory.Q.mapIso e ≪≫ eqToIso heq⟩⟩

/-- Re-encoding a roof uses the canonical quotient comparison on both arrows. -/
def quotientRoofValue {P : A} {K Z L : CochainComplex A ℤ}
    (p : ∀ n, P ⟶ Z.X n) [∀ n, Epi (p n)] (a : Z ⟶ K) [QuasiIso a]
    (b : Z ⟶ L) : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L :=
  inv (DerivedCategory.Q.map ((modelOfEpisIso Z p).hom ≫ a)) ≫
    DerivedCategory.Q.map ((modelOfEpisIso Z p).hom ≫ b)

omit [IsGrothendieckAbelian.{s} A] in
/-- The encoded fraction represents exactly the original fraction. -/
theorem quotientRoofValue_modelOfEpis {P : A} {K Z L : CochainComplex A ℤ}
    (p : ∀ n, P ⟶ Z.X n) [∀ n, Epi (p n)] (a : Z ⟶ K) [QuasiIso a]
    (b : Z ⟶ L) : quotientRoofValue p a b =
      inv (DerivedCategory.Q.map a) ≫ DerivedCategory.Q.map b := by
  simp [quotientRoofValue, Functor.map_comp, IsIso.inv_comp, Category.assoc]

omit [IsGrothendieckAbelian.{s} A] in
/-- Changing termwise presentations preserves the value, even with different
presentation objects. The comparison maps themselves were constructed above. -/
theorem quotientRoofValue_changePresentation {P P' : A} {K Z L : CochainComplex A ℤ}
    (p : ∀ n, P ⟶ Z.X n) (q : ∀ n, P' ⟶ Z.X n)
    [∀ n, Epi (p n)] [∀ n, Epi (q n)] (a : Z ⟶ K) [QuasiIso a]
    (b : Z ⟶ L) : quotientRoofValue p a b = quotientRoofValue q a b := by
  rw [quotientRoofValue_modelOfEpis, quotientRoofValue_modelOfEpis]

/-- Encode the explicitly constructed final vertex using its specified presentations. -/
def strictBrownRoofModel {K Z : CochainComplex A ℤ} (a : Z ⟶ K) [QuasiIso a]
    (p : ∀ n, strictBrownPresentation (A := A) ⟶
      (GrothendieckFactorization.roofSubcomplex (isSeparator_separator A) a).complex.X n)
    [∀ n, Epi (p n)]
    (hK : ∀ n, Subobject.smallCardinal.{s} (K.X n) < brownBound (separator A)) :
    StrictBrownModel (A := A) :=
  strictBrownModelOfEpis _ p
    (GrothendieckFactorization.roofSubcomplex_cardinal_lt (isSeparator_separator A) a hK)

/-- An arbitrary morphism from a strictly bounded source has a strict quotient-model roof.
This bridge uses the predecessor's named size and quasi-isomorphism obligations. -/
theorem exists_strictBrownModel_right_roof {K L : CochainComplex A ℤ}
    (hK : ∀ n, Subobject.smallCardinal.{s} (K.X n) < brownBound (separator A))
    (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ (M : StrictBrownModel (A := A)) (a : modelComplex M.1 ⟶ K)
      (b : modelComplex M.1 ⟶ L) (ha : QuasiIso a),
      (letI := ha; φ = inv (DerivedCategory.Q.map a) ≫ DerivedCategory.Q.map b) := by
  obtain ⟨V, a, b, ha, hV, hφ⟩ :=
    GrothendieckFactorization.exists_bounded_right_roof (isSeparator_separator A) hK φ
  letI := ha
  obtain ⟨M, ⟨e⟩⟩ := exists_strictBrownModel V hV
  refine ⟨M, e.hom ≫ a, e.hom ≫ b, inferInstance, ?_⟩
  simpa [Functor.map_comp, IsIso.inv_comp, Category.assoc] using hφ

set_option backward.isDefEq.respectTransparency false in
/-- The same strict model family supplies all countably many factors.
The simultaneous component-image lift uses the proved AB5 comparison
in `GrothendieckFactorization`. -/
theorem exists_strictBrownObjects_countable_factorization
    {E : DerivedCategory A} (hE : E ∈ strictBrownObjects (A := A))
    (X : ℕ → DerivedCategory A) (α : E ⟶ ∐ X) :
    ∃ (F : ℕ → DerivedCategory A) (_ : ∀ n, F n ∈ strictBrownObjects (A := A))
      (β : ∀ n, F n ⟶ X n) (γ : E ⟶ ∐ F), α = γ ≫ Limits.Sigma.map β := by
  classical
  letI : HasCoproducts.{0} A := hasCoproducts_shrink.{0, s} (C := A)
  letI : AB4OfSize.{0} A := AB4OfSize_shrink.{0, s} A
  obtain ⟨M, rfl⟩ := hE
  let Y : ℕ → CochainComplex A ℤ := fun n ↦ DerivedCategory.Q.objPreimage (X n)
  let e := fun n ↦ DerivedCategory.Q.objObjPreimageIso (X n)
  let t : (∐ fun n ↦ DerivedCategory.Q.obj (Y n)) ≅ ∐ X :=
    asIso (Limits.Sigma.map (fun n ↦ (e n).hom))
  haveI : PreservesColimit (Discrete.functor Y) DerivedCategory.Q :=
    Coproduct.q_preservesCoproduct_of_exact Y
  let c := sigmaComparison DerivedCategory.Q Y
  obtain ⟨V, a, b, ha, hV, hα⟩ :=
    GrothendieckFactorization.exists_bounded_right_roof
      (isSeparator_separator A) M.2 (α ≫ t.inv ≫ c)
  letI := ha
  let U := GrothendieckFactorization.componentImage V Y b
  haveI : PreservesColimit (Discrete.functor U) DerivedCategory.Q :=
    Coproduct.q_preservesCoproduct_of_exact U
  have hU := GrothendieckFactorization.componentImage_cardinal_lt
    (G := separator A) V Y b hV
  have hm (n : ℕ) : ∃ N : StrictBrownModel (A := A),
      Nonempty (modelComplex N.1 ≅ U n) := exists_strictBrownModel (U n) (hU n)
  choose N hn using hm
  let q : ∀ n, modelComplex (N n).1 ≅ U n := fun n ↦ (hn n).some
  let F := fun n ↦ modelObject (N n).1
  let β : ∀ n, F n ⟶ X n := fun n ↦
    DerivedCategory.Q.map (q n).hom ≫
      DerivedCategory.Q.map (GrothendieckFactorization.componentImageInclusion V Y b n) ≫
        (e n).hom
  let r : ∐ F ⟶ ∐ (fun n ↦ DerivedCategory.Q.obj (U n)) :=
    Limits.Sigma.map (fun n ↦ DerivedCategory.Q.map (q n).hom)
  haveI : IsIso r := by dsimp [r]; infer_instance
  let γ : modelObject M.1 ⟶ ∐ F :=
    inv (DerivedCategory.Q.map a) ≫
      DerivedCategory.Q.map (GrothendieckFactorization.toComponentImages V Y b) ≫
        inv (sigmaComparison DerivedCategory.Q U) ≫ inv r
  refine ⟨F, fun n ↦ ⟨N n, rfl⟩, β, γ, ?_⟩
  have hβ : r ≫ Limits.Sigma.map (fun n ↦
      DerivedCategory.Q.map (GrothendieckFactorization.componentImageInclusion V Y b n)) ≫
        t.hom = Limits.Sigma.map β := by
    apply Sigma.hom_ext
    intro n
    simp [r, β, t, Category.assoc]
  have hc : sigmaComparison DerivedCategory.Q U ≫
      DerivedCategory.Q.map (Limits.Sigma.map
        (GrothendieckFactorization.componentImageInclusion V Y b)) =
      Limits.Sigma.map (fun n ↦ DerivedCategory.Q.map
        (GrothendieckFactorization.componentImageInclusion V Y b n)) ≫ c := by
    apply Sigma.hom_ext
    intro n
    simp [c, ← Functor.map_comp, Category.assoc]
  apply (cancel_mono (t.inv ≫ c)).mp
  rw [hα, ← hβ]
  simp only [γ, Category.assoc, IsIso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]
  rw [← hc]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp]
  rw [GrothendieckFactorization.toComponentImages_fac]

/-- Re-encoding the source by specified quotient presentations preserves the
countable factorization statement, with the same strict subfamily as factors. -/
theorem exists_strictBrownObjects_countable_factorization_modelOfEpis
    (K : CochainComplex A ℤ)
    (p : ∀ n, strictBrownPresentation (A := A) ⟶ K.X n) [∀ n, Epi (p n)]
    (hK : ∀ n, Subobject.smallCardinal.{s} (K.X n) < brownBound (separator A))
    (X : ℕ → DerivedCategory A) (α : DerivedCategory.Q.obj K ⟶ ∐ X) :
    ∃ (F : ℕ → DerivedCategory A) (_ : ∀ n, F n ∈ strictBrownObjects (A := A))
      (β : ∀ n, F n ⟶ X n) (γ : DerivedCategory.Q.obj K ⟶ ∐ F),
        α = γ ≫ Limits.Sigma.map β := by
  let M := strictBrownModelOfEpis K p hK
  let e := DerivedCategory.Q.mapIso (modelOfEpisIso K p)
  obtain ⟨F, hF, β, γ, hα⟩ :=
    exists_strictBrownObjects_countable_factorization
      (E := modelObject M.1) ⟨M, rfl⟩ X (e.hom ≫ α)
  change DerivedCategory.Q.obj (modelComplex (modelOfEpis K p)) ⟶ ∐ F at γ
  change e.hom ≫ α = γ ≫ Limits.Sigma.map β at hα
  refine ⟨F, hF, β, e.inv ≫ γ, ?_⟩
  have hh := congrArg (fun z ↦ e.inv ≫ z) hα
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hh

/-- The strict quotient-model family is the actual Brown set.  Detection is
transported along the canonical seed-to-model isomorphism, while factorization
is supplied by the countable roof construction above. -/
theorem strictBrownObjects_isSet :
    BrownRepresentability.IsSet (strictBrownObjects (A := A)) := by
  letI : HasCoproducts.{0} A := hasCoproducts_shrink.{0, s} (C := A)
  letI : AB4OfSize.{0} A := AB4OfSize_shrink.{0, s} A
  letI : HasCountableCoproducts (DerivedCategory A) := by infer_instance
  constructor
  · intro X hX
    obtain ⟨E, hE, f, hf⟩ := seedObjects_detect A X hX
    obtain ⟨F, hF, ⟨e⟩⟩ := seedObjects_covered_by_strictBrownObjects hE
    refine ⟨F, hF, e.hom ≫ f, ?_⟩
    intro hz
    apply hf
    apply (cancel_epi e.hom).mp
    simpa using hz
  · intro X E hE α
    obtain ⟨F, hF, β, γ, hα⟩ :=
      exists_strictBrownObjects_countable_factorization hE X α
    exact ⟨F, hF, β, γ, hα.symm⟩

end StrictBrown

end CategoryTheory.DerivedCategory.BrownRepresentability.GrothendieckSet

