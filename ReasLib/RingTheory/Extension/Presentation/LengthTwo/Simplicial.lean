module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Limit
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.StructureMaps
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Terms
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation

/-!
# Length-two simplicial polynomial diagrams

The construction packages the explicit `P0`, `P1`, `P2` data of a presentation as truncated
simplicial objects in the slice `Over (CommAlgCat.of A B)`, together with the
`2`-coskeleton, matching map, and forgotten augmentation.
-/

public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Truncated
open Opposite
open Algebra
open Algebra.Presentation.LengthTwo
open MvPolynomial
open Algebra.PolynomialSite
open SSet.modelCategoryQuillen
open scoped Simplicial SimplexCategory.Truncated

universe u

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

noncomputable section

/-- The `1`-truncated coefficient algebras `P0` and `P1`. -/
@[expose]
def alg1 (P : Presentation A B ι σ) : Fin 2 → CommAlgCat.{u} A
  | ⟨0, _⟩ => CommAlgCat.of A (term0 P)
  | ⟨1, _⟩ => CommAlgCat.of A (term1 P)
  | ⟨n + 2, h⟩ => nomatch h

/-- The `2`-truncated coefficient algebras `P0`, `P1`, and `P2`. -/
@[expose]
def alg2 (P : Presentation A B ι σ) : Fin 3 → CommAlgCat.{u} A
  | ⟨0, _⟩ => CommAlgCat.of A (term0 P)
  | ⟨1, _⟩ => CommAlgCat.of A (term1 P)
  | ⟨2, _⟩ => CommAlgCat.of A (term2 P)
  | ⟨n + 3, h⟩ => nomatch h

/-- The face `P1 → P0` selected by a coface `δ i : ⦋0⦌ ⟶ ⦋1⦌`. -/
private def faceFromHom (P : Presentation A B ι σ) (φ : ⦋0⦌ ⟶ ⦋1⦌) : term1 P →ₐ[A] P.Ring :=
  if φ = SimplexCategory.δ 0 then faceZero P else faceOne P

/-- Identity, `s0 ∘ d1`, or `s0 ∘ d0` according to a morphism `⦋1⦌ ⟶ ⦋1⦌`. -/
private def term1End (P : Presentation A B ι σ) (φ : ⦋1⦌ ⟶ ⦋1⦌) : term1 P →ₐ[A] term1 P :=
  if φ = 𝟙 _ then AlgHom.id A (term1 P)
  else if φ = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 then (degeneracyZero P).comp (faceOne P)
  else (degeneracyZero P).comp (faceZero P)

/-- The algebra map `P2 → P1` induced by a morphism `⦋1⦌ ⟶ ⦋2⦌`, as a composite of
elementary faces and degeneracies. -/
private def faceTwoFromHom (P : Presentation A B ι σ) (φ : ⦋1⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] term1 P :=
  if φ = SimplexCategory.δ 0 then faceTwo P 0
  else if φ = SimplexCategory.δ 1 then faceTwo P 1
  else if φ = SimplexCategory.δ 2 then faceTwo P 2
  else if φ = SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 then
    (degeneracyZero P).comp ((faceOne P).comp (faceTwo P 2))
  else if φ = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 then
    (degeneracyZero P).comp ((faceZero P).comp (faceTwo P 2))
  else
    (degeneracyZero P).comp ((faceZero P).comp (faceTwo P 0))

/-- The algebra map `P1 → P2` induced by a morphism `⦋2⦌ ⟶ ⦋1⦌`, as a composite of
elementary faces and degeneracies. -/
private def degeneracyOneFromHom (P : Presentation A B ι σ) (φ : ⦋2⦌ ⟶ ⦋1⦌) :
    term1 P →ₐ[A] term2 P :=
  if φ = SimplexCategory.σ 0 then degeneracyOne P 0
  else if φ = SimplexCategory.σ 1 then degeneracyOne P 1
  else if φ = SimplexCategory.const ⦋2⦌ ⦋1⦌ 0 then (rename Vars.u).comp (faceOne P)
  else (rename Vars.u).comp (faceZero P)

/-- Vertex maps `P2 → P0` selected by a morphism `⦋0⦌ ⟶ ⦋2⦌`. -/
private def vertexFromHom (P : Presentation A B ι σ) (φ : ⦋0⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] P.Ring :=
  if φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 then (faceOne P).comp (faceTwo P 2)
  else if φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 then (faceZero P).comp (faceTwo P 2)
  else (faceZero P).comp (faceTwo P 0)

/-- The algebra map `P2 → P2` induced by a morphism `⦋2⦌ ⟶ ⦋2⦌`, as a composite of
elementary faces and degeneracies. -/
private def term2End (P : Presentation A B ι σ) (φ : ⦋2⦌ ⟶ ⦋2⦌) : term2 P →ₐ[A] term2 P :=
  if φ = 𝟙 _ then
    AlgHom.id A (term2 P)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 2 then
    (degeneracyOne P 0).comp (faceTwo P 2)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 2 then
    (degeneracyOne P 1).comp (faceTwo P 2)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 then
    (degeneracyOne P 0).comp (faceTwo P 1)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 1 then
    (degeneracyOne P 1).comp (faceTwo P 1)
  else if φ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 then
    (degeneracyOne P 0).comp (faceTwo P 0)
  else if φ = SimplexCategory.σ 1 ≫ SimplexCategory.δ 0 then
    (degeneracyOne P 1).comp (faceTwo P 0)
  else if φ = SimplexCategory.const ⦋2⦌ ⦋2⦌ 0 then
    (rename Vars.u).comp ((faceOne P).comp (faceTwo P 2))
  else if φ = SimplexCategory.const ⦋2⦌ ⦋2⦌ 1 then
    (rename Vars.u).comp ((faceZero P).comp (faceTwo P 2))
  else
    (rename Vars.u).comp ((faceZero P).comp (faceTwo P 0))

/-- Algebra maps of the `1`-truncated object, classified by source and target degree. -/
def hom1 (P : Presentation A B ι σ) :
    ∀ i j : Fin 2, (⦋j.val⦌ ⟶ ⦋i.val⦌) → (alg1 P i ⟶ alg1 P j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 _
  | ⟨0, _⟩, ⟨1, _⟩, _ => CommAlgCat.ofHom (degeneracyZero P)
  | ⟨1, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (faceFromHom P φ)
  | ⟨1, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (term1End P φ)
  | ⟨n + 2, h⟩, _, _ => nomatch h
  | _, ⟨n + 2, h⟩, _ => nomatch h

/-- Algebra maps of the `2`-truncated object, classified by source and target degree. -/
def hom2 (P : Presentation A B ι σ) :
    ∀ i j : Fin 3, (⦋j.val⦌ ⟶ ⦋i.val⦌) → (alg2 P i ⟶ alg2 P j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 _
  | ⟨0, _⟩, ⟨1, _⟩, _ => CommAlgCat.ofHom (degeneracyZero P)
  | ⟨0, _⟩, ⟨2, _⟩, _ => CommAlgCat.ofHom (rename Vars.u)
  | ⟨1, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (faceFromHom P φ)
  | ⟨1, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (term1End P φ)
  | ⟨1, _⟩, ⟨2, _⟩, φ => CommAlgCat.ofHom (degeneracyOneFromHom P φ)
  | ⟨2, _⟩, ⟨0, _⟩, φ => CommAlgCat.ofHom (vertexFromHom P φ)
  | ⟨2, _⟩, ⟨1, _⟩, φ => CommAlgCat.ofHom (faceTwoFromHom P φ)
  | ⟨2, _⟩, ⟨2, _⟩, φ => CommAlgCat.ofHom (term2End P φ)
  | ⟨n + 3, h⟩, _, _ => nomatch h
  | _, ⟨n + 3, h⟩, _ => nomatch h

/-- Slice augmentations of the `1`-truncated algebras. -/
@[expose]
def aug1 (P : Presentation A B ι σ) :
    ∀ i : Fin 2, alg1 P i ⟶ CommAlgCat.of A B
  | ⟨0, _⟩ => CommAlgCat.ofHom (aeval P.val)
  | ⟨1, _⟩ => CommAlgCat.ofHom ((aeval P.val).comp (faceZero P))
  | ⟨n + 2, h⟩ => nomatch h

/-- Slice augmentations of the `2`-truncated algebras. -/
@[expose]
def aug2 (P : Presentation A B ι σ) :
    ∀ i : Fin 3, alg2 P i ⟶ CommAlgCat.of A B
  | ⟨0, _⟩ => CommAlgCat.ofHom (aeval P.val)
  | ⟨1, _⟩ => CommAlgCat.ofHom ((aeval P.val).comp (faceZero P))
  | ⟨2, _⟩ =>
      CommAlgCat.ofHom ((aeval P.val).comp ((faceZero P).comp (faceTwo P 0)))
  | ⟨n + 3, h⟩ => nomatch h

/-- The `1`-truncated objects as arrows to `B`. -/
@[expose]
def over1 (P : Presentation A B ι σ) (i : Fin 2) : Over (CommAlgCat.of A B) :=
  Over.mk (aug1 P i)

/-- The `2`-truncated objects as arrows to `B`. -/
@[expose]
def over2 (P : Presentation A B ι σ) (i : Fin 3) : Over (CommAlgCat.of A B) :=
  Over.mk (aug2 P i)

/-- Every structure map of the one-truncated diagram commutes with augmentation. -/
theorem overHom1_comm (P : Presentation A B ι σ) (i j : Fin 2)
    (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) :
    hom1 P i j φ ≫ aug1 P j = aug1 P i := by
  have haug : (aeval P.val).comp (faceZero P) =
      (aeval P.val).comp (faceOne P) := by
    ext a
    cases a <;> simp [faceZero, faceOne]
  have hd : ((aeval P.val).comp (faceZero P)).comp (degeneracyZero P) =
      aeval P.val := by
    ext a
    simp [faceZero, degeneracyZero]
  fin_cases i <;> fin_cases j
  · exact Category.id_comp _
  · apply CommAlgCat.hom_ext
    exact hd
  · dsimp [hom1, faceFromHom]
    split_ifs
    · rfl
    · apply CommAlgCat.hom_ext
      exact haug.symm
  · dsimp [hom1, alg1, term1End]
    split_ifs
    · exact Category.id_comp _
    · apply CommAlgCat.hom_ext
      change ((aeval P.val).comp (faceZero P)).comp
        ((degeneracyZero P).comp (faceOne P)) = _
      rw [← AlgHom.comp_assoc, hd]
      exact haug.symm
    · apply CommAlgCat.hom_ext
      change ((aeval P.val).comp (faceZero P)).comp
        ((degeneracyZero P).comp (faceZero P)) = _
      rw [← AlgHom.comp_assoc, hd]
      rfl

/-- Every structure map of the two-truncated diagram commutes with augmentation. -/
theorem overHom2_comm (P : Presentation A B ι σ) (i j : Fin 3)
    (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) :
    hom2 P i j φ ≫ aug2 P j = aug2 P i := by
  have haug : (aeval P.val).comp (faceOne P) =
      (aeval P.val).comp (faceZero P) := by
    ext a
    cases a <;> simp [faceZero, faceOne]
  have hd : ((aeval P.val).comp (faceZero P)).comp (degeneracyZero P) =
      aeval P.val := by
    ext a
    simp [faceZero, degeneracyZero]
  have htwo (i : Fin 3) : ((aeval P.val).comp (faceZero P)).comp (faceTwo P i) =
      ((aeval P.val).comp (faceZero P)).comp (faceTwo P 0) := by
    apply AlgHom.ext
    intro p
    change aeval P.val (faceZero P (faceTwo P i p)) =
      aeval P.val (faceZero P (faceTwo P 0 p))
    have h := Triple.compatible_faceTwo P p
    fin_cases i
    · rfl
    · exact congrArg (aeval P.val) h.1.symm
    · exact (congrArg (aeval P.val) h.2.1.symm).trans
        (toProd_comp_aeval P _).symm
  have hu : (((aeval P.val).comp (faceZero P)).comp (faceTwo P 0)).comp
      (rename Vars.u) = aeval P.val := by
    ext a
    simp [faceTwo_u, faceZero_X]
  have hs (j : Fin 2) :
      (((aeval P.val).comp (faceZero P)).comp (faceTwo P 0)).comp
        (degeneracyOne P j) = (aeval P.val).comp (faceZero P) := by
    ext a : 1
    cases a with
    | inl a => simp [degeneracyOne_X, faceTwo_u, faceZero_X]
    | inr t =>
        change aeval P.val (faceZero P (faceTwo P 0 (degeneracyOne P j (x P t)))) =
          aeval P.val (faceZero P (x P t))
        fin_cases j <;>
          simp [degeneracyOne_x, faceTwo_y, faceTwo_z, faceZero_x]
  fin_cases i <;> fin_cases j <;>
    dsimp [hom2, alg2, aug2, faceFromHom, term1End, faceTwoFromHom,
      degeneracyOneFromHom, vertexFromHom, term2End] <;>
    (try split_ifs) <;>
    apply CommAlgCat.hom_ext <;>
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_id,
      ← AlgHom.comp_assoc, AlgHom.comp_id, AlgHom.id_comp, haug, hd, hu, hs, htwo]

/-- Identity simplex maps induce identity algebra maps in degrees zero and one. -/
theorem hom1_id (P : Presentation A B ι σ) (i : Fin 2) :
    hom1 P i i (𝟙 _) = 𝟙 (alg1 P i) := by
  fin_cases i <;> simp [hom1, alg1, term1End]

/-- The one-truncated algebra-map assignment reverses composition of simplex maps. -/
theorem hom1_comp (P : Presentation A B ι σ) (i j k : Fin 2)
    (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) (ψ : ⦋k.val⦌ ⟶ ⦋j.val⦌) :
    hom1 P i k (ψ ≫ φ) = hom1 P i j φ ≫ hom1 P j k ψ := by
  have hd0 (p : P.Ring) : faceZero P (degeneracyZero P p) = p :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) p
  have hd1 (p : P.Ring) : faceOne P (degeneracyZero P p) = p :=
    AlgHom.congr_fun (faceOne_comp_degeneracyZero P) p
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | obtain rfl := SimplexCategory.eq_const_to_zero φ
    | obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero φ
      fin_cases a
    | rcases SimplexCategory.eq_of_one_to_one φ with ⟨a, rfl⟩ | rfl <;> try fin_cases a
  all_goals
    first
    | obtain rfl := SimplexCategory.eq_const_to_zero ψ
    | obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero ψ
      fin_cases a
    | rcases SimplexCategory.eq_of_one_to_one ψ with ⟨a, rfl⟩ | rfl <;> try fin_cases a
  all_goals
    simp +decide [hom1, alg1, term1End, faceFromHom, SimplexCategory.const_comp,
      ← CommAlgCat.ofHom_comp, ← AlgHom.comp_assoc,
      faceZero_comp_degeneracyZero, faceOne_comp_degeneracyZero]

  all_goals
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    simp [AlgHom.comp_apply, hd0, hd1]

/-- Identity simplex maps induce identity algebra maps through degree two. -/
theorem hom2_id (P : Presentation A B ι σ) (i : Fin 3) :
    hom2 P i i (𝟙 _) = 𝟙 (alg2 P i) := by
  fin_cases i <;> simp [hom2, alg2, term1End, term2End]

private theorem lengthTwo_hom12_cases (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) :
    f ∈ [SimplexCategory.δ 0, SimplexCategory.δ 1, SimplexCategory.δ 2,
      SimplexCategory.const _ _ 0, SimplexCategory.const _ _ 1, SimplexCategory.const _ _ 2] := by
  have h01 := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, SimplexCategory.Hom.ext_iff,
    OrderHom.ext_iff, funext_iff, Fin.forall_fin_succ]
  norm_num [SimplexCategory.δ, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.const, SimplexCategory.comp_toOrderHom]
  generalize h0 : f.toOrderHom 0 = a at *
  generalize h1 : f.toOrderHom 1 = b at *
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

private theorem lengthTwo_hom21_cases (f : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    f ∈ [SimplexCategory.σ 0, SimplexCategory.σ 1, SimplexCategory.const _ _ 0,
      SimplexCategory.const _ _ 1] := by
  have h01 := f.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  have h12 := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, SimplexCategory.Hom.ext_iff,
    OrderHom.ext_iff, funext_iff, Fin.forall_fin_succ]
  norm_num [SimplexCategory.δ, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.const, SimplexCategory.comp_toOrderHom]
  generalize h0 : f.toOrderHom 0 = a at *
  generalize h1 : f.toOrderHom 1 = b at *
  generalize h2 : f.toOrderHom 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

private theorem lengthTwo_hom22_cases (f : (⦋2⦌ : SimplexCategory) ⟶ ⦋2⦌) :
    f ∈ [𝟙 _, SimplexCategory.σ 0 ≫ SimplexCategory.δ 2,
      SimplexCategory.σ 1 ≫ SimplexCategory.δ 2, SimplexCategory.σ 0 ≫ SimplexCategory.δ 1,
      SimplexCategory.σ 1 ≫ SimplexCategory.δ 1, SimplexCategory.σ 0 ≫ SimplexCategory.δ 0,
      SimplexCategory.σ 1 ≫ SimplexCategory.δ 0, SimplexCategory.const _ _ 0,
      SimplexCategory.const _ _ 1, SimplexCategory.const _ _ 2] := by
  have h01 := f.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  have h12 := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, SimplexCategory.Hom.ext_iff,
    OrderHom.ext_iff, funext_iff, Fin.forall_fin_succ]
  norm_num [SimplexCategory.δ, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.const, SimplexCategory.comp_toOrderHom]
  generalize h0 : f.toOrderHom 0 = a at *
  generalize h1 : f.toOrderHom 1 = b at *
  generalize h2 : f.toOrderHom 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

set_option maxHeartbeats 2000000 in
/-- The two-truncated algebra-map assignment reverses composition of simplex maps. -/
theorem hom2_comp (P : Presentation A B ι σ) (i j k : Fin 3)
    (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) (ψ : ⦋k.val⦌ ⟶ ⦋j.val⦌) :
    hom2 P i k (ψ ≫ φ) = hom2 P i j φ ≫ hom2 P j k ψ := by
  have hd0 (p : P.Ring) : faceZero P (degeneracyZero P p) = p :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) p
  have hd1 (p : P.Ring) : faceOne P (degeneracyZero P p) = p :=
    AlgHom.congr_fun (faceOne_comp_degeneracyZero P) p
  have hfd (i : Fin 3) (j : Fin 2) :
      (faceTwo P i).comp (degeneracyOne P j) =
        if i.val = j.val ∨ i.val = j.val + 1 then AlgHom.id A (term1 P)
        else if i = 0 then (degeneracyZero P).comp (faceZero P)
        else (degeneracyZero P).comp (faceOne P) := by
    fin_cases i <;> fin_cases j <;> ext a : 1 <;> cases a <;>
      simp [degeneracyOne, faceTwo_u, faceTwo_y, faceTwo_z,
        faceZero, faceOne, degeneracyZero, x]
  have hfd00 (p : term1 P) : faceTwo P 0 (degeneracyOne P 0 p) = p := by
    simpa using AlgHom.congr_fun (hfd 0 0) p
  have hfd10 (p : term1 P) : faceTwo P 1 (degeneracyOne P 0 p) = p := by
    simpa using AlgHom.congr_fun (hfd 1 0) p
  have hfd20 (p : term1 P) : faceTwo P 2 (degeneracyOne P 0 p) =
      degeneracyZero P (faceOne P p) := by
    simpa using AlgHom.congr_fun (hfd 2 0) p
  have hfd01 (p : term1 P) : faceTwo P 0 (degeneracyOne P 1 p) =
      degeneracyZero P (faceZero P p) := by
    simpa using AlgHom.congr_fun (hfd 0 1) p
  have hfd11 (p : term1 P) : faceTwo P 1 (degeneracyOne P 1 p) = p := by
    simpa using AlgHom.congr_fun (hfd 1 1) p
  have hfd21 (p : term1 P) : faceTwo P 2 (degeneracyOne P 1 p) = p := by
    simpa using AlgHom.congr_fun (hfd 2 1) p
  have hdg (j : Fin 2) (p : P.Ring) :
      degeneracyOne P j (degeneracyZero P p) = rename Vars.u p := by
    have hm : (degeneracyOne P j).comp (degeneracyZero P) = rename Vars.u := by
      ext a
      simp [degeneracyZero, degeneracyOne_X]
    exact AlgHom.congr_fun hm p
  have hru (i : Fin 3) (p : P.Ring) :
      faceTwo P i (rename Vars.u p) = degeneracyZero P p := by
    have hm : (faceTwo P i).comp (rename Vars.u) = degeneracyZero P := by
      ext a
      simp [faceTwo_u, degeneracyZero_X]
    exact AlgHom.congr_fun hm p
  have h01 (p : term2 P) : faceZero P (faceTwo P 1 p) =
      faceZero P (faceTwo P 0 p) := (Triple.compatible_faceTwo P p).1.symm
  have h02 (p : term2 P) : faceZero P (faceTwo P 2 p) =
      faceOne P (faceTwo P 0 p) := (Triple.compatible_faceTwo P p).2.1.symm
  have h12 (p : term2 P) : faceOne P (faceTwo P 2 p) =
      faceOne P (faceTwo P 1 p) := (Triple.compatible_faceTwo P p).2.2.symm
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | obtain rfl := SimplexCategory.eq_const_to_zero φ
    | obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero φ
      fin_cases a
    | rcases SimplexCategory.eq_of_one_to_one φ with ⟨a, rfl⟩ | rfl <;> try fin_cases a
    | have h := lengthTwo_hom12_cases φ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;> skip
    | have h := lengthTwo_hom21_cases φ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl) <;> skip
    | have h := lengthTwo_hom22_cases φ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> skip
  all_goals
    first
    | obtain rfl := SimplexCategory.eq_const_to_zero ψ
    | obtain ⟨a, rfl⟩ := SimplexCategory.exists_eq_const_of_zero ψ
      fin_cases a
    | rcases SimplexCategory.eq_of_one_to_one ψ with ⟨a, rfl⟩ | rfl <;> try fin_cases a
    | have h := lengthTwo_hom12_cases ψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;> skip
    | have h := lengthTwo_hom21_cases ψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl) <;> skip
    | have h := lengthTwo_hom22_cases ψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> skip
  all_goals
    simp +decide [hom2, alg2, term1End, faceFromHom, faceTwoFromHom,
      degeneracyOneFromHom, vertexFromHom, term2End, SimplexCategory.const_comp,
      ← CommAlgCat.ofHom_comp, ← AlgHom.comp_assoc,
      faceZero_comp_degeneracyZero, faceOne_comp_degeneracyZero]
  all_goals
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    simp [AlgHom.comp_apply, hd0, hd1, hfd00, hfd10, hfd20, hfd01, hfd11, hfd21,
      hdg, hru, h01, h02, h12]

/-- Slice morphisms of the `1`-truncated object. -/
@[expose]
def overHom1 (P : Presentation A B ι σ) (i j : Fin 2) (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) :
    over1 P i ⟶ over1 P j :=
  Over.homMk (hom1 P i j φ) (overHom1_comm P i j φ)

/-- Slice morphisms of the `2`-truncated object. -/
@[expose]
def overHom2 (P : Presentation A B ι σ) (i j : Fin 3) (φ : ⦋j.val⦌ ⟶ ⦋i.val⦌) :
    over2 P i ⟶ over2 P j :=
  Over.homMk (hom2 P i j φ) (overHom2_comm P i j φ)

/-- The explicit `1`-truncated simplicial object of `A`-algebra maps to `B`. -/
@[expose]
def truncatedOne (P : Presentation A B ι σ) :
    SimplicialObject.Truncated (Over (CommAlgCat.of A B)) 1 where
  obj k := over1 P (SimplexCategory.Truncated.objEquiv.inverse k.unop)
  map {X Y} f := overHom1 P (SimplexCategory.Truncated.objEquiv.inverse X.unop)
    (SimplexCategory.Truncated.objEquiv.inverse Y.unop) f.unop.hom
  map_id X := by
    apply Over.OverMorphism.ext
    exact hom1_id P _
  map_comp {X Y Z} f g := by
    apply Over.OverMorphism.ext
    exact hom1_comp P (SimplexCategory.Truncated.objEquiv.inverse X.unop)
      (SimplexCategory.Truncated.objEquiv.inverse Y.unop)
      (SimplexCategory.Truncated.objEquiv.inverse Z.unop) f.unop.hom g.unop.hom

/-- Degree `0` of `truncatedOne` is the presented map `P0 ⟶ B`. -/
theorem truncatedOne_obj_zero (P : Presentation A B ι σ) :
    (truncatedOne P).obj (op (⦋0⦌₁ : SimplexCategory.Truncated 1)) =
      over1 P 0 :=
  rfl

/-- Degree `1` of `truncatedOne` is the presented map `P1 ⟶ B`. -/
theorem truncatedOne_obj_one (P : Presentation A B ι σ) :
    (truncatedOne P).obj (op (⦋1⦌₁ : SimplexCategory.Truncated 1)) =
      over1 P 1 :=
  rfl

/-- The explicit `2`-truncated simplicial object of `A`-algebra maps to `B`. -/
@[expose]
def truncatedTwo (P : Presentation A B ι σ) :
    SimplicialObject.Truncated (Over (CommAlgCat.of A B)) 2 where
  obj k := over2 P (SimplexCategory.Truncated.objEquiv.inverse k.unop)
  map {X Y} f := overHom2 P (SimplexCategory.Truncated.objEquiv.inverse X.unop)
    (SimplexCategory.Truncated.objEquiv.inverse Y.unop) f.unop.hom
  map_id X := by
    apply Over.OverMorphism.ext
    exact hom2_id P _
  map_comp {X Y Z} f g := by
    apply Over.OverMorphism.ext
    exact hom2_comp P (SimplexCategory.Truncated.objEquiv.inverse X.unop)
      (SimplexCategory.Truncated.objEquiv.inverse Y.unop)
      (SimplexCategory.Truncated.objEquiv.inverse Z.unop) f.unop.hom g.unop.hom

/-- Degree `0` of `truncatedTwo` is the presented map `P0 ⟶ B`. -/
theorem truncatedTwo_obj_zero (P : Presentation A B ι σ) :
    (truncatedTwo P).obj (op (⦋0⦌₂ : SimplexCategory.Truncated 2)) =
      over2 P 0 :=
  rfl

/-- Degree `1` of `truncatedTwo` is the presented map `P1 ⟶ B`. -/
theorem truncatedTwo_obj_one (P : Presentation A B ι σ) :
    (truncatedTwo P).obj (op (⦋1⦌₂ : SimplexCategory.Truncated 2)) =
      over2 P 1 :=
  rfl

/-- Degree `2` of `truncatedTwo` is the presented map `P2 ⟶ B`. -/
theorem truncatedTwo_obj_two (P : Presentation A B ι σ) :
    (truncatedTwo P).obj (op (⦋2⦌₂ : SimplexCategory.Truncated 2)) =
      over2 P 2 :=
  rfl

/-- The `1`-coskeleton of the explicit `1`-truncated object, in the slice over `B`. -/
@[expose]
noncomputable def coskOne (P : Presentation A B ι σ) :
    SimplicialObject (Over (CommAlgCat.of A B)) :=
  (Truncated.cosk 1).obj (truncatedOne P)

/-- The auxiliary simplicial algebra is the two-coskeleton of the explicit polynomial diagram. -/
@[expose]
noncomputable def simplicial (P : Presentation A B ι σ) :
    SimplicialObject (Over (CommAlgCat.of A B)) :=
  (Truncated.cosk 2).obj (truncatedTwo P)

/-- The auxiliary two-coskeleton is two-coskeletal. -/
instance simplicial_isCoskeletal (P : Presentation A B ι σ) :
    (simplicial P).IsCoskeletal 2 := by
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  change IsIso ((SimplicialObject.coskAdj 2).unit.app
    ((Truncated.cosk 2).obj (truncatedTwo P)))
  infer_instance

/-- The underlying simplicial commutative algebra of the auxiliary two-coskeleton. -/
@[expose]
noncomputable def forgetSimplicial (P : Presentation A B ι σ) :
    SimplicialObject (CommAlgCat.{u} A) :=
  simplicial P ⋙ Over.forget (CommAlgCat.of A B)

/-- The forgotten simplicial commutative `A`-algebra of `coskOne`. -/
@[expose]
noncomputable def forgetCoskOne (P : Presentation A B ι σ) :
    SimplicialObject (CommAlgCat.{u} A) :=
  coskOne P ⋙ Over.forget (CommAlgCat.of A B)

/-- The augmentation of `cosk 1` of the explicit `1`-truncated object. -/
@[expose]
noncomputable def coskOneAugmentation (P : Presentation A B ι σ) :
    forgetCoskOne P ⟶
      (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B) where
  app n := ((coskOne P).obj n).hom
  naturality {X Y} f := by
    change ((coskOne P).map f).left ≫ ((coskOne P).obj Y).hom =
      ((coskOne P).obj X).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact Over.w ((coskOne P).map f)

/-- Components of `coskOneAugmentation` are the structure maps of the slice objects. -/
theorem coskOneAugmentation_app (P : Presentation A B ι σ) (n : SimplexCategoryᵒᵖ) :
    (coskOneAugmentation P).app n = ((coskOne P).obj n).hom :=
  rfl

/-- The augmentation of the auxiliary two-coskeleton to the presented algebra. -/
@[expose]
noncomputable def augmentation (P : Presentation A B ι σ) :
    forgetSimplicial P ⟶
      (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B) where
  app n := ((simplicial P).obj n).hom
  naturality {X Y} f := by
    change ((simplicial P).map f).left ≫ ((simplicial P).obj Y).hom =
      ((simplicial P).obj X).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact Over.w ((simplicial P).map f)

/-- Components of `augmentation` are the structure maps of the slice objects. -/
theorem augmentation_app (P : Presentation A B ι σ) (n : SimplexCategoryᵒᵖ) :
    (augmentation P).app n = ((simplicial P).obj n).hom :=
  rfl

/-- The joint face map `(d0, d1) : P1 ⟶ P0 ×_B P0` in `CommAlgCat`. -/
@[expose]
noncomputable def toPullback (P : Presentation A B ι σ) :
    CommAlgCat.of A (term1 P) ⟶
      pullback (CommAlgCat.ofHom (aeval P.val)) (CommAlgCat.ofHom (aeval P.val)) :=
  pullback.lift (CommAlgCat.ofHom (faceZero P)) (CommAlgCat.ofHom (faceOne P)) (by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    exact toProd_comp_aeval P p)

/-- The two projections of `toPullback` recover `d0` and `d1`. -/
theorem toPullback_fst (P : Presentation A B ι σ) :
    toPullback P ≫ pullback.fst (CommAlgCat.ofHom (aeval P.val))
        (CommAlgCat.ofHom (aeval P.val)) =
      CommAlgCat.ofHom (faceZero P) := by
  exact pullback.lift_fst _ _ _

/-- The second projection of `toPullback` recovers `d1`. -/
theorem toPullback_snd (P : Presentation A B ι σ) :
    toPullback P ≫ pullback.snd (CommAlgCat.ofHom (aeval P.val))
        (CommAlgCat.ofHom (aeval P.val)) =
      CommAlgCat.ofHom (faceOne P) := by
  exact pullback.lift_snd _ _ _

/-- Each degree-two face commutes with the augmentation to the presented algebra. -/
theorem faceTwo_augmentation (P : Presentation A B ι σ) (i : Fin 3) :
    CommAlgCat.ofHom (faceTwo P i) ≫ aug1 P 1 = aug2 P 2 := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro p
  change aeval P.val (faceZero P (faceTwo P i p)) =
    aeval P.val (faceZero P (faceTwo P 0 p))
  have h := Triple.compatible_faceTwo P p
  fin_cases i
  · rfl
  · exact congrArg (aeval P.val) h.1.symm
  · calc
      aeval P.val (faceZero P (faceTwo P 2 p)) =
          aeval P.val (faceOne P (faceTwo P 0 p)) :=
        congrArg (aeval P.val) h.2.1.symm
      _ = aeval P.val (faceZero P (faceTwo P 0 p)) :=
        (toProd_comp_aeval P _).symm

/-- The degree-two face maps regarded as morphisms over the presented algebra. -/
@[expose]
def faceTwoOver (P : Presentation A B ι σ) (i : Fin 3) :
    over2 P 2 ⟶ over1 P 1 :=
  Over.homMk (CommAlgCat.ofHom (faceTwo P i)) (faceTwo_augmentation P i)

/-- The three degree-two faces satisfy the matching-family compatibility equations. -/
theorem faceTwoFamily_compatible (P : Presentation A B ι σ) :
    matching.FaceFamily.Compatible (truncatedOne P) (faceTwoOver P) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    exact (Triple.compatible_faceTwo P p).1
  · apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    change faceFromHom P (SimplexCategory.δ 1) (faceTwo P 0 p) =
      faceFromHom P (SimplexCategory.δ 0) (faceTwo P 2 p)
    simpa [faceFromHom,
      show SimplexCategory.δ (n := 0) 1 ≠ SimplexCategory.δ 0 from by decide]
      using (Triple.compatible_faceTwo P p).2.1
  · exact False.elim (by simpa using hij)
  · apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro p
    change faceFromHom P (SimplexCategory.δ 1) (faceTwo P 1 p) =
      faceFromHom P (SimplexCategory.δ 1) (faceTwo P 2 p)
    simpa [faceFromHom,
      show SimplexCategory.δ (n := 0) 1 ≠ SimplexCategory.δ 0 from by decide]
      using (Triple.compatible_faceTwo P p).2.2

/-- The compatible face family of `d0, d1, d2 : P2 ⟶ P1`. -/
@[expose]
def faceTwoFamily (P : Presentation A B ι σ) :
    matching.FaceFamily (truncatedOne P) (over2 P 2) where
  app := faceTwoOver P
  compatible := faceTwoFamily_compatible P

/-- The underlying algebra map of `faceTwoFamily` is the face `d_i`. -/
theorem faceTwoFamily_app_left (P : Presentation A B ι σ) (i : Fin 3) :
    ((faceTwoFamily P).app i).left = CommAlgCat.ofHom (faceTwo P i) :=
  rfl

/-- The map from the degree-two polynomial algebra to the canonical matching object. -/
@[expose]
noncomputable def toMatching (P : Presentation A B ι σ) :
    over2 P 2 ⟶ matching.object (truncatedOne P) :=
  (matching.object.representableBy (truncatedOne P)).homEquiv.symm (faceTwoFamily P)

/-- `toMatching` represents the face family `(d0, d1, d2)`. -/
theorem toMatching_homEquiv (P : Presentation A B ι σ) :
    (matching.object.representableBy (truncatedOne P)).homEquiv (toMatching P) =
      faceTwoFamily P := by
  exact Equiv.apply_symm_apply _ _

/-- The difference of the degree-one faces is exact at the degree-zero polynomial algebra, and evaluation onto the presented algebra is surjective. -/
theorem exact_faceSub (P : Presentation A B ι σ) :
    Function.Exact (fun p : term1 P ↦ faceZero P p - faceOne P p)
        (fun p : P.Ring ↦ aeval P.val p) ∧
      Function.Surjective (fun p : P.Ring ↦ aeval P.val p) := by
  have hd0 (c : P.Ring) : faceZero P (degeneracyZero P c) = c :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) c
  have hd1 (c : P.Ring) : faceOne P (degeneracyZero P c) = c :=
    AlgHom.congr_fun (faceOne_comp_degeneracyZero P) c
  constructor
  · intro p
    constructor
    · intro hp
      have hp' : p ∈ Ideal.span (Set.range P.relation) := by
        rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
        exact hp
      clear hp
      induction hp' using Submodule.span_induction with
      | mem p hp =>
          obtain ⟨t, rfl⟩ := hp
          exact ⟨-x P t, by simp [faceZero_x, faceOne_x]⟩
      | zero => exact ⟨0, by simp⟩
      | add p r hp hr hq hs =>
          obtain ⟨q, rfl⟩ := hq
          obtain ⟨s, rfl⟩ := hs
          exact ⟨q + s, by simp only [map_add]; abel⟩
      | smul c p hp hq =>
          obtain ⟨q, rfl⟩ := hq
          exact ⟨degeneracyZero P c * q, by simp [hd0, hd1, smul_eq_mul, mul_sub]⟩
    · rintro ⟨q, rfl⟩
      simpa only [map_sub, sub_eq_zero] using toProd_comp_aeval P q
  · exact P.aeval_val_surjective

/-- Every pair of degree-zero polynomials with equal evaluation lifts along the joint face map. -/
theorem toPullback_surjective (P : Presentation A B ι σ) {p0 p1 : P.Ring}
    (h : aeval P.val p0 = aeval P.val p1) :
    ∃ q : term1 P, faceZero P q = p0 ∧ faceOne P q = p1 := by
  obtain ⟨q, hq⟩ := ((exact_faceSub P).1 (p0 - p1)).mp (by simp [map_sub, h])
  change faceZero P q - faceOne P q = p0 - p1 at hq
  refine ⟨q + degeneracyZero P (p0 - faceZero P q), ?_, ?_⟩
  · have hd := AlgHom.congr_fun (faceZero_comp_degeneracyZero P)
      (p0 - faceZero P q)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hd
    rw [map_add, hd]
    abel
  · have hd := AlgHom.congr_fun (faceOne_comp_degeneracyZero P)
      (p0 - faceZero P q)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at hd
    rw [map_add, hd]
    calc
      faceOne P q + (p0 - faceZero P q) =
          p0 - (faceZero P q - faceOne P q) := by abel
      _ = p1 := by rw [hq]; abel

/-- The augmentation of the one-coskeleton is a trivial Kan fibration on underlying simplicial sets. -/
theorem coskOne_trivialKan (P : Presentation A B ι σ) :
    I.rlp (underlyingSSetMap (coskOneAugmentation P)) :=
  sorry

/-- Modulo the quadratic generators, a polynomial is constant plus linear in the
relation variables. The error already has a lift with its first two faces zero. -/
private theorem quadratic_normal_form (P : Presentation A B ι σ) (g : term1 P) :
    ∃ (c : P.Ring) (r : σ →₀ P.Ring) (q : term2 P),
      faceTwo P 0 q = 0 ∧ faceTwo P 1 q = 0 ∧
      g = degeneracyZero P c +
        r.sum (fun t a ↦ degeneracyZero P a * x P t) + faceTwo P 2 q := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a =>
      exact ⟨C a, 0, 0, by simp, by simp, by simp [degeneracyZero]⟩
  | add g h hg hh =>
      obtain ⟨c, r, q, hq0, hq1, hg⟩ := hg
      obtain ⟨d, s, p, hp0, hp1, hh⟩ := hh
      refine ⟨c + d, r + s, q + p, by simp [hq0, hp0], by simp [hq1, hp1], ?_⟩
      rw [hg, hh]
      rw [Finsupp.sum_add_index' (by intros; simp) (by intros; simp [add_mul])]
      simp only [map_add]
      ring
  | mul_X g i hg =>
      obtain ⟨c, r, q, hq0, hq1, hg⟩ := hg
      cases i with
      | inl i =>
          refine ⟨c * X i, (X i : P.Ring) • r, q * X (.u i),
            by simp [hq0], by simp [hq1], ?_⟩
          rw [hg, Finsupp.sum_smul_index (by intro s; simp)]
          simp only [map_mul, degeneracyZero_X, faceTwo_u, Finsupp.sum]
          simp only [add_mul, Finset.sum_mul]
          simp only [mul_assoc, mul_left_comm, mul_comm]
      | inr t =>
          let Q : term2 P := r.sum (fun s a ↦ rename Vars.u a * X (.w s t))
          have hQ (j : Fin 3) : faceTwo P j Q =
              r.sum (fun s a ↦ degeneracyZero P a *
                (if j = 2 then w P s t else 0)) := by
            have hu : (faceTwo P j).comp (rename Vars.u) = degeneracyZero P := by
              ext i
              simp [faceTwo_u, degeneracyZero_X]
            simp only [Q, map_finsuppSum, map_mul, faceTwo_w]
            congr 1
            funext s a
            rw [← AlgHom.comp_apply, hu]
          refine ⟨0, Finsupp.single t (c + r.sum (fun s a ↦ a * P.relation s)),
            q * X (.z t) + Q, by simp [hq0, hQ], by simp [hq1, hQ], ?_⟩
          rw [hg]
          rw [Finsupp.sum_single_index (by simp)]
          simp only [map_zero, zero_add, map_add, map_mul, faceTwo_z, hQ]
          simp only [show (2 : Fin 3) ≠ 0 by decide, if_false,
            if_true, w, map_finsuppSum, map_mul]
          change (_ + _ + _) * x P t = _
          simp only [Finsupp.sum]
          simp only [add_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub]
          simp only [mul_assoc, mul_left_comm, mul_comm]
          ring

/-- The two common face kernels are generated, as third faces, by the quadratic
relations and the linear syzygies. -/
private theorem commonKernel_lift (P : Presentation A B ι σ) (g : term1 P)
    (hg0 : faceZero P g = 0) (hg1 : faceOne P g = 0) :
    ∃ q : term2 P, faceTwo P 0 q = 0 ∧ faceTwo P 1 q = 0 ∧ faceTwo P 2 q = g := by
  classical
  obtain ⟨c, r, q, hq0, hq1, hg⟩ := quadratic_normal_form P g
  have hd0 (c : P.Ring) : faceZero P (degeneracyZero P c) = c :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) c
  have hd1 (c : P.Ring) : faceOne P (degeneracyZero P c) = c :=
    AlgHom.congr_fun (faceOne_comp_degeneracyZero P) c
  have hq := Triple.compatible_faceTwo P q
  have hq20 : faceZero P (faceTwo P 2 q) = 0 := by rw [← hq.2.1, hq0, map_zero]
  have hq21 : faceOne P (faceTwo P 2 q) = 0 := by rw [← hq.2.2, hq1, map_zero]
  have hc : c = 0 := by
    have he := congrArg (faceZero P) hg
    simpa [hg0, map_finsuppSum, faceZero_x, hd0, hq20] using he.symm
  subst c
  have hr : r ∈ Rel P := by
    have he := congrArg (faceOne P) hg
    simpa [Rel.mem_iff, Finsupp.linearCombination_apply, hg1, map_finsuppSum,
      faceOne_x, hd1, hq21, smul_eq_mul] using he.symm
  refine ⟨q + X (.v ⟨r, hr⟩), by simp [hq0, faceTwo_v],
    by simp [hq1, faceTwo_v], ?_⟩
  simp only [map_add, faceTwo_v, if_true, v_eq_sum]
  simpa [map_zero, add_comm] using hg.symm

/-- Every compatible triple of degree-one polynomials lifts along the three degree-two faces. -/
theorem toMatching_surjective (P : Presentation A B ι σ)
    {g0 g1 g2 : term1 P} (h : Triple.Compatible P g0 g1 g2) :
    ∃ q : term2 P,
      faceTwo P 0 q = g0 ∧ faceTwo P 1 q = g1 ∧ faceTwo P 2 q = g2 := by
  have hs (i : Fin 3) (j : Fin 2) :
      (faceTwo P i).comp (degeneracyOne P j) =
        if i.val = j.val ∨ i.val = j.val + 1 then AlgHom.id A (term1 P)
        else if i = 0 then (degeneracyZero P).comp (faceZero P)
        else (degeneracyZero P).comp (faceOne P) := by
    fin_cases i <;> fin_cases j <;> ext a : 1 <;> cases a <;>
      simp [degeneracyOne, faceTwo_u, faceTwo_y, faceTwo_z,
        faceZero, faceOne, degeneracyZero, x]
  let H := degeneracyOne P 0 g0 + degeneracyOne P 1 (g1 - g0)
  have hH0 : faceTwo P 0 H = g0 := by
    have h00 := AlgHom.congr_fun (hs 0 0) g0
    have h01 := AlgHom.congr_fun (hs 0 1) (g1 - g0)
    simp at h00 h01
    simp [H, h00, h01, map_sub, h.1]
  have hH1 : faceTwo P 1 H = g1 := by
    have h10 := AlgHom.congr_fun (hs 1 0) g0
    have h11 := AlgHom.congr_fun (hs 1 1) (g1 - g0)
    simp at h10 h11
    simp [H, h10, h11]
  have hH := Triple.compatible_faceTwo P H
  obtain ⟨q, hq0, hq1, hq2⟩ := commonKernel_lift P (g2 - faceTwo P 2 H)
    (by rw [map_sub, ← hH.2.1, hH0, ← h.2.1, sub_self])
    (by rw [map_sub, ← hH.2.2, hH1, ← h.2.2, sub_self])
  exact ⟨H + q, by simp [hH0, hq0], by simp [hH1, hq1], by simp [hq2]⟩

end

end Algebra.Presentation.LengthTwo
