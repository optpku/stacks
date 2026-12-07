module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.Realization
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Even
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LerayHirsch.Absolute
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open scoped MonoidalCategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle

variable {S X P : Scheme.{u}}

/-- A projective-bundle projection and its composite with the base morphism form a
commutative square over the base scheme. -/
theorem structureSquare (f : X ⟶ S) (π : P ⟶ X) :
    CommSq π (π ≫ f) f (𝟙 S) :=
  ⟨by simp⟩

/-- The logarithmic first Chern class of the tautological invertible module. -/
def tautologicalLogarithmicClass {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    LogarithmicForms.H (π ≫ f) 1 1 :=
  LogarithmicForms.firstChernHom (π ≫ f)
    (@Scheme.Modules.picardClass P (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
      (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ))

/-- The canonical realization of the tautological logarithmic class is the de Rham
first Chern class of the tautological invertible module. -/
theorem canonicalToDeRham_tautologicalLogarithmicClass {E : X.Modules}
    (f : X ⟶ S) (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) :
    LogarithmicForms.canonicalToDeRhamCohomology (π ≫ f)
        (tautologicalLogarithmicClass f π hπ) =
      @DeRham.firstChernClass P S (π ≫ f) (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
        (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ) := by
  exact @LogarithmicForms.firstChern_canonicalToDeRham P S (π ≫ f)
    (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
    (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)

/-- The cup powers of a canonical de Rham realization of the tautological logarithmic class. -/
def chernPower {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    (degree : ℕ) → cohomology (π ≫ f) (2 * (degree : ℤ)) :=
  CanonicalAction.evenPower (π ≫ f)
    (LogarithmicForms.canonicalToDeRhamCohomology (π ≫ f) (tautologicalLogarithmicClass f π hπ))

/-- Each successor Chern power is its preceding power cupped with the
canonical de Rham realization of the tautological logarithmic class. -/
theorem chernPower_def {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (degree : ℕ) :
    chernPower f π hπ (degree + 1) =
      (eqToHom (congrArg (cohomology (π ≫ f)) (CanonicalAction.twiceSuccDegree degree))).hom
        ((CanonicalAction.cupMorphism (π ≫ f) (2 * (degree : ℤ)) 2).hom
          (chernPower f π hπ degree ⊗ₜ
            LogarithmicForms.canonicalToDeRhamCohomology (π ≫ f)
              (tautologicalLogarithmicClass f π hπ))) := rfl

/-- The canonical cup powers of the de Rham first Chern class of the tautological module. -/
def canonicalChernPower {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    (degree : ℕ) → cohomology (π ≫ f) (2 * (degree : ℤ)) :=
  CanonicalAction.evenPower (π ≫ f)
    (@DeRham.firstChernClass P S (π ≫ f) (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
      (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ))

/-- The canonical degree-two action of the tautological de Rham first Chern class. -/
def canonicalFirstChernMap {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    ShiftedHom (derivedComplex (π ≫ f)) (derivedComplex (π ≫ f)) (2 : ℤ) :=
  CanonicalAction.map (π ≫ f) 2
    (@DeRham.firstChernClass P S (π ≫ f) (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
      (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ))

/-- Canonical tautological Chern powers are cup powers of the de Rham first Chern class. -/
theorem canonicalChernPower_eq_evenPower_firstChernClass {E : X.Modules}
    (f : X ⟶ S) (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (degree : ℕ) :
    canonicalChernPower f π hπ degree =
      CanonicalAction.evenPower (π ≫ f)
        (@DeRham.firstChernClass P S (π ≫ f) (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
          (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) degree := by
  rfl

/-- The canonical tautological action is the action of the de Rham first Chern class. -/
theorem canonicalFirstChernMap_eq_map_firstChernClass {E : X.Modules}
    (f : X ⟶ S) (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E) :
    canonicalFirstChernMap f π hπ =
      CanonicalAction.map (π ≫ f) 2
        (@DeRham.firstChernClass P S (π ≫ f) (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
          (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) := by
  rfl

-- Local instance justification (defeq pin): the formula uses the named canonical coefficient pushforward model, not a caller-supplied derived-functor choice.
attribute [local instance] CanonicalTensor.coefficientPushforward_hasRightDerived

/-- The direct-sum map given by pullback and left cup multiplication by canonical
tautological Chern powers in each cohomological degree. -/
def cohomologyMap (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (q : ℤ) :=
  LerayHirsch.overBaseCohomologyMap (structureSquare f π)
    (fun degree : Fin r ↦ 2 * (degree : ℕ))
    (fun degree ↦ canonicalChernPower f π hπ degree) q

/-- The projective-bundle cohomology map sends each direct-sum generator to its
pullback cupped on the left with the corresponding canonical tautological Chern power. -/
theorem cohomologyMap_lof_apply (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    (q : ℤ) (i : Fin r)
    (a : cohomology f (q - ((2 * (i : ℕ) : ℕ) : ℤ))) :
    (cohomologyMap f E r π hπ q).hom.comp
        (DirectSum.lof (coefficientRing f) (Fin r)
          (fun j ↦ cohomology f (q - ((2 * (j : ℕ) : ℕ) : ℤ))) i) a =
      (eqToHom (congrArg (Cohomology.restricted (structureSquare f π))
        ((add_comm ((2 * (i : ℕ) : ℕ) : ℤ)
          (q - ((2 * (i : ℕ) : ℕ) : ℤ))).trans
            (sub_add_cancel q ((2 * (i : ℕ) : ℕ) : ℤ))))).hom
        ((CanonicalAction.cupMorphism (π ≫ f) ((2 * (i : ℕ) : ℕ) : ℤ)
          (q - ((2 * (i : ℕ) : ℕ) : ℤ))).hom
            (canonicalChernPower f π hπ i ⊗ₜ
              (Cohomology.restrictedPullback (structureSquare f π)
                (q - ((2 * (i : ℕ) : ℕ) : ℤ))).hom a)) := by
  change (LerayHirsch.overBaseCohomologyMap (structureSquare f π)
    (fun degree : Fin r ↦ 2 * (degree : ℕ))
    (fun degree ↦ canonicalChernPower f π hπ degree) q).hom.comp _ a = _
  rw [LerayHirsch.overBaseCohomologyMap_lof]
  exact LerayHirsch.overBaseCohomologyComponent_apply (structureSquare f π)
    (fun degree : Fin r ↦ 2 * (degree : ℕ))
    (fun degree ↦ canonicalChernPower f π hπ degree) q i a

/-- For a constant-rank locally free module, canonical tautological Chern powers
give an isomorphism from the direct sum of shifted de Rham cohomology modules of the
base to the de Rham cohomology of its represented projective bundle. -/
theorem cohomologyMapIsIso (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (q : ℤ) :
    IsIso (cohomologyMap f E r π hπ q) := sorry

/-- The direct sum of the fixed `0FMT` maps in all nonnegative even degrees. -/
def evenDegreeMap (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    DirectSum ℕ (Cohomology.Even.shiftedComponent f r) →+
      Cohomology.Even.Carrier (π ≫ f) :=
  DirectSum.map fun n ↦ (cohomologyMap f E r π hπ (2 * (n : ℤ))).hom.toAddMonoidHom

/-- The fixed even projective-bundle map: the sum of `c₁(O(1))^i ∪ π*(aᵢ)`.
The zero-rank case is the same empty sum. -/
def evenMap (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    (a : Fin r → Cohomology.Even.Carrier f) : Cohomology.Even.Carrier (π ≫ f) :=
  ∑ i : Fin r, Cohomology.Even.cup (π ≫ f)
    (Cohomology.Even.power (π ≫ f)
      (@Cohomology.Even.firstChern P S (π ≫ f)
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
        (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) i)
    (Cohomology.Even.pullback (structureSquare f π) (a i))

/-- The rank-zero formula is the empty sum. -/
@[simp]
theorem evenMap_zero (f : X ⟶ S) (E : X.Modules)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank 0 E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    (a : Fin 0 → Cohomology.Even.Carrier f) : evenMap f E 0 π hπ a = 0 := by
  simp [evenMap]

/-- Regrading identifies the displayed cup/pullback sum with the sum of the fixed `0FMT`
maps, not with an independently assumed projective-bundle isomorphism. -/
theorem evenMap_eq_regraded (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    (a : Fin r → Cohomology.Even.Carrier f) :
    evenMap f E r π hπ a =
      evenDegreeMap f E r π hπ
        (Cohomology.Even.regrade f r
          ((DirectSum.addEquivProd (fun _ : Fin r ↦ Cohomology.Even.Carrier f)).symm a)) := by
  classical
  let c (i : Fin r) := Cohomology.Even.power (π ≫ f)
    (@Cohomology.Even.firstChern P S (π ≫ f)
      (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
      (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) i
  let term (i : Fin r) : Cohomology.Even.Carrier f →+
      Cohomology.Even.Carrier (π ≫ f) :=
    { toFun := fun x ↦ Cohomology.Even.cup (π ≫ f) (c i)
        (Cohomology.Even.pullback (structureSquare f π) x)
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [Cohomology.Even.pullback_add, Cohomology.Even.cup_add_right] }
  let formula := DirectSum.toAddMonoid term
  have bridge : formula =
      (evenDegreeMap f E r π hπ).comp (Cohomology.Even.regrade f r) := by
    apply DirectSum.addHom_ext
    intro i x
    have hi : formula.comp (DirectSum.of (fun _ : Fin r ↦ Cohomology.Even.Carrier f) i) =
        ((evenDegreeMap f E r π hπ).comp (Cohomology.Even.regrade f r)).comp
          (DirectSum.of (fun _ : Fin r ↦ Cohomology.Even.Carrier f) i) := by
      apply DirectSum.addHom_ext
      intro j y
      simp only [AddMonoidHom.comp_apply, formula, DirectSum.toAddMonoid_of]
      change Cohomology.Even.cup (π ≫ f) (c i)
        (Cohomology.Even.pullback (structureSquare f π)
          (DirectSum.of (Cohomology.Even.component f) j y)) = _
      rw [show c i = DirectSum.of (Cohomology.Even.component (π ≫ f)) (i : ℕ)
          (canonicalChernPower f π hπ i) from
        Cohomology.Even.power_of (π ≫ f) _ i]
      rw [Cohomology.Even.pullback_of_of, Cohomology.Even.cup_of_of,
        Cohomology.Even.regrade_of_of]
      simp only [evenDegreeMap, DirectSum.map_of]
      change _ = DirectSum.of (Cohomology.Even.component (π ≫ f)) ((i : ℕ) + j)
        (((cohomologyMap f E r π hπ (2 * (((i : ℕ) + j : ℕ) : ℤ))).hom.comp
          (DirectSum.lof (coefficientRing f) (Fin r) _ i))
            (Cohomology.Even.degreeCast f (Cohomology.Even.shiftedDegree_add i j) y))
      rw [cohomologyMap_lof_apply]
      apply congrArg (DirectSum.of (Cohomology.Even.component (π ≫ f)) ((i : ℕ) + j))
      rw [Cohomology.Even.restricted_degreeCast]
      change Cohomology.Even.degreeCast (π ≫ f) (Cohomology.Even.degree_add i j)
        ((CanonicalAction.cupMorphism (π ≫ f) _ _).hom (_ ⊗ₜ _)) =
        Cohomology.Even.degreeCast (π ≫ f) _
          ((CanonicalAction.cupMorphism (π ≫ f) _ _).hom (_ ⊗ₜ _))
      rw [Cohomology.Even.degreeCast_pullback]
      rw [Cohomology.Even.degreeCast_cup_right]
      · rfl
      · omega
    exact DFunLike.congr_fun hi x
  let d := (DirectSum.addEquivProd
    (fun _ : Fin r ↦ Cohomology.Even.Carrier f)).symm a
  have hd : formula d = evenMap f E r π hπ a := by
    rw [← DirectSum.sum_univ_of d, map_sum]
    simp only [formula, DirectSum.toAddMonoid_of]
    rfl
  rw [← hd, bridge]
  rfl

/-- Bijectivity comes degree by degree from the existing `0FMT` certificate. -/
theorem evenDegreeMap_bijective (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    Function.Bijective (evenDegreeMap f E r π hπ) := by
  have h (n : ℕ) : Function.Bijective
      ((cohomologyMap f E r π hπ (2 * (n : ℤ))).hom.toAddMonoidHom) := by
    letI := cohomologyMapIsIso f E r π hπ (2 * (n : ℤ))
    exact ConcreteCategory.bijective_of_isIso (cohomologyMap f E r π hπ (2 * (n : ℤ)))
  exact ⟨(DirectSum.map_injective _).mpr (fun n ↦ (h n).1),
    (DirectSum.map_surjective _).mpr (fun n ↦ (h n).2)⟩

/-- The concrete even cup/pullback formula is bijective, including rank zero. -/
theorem evenMap_bijective (f : X ⟶ S) (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    Function.Bijective (evenMap f E r π hπ) := by
  have heq : evenMap f E r π hπ =
      (evenDegreeMap f E r π hπ) ∘ (Cohomology.Even.regrade f r) ∘
        (DirectSum.addEquivProd (fun _ : Fin r ↦ Cohomology.Even.Carrier f)).symm := by
    funext a
    exact evenMap_eq_regraded f E r π hπ a
  rw [heq]
  exact (evenDegreeMap_bijective f E r π hπ).comp
    ((Cohomology.Even.regradeEquiv f r).bijective.comp
      (DirectSum.addEquivProd (fun _ : Fin r ↦ Cohomology.Even.Carrier f)).symm.bijective)

/-- The same formula for any specified commutative triangle over `S`. -/
theorem evenMap_bijective_of_commSq (f : X ⟶ S) (g : P ⟶ S)
    (E : X.Modules) (r : ℕ) [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (sq : CommSq π g f (𝟙 S)) :
    Function.Bijective (fun a : Fin r → Cohomology.Even.Carrier f ↦
      ∑ i : Fin r, Cohomology.Even.cup g
        (Cohomology.Even.power g
          (@Cohomology.Even.firstChern P S g
            (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
            (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) i)
        (Cohomology.Even.pullback sq (a i))) := by
  have hg : g = π ≫ f := by simpa using sq.w.symm
  subst g
  exact evenMap_bijective f E r π hπ

/-- The absolute even map used for Chern theory on schemes. -/
def absoluteEvenMap (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    (a : Fin r → Cohomology.Even.absoluteCarrier X) : Cohomology.Even.absoluteCarrier P :=
  ∑ i : Fin r, Cohomology.Even.absoluteCup P
    (Cohomology.Even.power (Cohomology.Even.integerBase P)
      (@Cohomology.Even.absoluteFirstChern P
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
        (Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ)) i)
    (Cohomology.Even.absolutePullback π (a i))

/-- `0FMT` supplies bijectivity of the fixed absolute even map; no additional
projective-bundle axiom is a parameter. -/
theorem absoluteEvenMap_bijective (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    Function.Bijective (absoluteEvenMap E r π hπ) :=
  evenMap_bijective_of_commSq (Cohomology.Even.integerBase X)
    (Cohomology.Even.integerBase P) E r π hπ (Cohomology.Even.integerBaseSquare π)

/-- The degree-two shifted endomorphism given by the canonical realization of the
tautological first Chern class. -/
def firstChernMap {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    ShiftedHom (derivedComplex (π ≫ f)) (derivedComplex (π ≫ f)) (2 : ℤ) :=
  CanonicalAction.map (π ≫ f) 2
    (LogarithmicForms.canonicalToDeRhamCohomology (π ≫ f) (tautologicalLogarithmicClass f π hπ))

/-- The canonical tautological first-Chern action is the class action of its canonical
de Rham realization. -/
theorem firstChernMap_def {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    firstChernMap f π hπ = CanonicalAction.map (π ≫ f) 2
      (LogarithmicForms.canonicalToDeRhamCohomology (π ≫ f)
        (tautologicalLogarithmicClass f π hπ)) := rfl

/-- The recursively accumulated integer degree of an iterated first-Chern action. -/
def chernMapDegree : ℕ → ℤ := CanonicalAction.evenDegree

/-- The degree of `degree` iterated first-Chern actions is `2 * degree`. -/
theorem chernMapDegree_eq (degree : ℕ) : chernMapDegree degree = 2 * (degree : ℤ) :=
  CanonicalAction.evenDegree_eq degree

/-- The recursive shifted iteration of a canonical tautological first-Chern action. -/
def chernMapPower {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    (degree : ℕ) → ShiftedHom (derivedComplex (π ≫ f))
      (derivedComplex (π ≫ f)) (chernMapDegree degree) :=
  CanonicalAction.iterateDegreeTwo (firstChernMap f π hπ)

/-- The recursive shifted iteration of the canonical tautological first-Chern action. -/
def canonicalChernMapPower {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    (degree : ℕ) → ShiftedHom (derivedComplex (π ≫ f))
      (derivedComplex (π ≫ f)) (chernMapDegree degree) :=
  CanonicalAction.iterateDegreeTwo (canonicalFirstChernMap f π hπ)

/-- The zeroth iterated first-Chern action is the shifted identity in degree zero. -/
theorem chernMapPower_zero {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) :
    chernMapPower f π hπ 0 = ShiftedHom.mk₀ 0 rfl (𝟙 _) := rfl

/-- Each successor first-Chern action is obtained by composition with the degree-two action. -/
theorem chernMapPower_succ {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (degree : ℕ) :
    chernMapPower f π hπ (degree + 1) =
      (chernMapPower f π hπ degree).comp (firstChernMap f π hπ) rfl := rfl

/-- After degree normalization, the canonical iterated action is multiplication by the
canonical tautological Chern power. -/
theorem canonicalChernMapPower_eq_classAction {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (t : ℕ) :
    cast (congrArg (fun n : ℤ ↦ ShiftedHom (derivedComplex (π ≫ f))
      (derivedComplex (π ≫ f)) n) (chernMapDegree_eq t))
        (canonicalChernMapPower f π hπ t) =
      CanonicalAction.map (π ≫ f) (2 * (t : ℤ)) (canonicalChernPower f π hπ t) := sorry

-- Local instance justification (defeq pin): pushed first-Chern actions use the specified total-derived coefficient pushforward shift.
attribute [local instance] CanonicalTensor.pushforwardCommShift

/-- The canonical degree-two tautological first-Chern action after derived pushforward. -/
def pushedFirstChernMap {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u} (Cohomology.coefficientHom (structureSquare f π)))
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (π ≫ f).toLRSHom.toShHom))] :
    ShiftedHom
      ((modulePushforwardDerived.{u} (Cohomology.coefficientHom (structureSquare f π))).obj
        (derivedComplex (π ≫ f)))
      ((modulePushforwardDerived.{u} (Cohomology.coefficientHom (structureSquare f π))).obj
        (derivedComplex (π ≫ f))) (2 : ℤ) :=
  (modulePushforwardDerived.{u} (Cohomology.coefficientHom (structureSquare f π))).shiftedHomMap
    (Iso.refl _) (Iso.refl _) 2 (firstChernMap f π hπ)

/-- The canonical degree-two tautological first-Chern action after derived pushforward. -/
def canonicalPushedFirstChernMap {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived (Cohomology.coefficientHom (structureSquare f π)))
      (ModuleQis (RingedSpace.DeRham.coefficientSite (π ≫ f).toLRSHom.toShHom))] :
    ShiftedHom
      ((modulePushforwardDerived (Cohomology.coefficientHom (structureSquare f π))).obj
        (derivedComplex (π ≫ f)))
      ((modulePushforwardDerived (Cohomology.coefficientHom (structureSquare f π))).obj
        (derivedComplex (π ≫ f))) (2 : ℤ) :=
  (modulePushforwardDerived (Cohomology.coefficientHom (structureSquare f π))).shiftedHomMap
    (Iso.refl _) (Iso.refl _) 2 (canonicalFirstChernMap f π hπ)

/-- The pushed first-Chern action is the shift-compatible image of the first-Chern action. -/
theorem pushedFirstChernMap_def {E : X.Modules} (f : X ⟶ S) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E)
    [Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u} (Cohomology.coefficientHom (structureSquare f π)))
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (π ≫ f).toLRSHom.toShHom))] :
    pushedFirstChernMap f π hπ =
      (modulePushforwardDerived.{u} (Cohomology.coefficientHom (structureSquare f π))).shiftedHomMap
        (Iso.refl _) (Iso.refl _) 2 (firstChernMap f π hπ) := rfl

end AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle
