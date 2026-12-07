module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.TensorPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Invertible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Numerical.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Numerical.TensorPower
public import ReasLib.RingTheory.Polynomial.IntegerValued

/-!
# Hilbert-polynomial family of an invertible sheaf

The derived family `n ↦ L^{⊗ n}` on `ULift ℤ`, and the numerical locus
`Coh^{P,L}_{X/B}` of coherent families with prescribed integral-twist invariants.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The index type `ℤ` at the universe of numerical invariants of `CohStack`. -/
abbrev hilbertIndex : Type u :=
  ULift.{u, 0} ℤ

/-- The derived family `n ↦ L^{⊗ n}` on `hilbertIndex`, as integral tensor powers
of the degree-zero single complex of an invertible `𝒪_X`-module. -/
def hilbertFamily (L : X.Modules) [isInvertibleObject L] :
    hilbertIndex.{u} → ModuleDerived X :=
  fun n ↦ ModuleDerived.tensorPowerInt
    ((DerivedCategory.singleFunctor X.Modules (0 : ℤ)).obj L) n.down

/-- Evaluating `hilbertFamily L` at `⟨n⟩` recovers the integral derived
tensor power of `L[0]`. -/
theorem hilbertFamily_apply (L : X.Modules) [isInvertibleObject L] (n : ℤ) :
    hilbertFamily L (⟨n⟩ : hilbertIndex.{u}) =
      ModuleDerived.tensorPowerInt
        ((DerivedCategory.singleFunctor X.Modules (0 : ℤ)).obj L) n := rfl

/-- Integral derived tensor powers of an invertible `𝒪_X`-module remain perfect. -/
theorem isPerfect_hilbertFamily (L : X.Modules) [isInvertibleObject L]
    (n : hilbertIndex.{u}) :
    ModuleDerived.IsPerfect (hilbertFamily L n) := by
  exact ModuleDerived.isPerfect_tensorPowerInt _
    (ModuleDerived.isPerfect_single_of_isInvertible L) n.down

/-- An object of `CohStack f` has Hilbert polynomial `P` with respect to `L` if
`χ(X_t, F_t ⊗ L_t^{⊗ n}) = P n` at every integer and every point of the test
scheme. -/
def Obj.HasHilbertPolynomial {f : X ⟶ B} [FinitePresentation f] (x : Obj f)
    (L : X.Modules) [isInvertibleObject L] (P : ℤ → ℤ) : Prop :=
  ∀ (n : ℤ) (t : Points (ofOver x.σ.left)),
    x.eulerChar (hilbertFamily L (⟨n⟩ : hilbertIndex.{u})) t = P n

/-- The Hilbert-polynomial condition unpacks as the pointwise Euler-characteristic
identity. -/
theorem Obj.HasHilbertPolynomial_iff {f : X ⟶ B} [FinitePresentation f]
    (x : Obj f) (L : X.Modules) [isInvertibleObject L] (P : ℤ → ℤ) :
    x.HasHilbertPolynomial L P ↔
      ∀ (n : ℤ) (t : Points (ofOver x.σ.left)),
        x.eulerChar (hilbertFamily L (⟨n⟩ : hilbertIndex.{u})) t = P n := Iff.rfl

/-- The object property of `CohStack f` cut out by Hilbert polynomial `P` with
respect to `L`, as the numerical locus of `hilbertFamily L`. -/
abbrev hilbert (f : X ⟶ B) [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) : ObjectProperty (Obj f) :=
  numerical f (hilbertFamily L) (fun n ↦ P n.down)

/-- Membership in `hilbert f L P` is `HasHilbertPolynomial`. -/
theorem mem_hilbert {f : X ⟶ B} [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) (x : Obj f) :
    hilbert f L P x ↔ x.HasHilbertPolynomial L P := by
  constructor
  · intro h n t
    exact h ⟨n⟩ t
  · intro h n t
    exact h n.down t

/-- The full subcategory of `CohStack f` on objects with Hilbert polynomial `P`
with respect to `L`. -/
abbrev Hilbert (f : X ⟶ B) [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) :=
  Numerical f (hilbertFamily L) (fun n ↦ P n.down)

/-- Package an object of `CohStack f` in the Hilbert locus as an object of
`Hilbert f L P`. -/
def Hilbert.of {f : X ⟶ B} [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) (x : Obj f) (hx : hilbert f L P x) :
    Hilbert f L P :=
  Numerical.of (hilbertFamily L) (fun n ↦ P n.down) x hx

/-- The underlying `CohStack` object of `Hilbert.of` is the supplied object. -/
theorem Hilbert.of_obj {f : X ⟶ B} [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) (x : Obj f) (hx : hilbert f L P x) :
    (Hilbert.of L P x hx).obj = x := rfl

/-- The Hilbert-polynomial substack as a category fibred in groupoids over
`Over S`. -/
abbrev toGroupoidsHilbert (f : X ⟶ B) [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) :=
  toGroupoidsNumerical f (hilbertFamily L) (fun n ↦ P n.down)
    (isPerfect_hilbertFamily L)

/-- The inclusion `Coh^{P,L}_{X/B} ⟶ Coh_{X/B}` of categories fibred in groupoids
over `Over S`. -/
abbrev Hilbert.ι (f : X ⟶ B) [FinitePresentation f] (L : X.Modules)
    [isInvertibleObject L] (P : ℤ → ℤ) :
    toGroupoidsHilbert f L P ⟶ toGroupoids f :=
  Numerical.ι f (hilbertFamily L) (fun n ↦ P n.down) (isPerfect_hilbertFamily L)

/-- Membership in an integer-valued rational Hilbert locus means that the polynomial
agrees with every integral-twist Euler characteristic at every test-scheme point. -/
theorem mem_hilbert_iff (f : X ⟶ B) [FinitePresentation f] [Separated f]
    (L : X.Modules) [isInvertibleObject L] (p : Polynomial ℚ)
    (hp : p.IsIntegerValued) (x : Obj f) :
    hilbert f L hp.evalInt x ↔
      ∀ (n : ℤ) (t : Points (ofOver x.σ.left)),
        p.eval (n : ℚ) = (x.eulerChar (hilbertFamily L ⟨n⟩) t : ℚ) := by
  rw [mem_hilbert]
  constructor
  · intro h n t
    have hs := hp.evalInt_spec n
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at hs
    rw [← hs]
    exact congrArg (fun z : ℤ ↦ (z : ℚ)) (h n t).symm
  · intro h n t
    apply Int.cast_injective (α := ℚ)
    have hs := hp.evalInt_spec n
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at hs
    rw [hs]
    exact (h n t).symm

private theorem hilbert_eulerChar_eq_of_iso {f : X ⟶ B} [FinitePresentation f]
    (x : Obj f) {E F : ModuleDerived X} (e : E ≅ F) :
    x.eulerChar E = x.eulerChar F := by
  apply ModuleDerived.fiberEulerChar_eq_of_iso
  exact (Modules.moduleDerivedPushforward (fiberToBase f x.σ)).mapIso
    ((DerivedCategory.DerivedTensor.Right.functor
      ((DerivedCategory.singleFunctor (fiber f x.σ).Modules (0 : ℤ)).obj x.module)).mapIso
      ((ModuleDerived.pullback (fiberToTotal f x.σ)).mapIso e))

private theorem hilbert_openImmersion_numerical_of_eq (f : X ⟶ B) [FinitePresentation f]
    {I J : Type u} (E : I → ModuleDerived X) (P : I → ℤ)
    (hE : ∀ i, ModuleDerived.IsPerfect (E i))
    (F : J → ModuleDerived X) (Q : J → ℤ)
    (hF : ∀ j, ModuleDerived.IsPerfect (F j))
    (h : numerical f E P = numerical f F Q)
    (hopen : OpenImmersion (Numerical.ι f E P hE)) :
    OpenImmersion (Numerical.ι f F Q hF) := by
  let sub (R : ObjectProperty (Obj f))
      (hR : Functor.IsFibered.InGroupoids (R.ι ⋙ p f)) :
      FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S) :=
    ⟨BasedCategory.ofFunctor (R.ι ⋙ p f), hR⟩
  let incl (R : ObjectProperty (Obj f))
      (hR : Functor.IsFibered.InGroupoids (R.ι ⋙ p f)) :
      sub R hR ⟶ toGroupoids f :=
    FiberedCategoryOver.Groupoids.ofBasedFunctor (BasedFunctor.ofFunctor R.ι rfl)
  change OpenImmersion (incl _ (isFiberedInGroupoids_numerical f F Q hF))
  change OpenImmersion (incl _ (isFiberedInGroupoids_numerical f E P hE)) at hopen
  have transport (R R' : ObjectProperty (Obj f)) (heq : R = R')
      (hR : Functor.IsFibered.InGroupoids (R.ι ⋙ p f))
      (hR' : Functor.IsFibered.InGroupoids (R'.ι ⋙ p f))
      (ho : OpenImmersion (incl R hR)) : OpenImmersion (incl R' hR') := by
    subst R'
    exact ho
  exact transport _ _ h _ _ hopen

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the locus with prescribed integral-twist Euler characteristics
of an invertible module is an open immersion. -/
instance instOpenImmersion_ι_hilbert (f : X ⟶ B)
    [FinitePresentation f] [Separated f] (L : X.Modules) [isInvertibleObject L]
    (P : ℤ → ℤ) :
    CohStack.OpenImmersion (Hilbert.ι f L P) := by
  let E : Fin 1 → ModuleDerived X :=
    fun _ ↦ (DerivedCategory.singleFunctor X.Modules (0 : ℤ)).obj L
  let Q : ModuleDerived.tensorPowerIndex 1 → ℤ := fun n ↦ P (n.down 0)
  have hE (i : Fin 1) : ModuleDerived.IsPerfect (E i) :=
    ModuleDerived.isPerfect_single_of_isInvertible L
  have heq : numerical f (ModuleDerived.tensorPowerFamily E) Q = hilbert f L P := by
    funext x
    apply propext
    have hχ (n : ModuleDerived.tensorPowerIndex 1) :
        x.eulerChar (ModuleDerived.tensorPowerFamily E n) =
          x.eulerChar (hilbertFamily L ⟨n.down 0⟩) := by
      apply hilbert_eulerChar_eq_of_iso
      simp only [ModuleDerived.tensorPowerFamily, List.ofFn_succ, List.ofFn_zero,
        List.foldl_cons, List.foldl_nil]
      let K := hilbertFamily L ⟨n.down 0⟩
      let unitIso := @asIso _ _ _ _ (ModuleDerived.dualUnitTensorEvaluation K)
        (ModuleDerived.dualUnitTensorEvaluation_isIso K)
      exact (DerivedCategory.DerivedTensor.Right.functor K).mapIso
          ((DerivedCategory.singleFunctor X.Modules (0 : ℤ)).mapIso
            (Modules.structureModuleIsoTensorUnit X)) ≪≫
        DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp K _ ≪≫
          unitIso
    constructor
    · intro hx n t
      have ht := hx ⟨fun _ ↦ n.down⟩ t
      rw [hχ] at ht
      exact ht
    · intro hx n t
      change x.eulerChar (ModuleDerived.tensorPowerFamily E n) t = Q n
      rw [hχ]
      exact hx ⟨n.down 0⟩ t
  exact hilbert_openImmersion_numerical_of_eq f _ Q
    (fun n ↦ ModuleDerived.isPerfect_tensorPowerFamily E hE n)
    (hilbertFamily L) (fun n ↦ P n.down) (isPerfect_hilbertFamily L) heq
    (Numerical.instOpenImmersionTensorPower f E hE Q)

/-- At every test-scheme point, the integral-twist Euler characteristics agree at
all integers with a unique integer-valued rational polynomial. -/
theorem existsUnique_hilbertPolynomial (f : X ⟶ B) [FinitePresentation f]
    [Separated f] (L : X.Modules) [isInvertibleObject L] (x : Obj f)
    (t : Points (ofOver x.σ.left)) :
    ∃! p : Polynomial ℚ, p.IsIntegerValued ∧
      ∀ n : ℤ, p.eval (n : ℚ) = (x.eulerChar (hilbertFamily L ⟨n⟩) t : ℚ) := sorry

/-- A coherent family over a test scheme with a point belongs to at most one
integer-valued rational Hilbert-polynomial locus. -/
theorem eq_of_mem_hilbert (f : X ⟶ B) [FinitePresentation f] [Separated f]
    (L : X.Modules) [isInvertibleObject L] (p q : Polynomial ℚ)
    (hp : p.IsIntegerValued) (hq : q.IsIntegerValued) (x : Obj f)
    (hT : Nonempty (Points (ofOver x.σ.left))) (hxp : hilbert f L hp.evalInt x)
    (hxq : hilbert f L hq.evalInt x) : p = q := by
  obtain ⟨t⟩ := hT
  apply hp.evalInt_injective hq
  intro n
  exact ((mem_hilbert L hp.evalInt x).mp hxp n t).symm.trans
    ((mem_hilbert L hq.evalInt x).mp hxq n t)

/-- The point locus where every integral-twist Euler characteristic equals a
prescribed integer-valued function. -/
def Obj.hilbertLocus {f : X ⟶ B} [FinitePresentation f] (x : Obj f)
    (L : X.Modules) [isInvertibleObject L] (P : ℤ → ℤ) :
    Set (Points (ofOver x.σ.left)) :=
  {t | ∀ n : ℤ, x.eulerChar (hilbertFamily L ⟨n⟩) t = P n}

/-- A family belongs to a Hilbert locus exactly when its point locus is the whole
test scheme. -/
theorem Obj.hilbertLocus_eq_univ_iff {f : X ⟶ B} [FinitePresentation f]
    (x : Obj f) (L : X.Modules) [isInvertibleObject L] (P : ℤ → ℤ) :
    x.hilbertLocus L P = Set.univ ↔ hilbert f L P x := by
  rw [mem_hilbert, Obj.HasHilbertPolynomial_iff]
  change {t | ∀ n : ℤ, x.eulerChar (hilbertFamily L ⟨n⟩) t = P n} = Set.univ ↔ _
  simp only [Set.eq_univ_iff_forall, Set.mem_setOf_eq]
  exact ⟨fun h n t ↦ h t n, fun h t n ↦ h n t⟩

/-- Every locus of prescribed integral-twist Euler characteristics is open and
closed in the point space of the test scheme. -/
theorem Obj.isClopen_hilbertLocus {f : X ⟶ B} [FinitePresentation f] [Separated f]
    (x : Obj f) (L : X.Modules) [isInvertibleObject L] (P : ℤ → ℤ) :
    IsClopen (x.hilbertLocus L P) := sorry

/-- Hilbert point loci pull back along every morphism of coherent families. -/
theorem Obj.hilbertLocus_natural {f : X ⟶ B} [FinitePresentation f]
    {x y : Obj f} (α : Hom x y) (L : X.Modules) [isInvertibleObject L]
    (P : ℤ → ℤ) :
    x.hilbertLocus L P =
      Points.map (ofOverMap α.base.left) ⁻¹' y.hilbertLocus L P := by
  ext t
  change (∀ n : ℤ, x.eulerChar (hilbertFamily L ⟨n⟩) t = P n) ↔
    (∀ n : ℤ, y.eulerChar (hilbertFamily L ⟨n⟩)
      (Points.map (ofOverMap α.base.left) t) = P n)
  have h (n : ℤ) := congrFun
    (α.eulerChar_comp (hilbertFamily L ⟨n⟩) (isPerfect_hilbertFamily L ⟨n⟩)) t
  simp only [Function.comp_apply] at h
  simp only [h]

/-- Distinct integer-valued rational polynomials have disjoint Hilbert point loci. -/
theorem Obj.hilbertLocus_pairwiseDisjoint {f : X ⟶ B} [FinitePresentation f]
    (x : Obj f) (L : X.Modules) [isInvertibleObject L] :
    Pairwise (fun p q : {p : Polynomial ℚ // p.IsIntegerValued} ↦
      Disjoint (x.hilbertLocus L p.property.evalInt)
        (x.hilbertLocus L q.property.evalInt)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro t hp hq
  apply hpq
  apply Subtype.ext
  apply p.property.evalInt_injective q.property
  intro n
  exact (hp n).symm.trans (hq n)

/-- The Hilbert point loci indexed by all integer-valued rational polynomials cover
the entire point space of every test scheme. -/
theorem Obj.iUnion_hilbertLocus {f : X ⟶ B} [FinitePresentation f] [Separated f]
    (x : Obj f) (L : X.Modules) [isInvertibleObject L] :
    (⋃ p : {p : Polynomial ℚ // p.IsIntegerValued},
      x.hilbertLocus L p.property.evalInt) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨p, ⟨hp, h⟩, _⟩ := existsUnique_hilbertPolynomial f L x t
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p, hp⟩, ?_⟩
  intro n
  apply Int.cast_injective (α := ℚ)
  have hs := hp.evalInt_spec n
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at hs
  rw [hs]
  exact (h n).symm

/-- A coherent family over a connected test scheme belongs to a Hilbert locus for
some integer-valued rational polynomial. -/
theorem exists_mem_hilbert_of_isConnected (f : X ⟶ B) [FinitePresentation f]
    [Separated f] (L : X.Modules) [isInvertibleObject L] (x : Obj f)
    [ConnectedSpace x.σ.left.left] :
    ∃ p : Polynomial ℚ, ∃ hp : p.IsIntegerValued, hilbert f L hp.evalInt x := by
  letI : ConnectedSpace (Points (ofOver x.σ.left)) :=
    (ofOver.pointsHomeomorph x.σ.left).connectedSpace_iff.mp inferInstance
  obtain ⟨t⟩ := (inferInstance : Nonempty (Points (ofOver x.σ.left)))
  obtain ⟨p, ⟨hp, h⟩, _⟩ := existsUnique_hilbertPolynomial f L x t
  have ht : t ∈ x.hilbertLocus L hp.evalInt := by
    intro n
    apply Int.cast_injective (α := ℚ)
    have hs := hp.evalInt_spec n
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at hs
    rw [hs]
    exact (h n).symm
  exact ⟨p, hp, (x.hilbertLocus_eq_univ_iff L hp.evalInt).mp
    ((x.isClopen_hilbertLocus L hp.evalInt).eq_univ ⟨t, ht⟩)⟩

end AlgebraicGeometry.AlgebraicSpace.CohStack
