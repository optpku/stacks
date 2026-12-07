module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Data.Finite.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.Scheme.Automorphism.UniversalFamily
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.ClosedImmersion
public import ReasLib.CategoryTheory.Limits.Shapes.Equalizer
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-!
# A non-reduced automorphism group of a fat-point pushout

This file records the glued curve obtained by identifying two copies of the projective line along
three double points, together with the dual-number automorphism that shows `Aut` is non-reduced.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial
open scoped AlgebraicGeometry DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.FatPointPushout

variable {k : Type u} [Field k]

local instance [CharP k 2] : CharP (DualNumber k) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap k (DualNumber k)) (CharTwo.two_eq_zero (R := k))

/-- The square of the maximal ideal at a `k`-point `a` of the affine line. -/
def doublePointIdeal (a : k) : Ideal (Polynomial k) :=
  Ideal.span ({X - C a} : Set (Polynomial k)) ^ 2

/-- Membership in `doublePointIdeal a` means divisibility by `(X - C a)^2`. -/
theorem mem_doublePointIdeal {a : k} {f : Polynomial k} :
    f ∈ doublePointIdeal a ↔ ∃ g : Polynomial k, f = g * (X - C a) ^ 2 := by
  rw [doublePointIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact exists_congr fun g ↦ eq_comm

/-- The fat point `Spec(k[t] / (t - a)^2)`. -/
abbrev doublePoint (a : k) : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k ⧸ doublePointIdeal a))

/-- The coordinate ring of one fat point. -/
abbrev doublePointRing (a : k) : Type u :=
  Polynomial k ⧸ doublePointIdeal a

/-- The closed thickening `T` is the coproduct of the three fat points. -/
def thickening (a b c : k) : Scheme.{u} :=
  doublePoint a ⨿ (doublePoint b ⨿ doublePoint c)

/-- The standard identification of the projective-line affine chart with `Spec(k[t])`. -/
def affineLineIso :
    ProjectiveLine.affineLine k ≅ Spec (CommRingCat.of (Polynomial k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso
        (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).toRingEquiv).op.symm

/-- The open immersion `A^1_k ⊂ P^1_k` realized on `Spec(k[t])`. -/
def affineLineι : Spec (CommRingCat.of (Polynomial k)) ⟶ ProjectiveLine.scheme k :=
  affineLineIso.inv ≫ (ProjectiveLine.chartXIso k).inv ≫ (ProjectiveLine.chartX k).ι

/-- The concrete affine chart respects the structure morphism to the base field. -/
private theorem affineLineι_toSpec :
    affineLineι (k := k) ≫ ProjectiveLine.toSpec k =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  have hchart : (ProjectiveLine.chartXIso k).hom ≫
      (𝔸(ULift.{u} (Fin 1); Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) =
        (ProjectiveLine.chartX k).ι ≫ ProjectiveLine.toSpec k := by
    apply (cancel_epi (Proj.basicOpenIsoSpec (ProjectiveSpace.grading k 1)
      (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.isHomogeneous_X k 0)
        Nat.zero_lt_one).inv).mp
    simp only [ProjectiveLine.chartXIso, ProjectiveSpace.CoordinateChart.iso,
      ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Category.assoc,
      Iso.inv_hom_id_assoc]
    erw [AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) (CommRingCat.of k)]
    erw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
    simp only [ProjectiveLine.toSpec, ProjectiveSpace.toSpec, Proj.awayι_toSpecZero_assoc]
    simp only [Iso.symm_hom, Functor.mapIso_inv,
      Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp]
    erw [← Spec.map_comp]
    congr 1
    ext r : 2
    change ProjectiveSpace.affineChartHom (R := k) 1 0 Equiv.ulift.symm
      (MvPolynomial.C r) = _
    simp [ProjectiveSpace.affineChartHom, ProjectiveSpace.coefficientToCoordinateAway]
    congr 1
  simp only [affineLineι, Category.assoc, ← hchart, Iso.inv_hom_id_assoc]
  simp only [affineLineIso, Iso.trans_inv, Category.assoc]
  rw [AffineSpace.SpecIso_inv_over]
  simp only [Functor.mapIso_inv, Iso.symm_inv, Iso.op_hom, Scheme.Spec_map,
    ← Spec.map_comp]
  congr 1
  ext r : 2
  simp

/-- The canonical closed immersion of one fat point into the affine line. -/
def doublePointToAffineLine (a : k) :
    doublePoint a ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (doublePointIdeal a)))

/-- The closed immersion of one fat point into `P^1_k` along `A^1_k`. -/
def doublePointToProjectiveLine (a : k) :
    doublePoint a ⟶ ProjectiveLine.scheme k :=
  doublePointToAffineLine a ≫ affineLineι

/-- The closed immersion `T ⟶ P^1_k` of the three fat points. -/
def closedImmersion (a b c : k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : thickening a b c ⟶ ProjectiveLine.scheme k :=
  coprod.desc (doublePointToProjectiveLine a)
    (coprod.desc (doublePointToProjectiveLine b) (doublePointToProjectiveLine c))

set_option backward.isDefEq.respectTransparency false in
/-- The morphism `T ⟶ P^1_k` is a closed immersion when `a, b, c` are pairwise distinct. -/
theorem closedImmersion_isClosedImmersion [IsAlgClosed k] [CharP k 2]
    (a b c : k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsClosedImmersion (closedImmersion a b c hab hbc hca) := by
  let q : Polynomial k →+* doublePointRing a × doublePointRing b × doublePointRing c :=
    RingHom.prod (Ideal.Quotient.mk (doublePointIdeal a))
      (RingHom.prod (Ideal.Quotient.mk (doublePointIdeal b))
        (Ideal.Quotient.mk (doublePointIdeal c)))
  have hq : Function.Surjective q := by
    let v : Fin 3 → k := ![a, b, c]
    have hv : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have hpair : Pairwise (fun i j : Fin 3 ↦
        IsCoprime (doublePointIdeal (v i)) (doublePointIdeal (v j))) := by
      intro i j hij
      apply IsCoprime.pow
      exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
        (Polynomial.pairwise_coprime_X_sub_C hv hij)
    intro x
    let y : (i : Fin 3) → Polynomial k ⧸ doublePointIdeal (v i) :=
      Fin.cases x.1 (Fin.cases x.2.1 (Fin.cases x.2.2 (fun i ↦ Fin.elim0 i)))
    obtain ⟨p, hp⟩ := Ideal.pi_quotient_surjective hpair y
    refine ⟨p, ?_⟩
    apply Prod.ext
    · exact hp 0
    · exact Prod.ext (hp 1) (hp 2)
  let e : thickening a b c ⟶
      Spec (CommRingCat.of (doublePointRing a × doublePointRing b × doublePointRing c)) :=
    coprod.map (𝟙 (doublePoint a)) (coprodSpec (doublePointRing b) (doublePointRing c)) ≫
      coprodSpec (doublePointRing a) (doublePointRing b × doublePointRing c)
  haveI : IsIso e := by dsimp [e]; infer_instance
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom q)) :=
    IsClosedImmersion.spec_of_surjective _ hq
  have he : e ≫ Spec.map (CommRingCat.ofHom q) =
      coprod.desc (doublePointToAffineLine a)
        (coprod.desc (doublePointToAffineLine b) (doublePointToAffineLine c)) := by
    apply coprod.hom_ext
    · simp [e, coprodSpec, doublePointToAffineLine, Category.assoc, ← Spec.map_comp, q]
      congr 1
    · simp only [e, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc]
      apply coprod.hom_ext
      · simp [coprodSpec, doublePointToAffineLine, Category.assoc, ← Spec.map_comp, q]
        congr 1
      · simp [coprodSpec, doublePointToAffineLine, Category.assoc, ← Spec.map_comp, q]
        congr 1
  haveI : IsOpenImmersion (affineLineι (k := k)) := by
    dsimp [affineLineι]
    infer_instance
  haveI : Mono (closedImmersion a b c hab hbc hca) := by
    have hfactor : closedImmersion a b c hab hbc hca =
        (e ≫ Spec.map (CommRingCat.ofHom q)) ≫ affineLineι := by
      rw [he]
      simp only [coprod.desc_comp, closedImmersion, doublePointToProjectiveLine]
    rw [hfactor]
    infer_instance
  letI : IsSeparated (ProjectiveLine.toSpec k) := ProjectiveLine.toSpec_isSeparated k
  have hfinite (d : k) : IsFinite (doublePointToProjectiveLine d) := by
    letI : Module.Finite k (doublePointRing d) := by
      letI : Module.Finite k (Polynomial k ⧸ Ideal.span {(X - C d) ^ 2}) :=
        ((Polynomial.monic_X_sub_C d).pow 2).finite_quotient
      apply Module.Finite.equiv (Ideal.quotientEquivAlgOfEq k
        (show Ideal.span {(X - C d) ^ 2} = doublePointIdeal d by
          rw [doublePointIdeal, Ideal.span_singleton_pow])).toLinearEquiv
    haveI : IsFinite (doublePointToProjectiveLine d ≫ ProjectiveLine.toSpec k) := by
      rw [doublePointToProjectiveLine, Category.assoc, affineLineι_toSpec,
        doublePointToAffineLine, ← Spec.map_comp]
      change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (doublePointRing d))))
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    exact IsFinite.of_comp _ (ProjectiveLine.toSpec k)
  letI := hfinite a
  letI := hfinite b
  letI := hfinite c
  apply (IsClosedImmersion.iff_isFinite_and_mono _).mpr
  refine ⟨?_, inferInstance⟩
  dsimp [closedImmersion]
  infer_instance

attribute [instance] closedImmersion_isClosedImmersion

/-- The pushout `X` of two copies of `P^1_k` along `closedImmersion`. -/
def scheme [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Scheme.{u} :=
  pushout (closedImmersion a b c hab hbc hca)
    (closedImmersion a b c hab hbc hca)

/-- The coprojection of the first projective line into the pushout `X`. -/
def leftInclusion [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ProjectiveLine.scheme k ⟶ scheme a b c hab hbc hca :=
  pushout.inl (closedImmersion a b c hab hbc hca)
    (closedImmersion a b c hab hbc hca)

/-- The coprojection of the second projective line into the pushout `X`. -/
def rightInclusion [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ProjectiveLine.scheme k ⟶ scheme a b c hab hbc hca :=
  pushout.inr (closedImmersion a b c hab hbc hca)
    (closedImmersion a b c hab hbc hca)

/-- `scheme a b c hab hbc hca` is the pushout of `closedImmersion` against itself. -/
theorem scheme_isPushout [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsPushout (closedImmersion a b c hab hbc hca) (closedImmersion a b c hab hbc hca)
      (leftInclusion a b c hab hbc hca) (rightInclusion a b c hab hbc hca) := by
  exact IsPushout.of_hasPushout _ _

/-- The structure morphism of the pushout `X` to `Spec k`. -/
def schemeToSpec [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    scheme a b c hab hbc hca ⟶ Spec (CommRingCat.of k) :=
  pushout.desc (ProjectiveLine.toSpec k) (ProjectiveLine.toSpec k) rfl

/-- The pushout `X` as a scheme over `Spec k`. -/
def schemeOver [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : SchemeOverField k :=
  Over.mk (schemeToSpec a b c hab hbc hca)

/-- The coproduct of two affine lines, used as the source of the affine open `U`. -/
def affineCoprod (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k)) ⨿ Spec (CommRingCat.of (Polynomial k))

/-- The morphism `A^1_k ⨿ A^1_k ⟶ X` induced by the two affine charts. -/
def affineCoprodToScheme [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    affineCoprod k ⟶ scheme a b c hab hbc hca :=
  coprod.desc (affineLineι ≫ leftInclusion a b c hab hbc hca)
    (affineLineι ≫ rightInclusion a b c hab hbc hca)

/-- The pair of infinity points of the two projective-line branches in `X`. -/
def infinityPair [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : Set (scheme a b c hab hbc hca) :=
  {(leftInclusion a b c hab hbc hca).base (ProjectiveLine.infinityPoint k),
    (rightInclusion a b c hab hbc hca).base (ProjectiveLine.infinityPoint k)}

/-- A point lies in `infinityPair` exactly when it is one of the two infinity images. -/
theorem mem_infinityPair [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (x : scheme a b c hab hbc hca) :
    x ∈ infinityPair a b c hab hbc hca ↔
      x = (leftInclusion a b c hab hbc hca).base (ProjectiveLine.infinityPoint k) ∨
        x = (rightInclusion a b c hab hbc hca).base (ProjectiveLine.infinityPoint k) := by
  simp [infinityPair]

/-- The two infinity points form a closed subset of `X`. -/
theorem isClosed_infinityPair [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsClosed (infinityPair a b c hab hbc hca) := by
  letI : IsSeparated (ProjectiveLine.toSpec k) := ProjectiveLine.toSpec_isSeparated k
  letI : IsClosedImmersion (ProjectiveLine.infinitySection k ≫ ProjectiveLine.toSpec k) := by
    rw [ProjectiveLine.infinitySection_toSpec]
    infer_instance
  letI : IsClosedImmersion (ProjectiveLine.infinitySection k) :=
    IsClosedImmersion.of_comp _ (ProjectiveLine.toSpec k)
  have hInfinity : IsClosed ({ProjectiveLine.infinityPoint k} : Set (ProjectiveLine.scheme k)) := by
    have h := (Scheme.Hom.isClosedEmbedding (ProjectiveLine.infinitySection k)).isClosedMap
      {IsLocalRing.closedPoint k} isClosed_singleton
    have hset : (ProjectiveLine.infinitySection k) '' {IsLocalRing.closedPoint k} =
        ({ProjectiveLine.infinityPoint k} : Set (ProjectiveLine.scheme k)) := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y = IsLocalRing.closedPoint k := hy
        subst y
        rfl
      · intro hx
        exact ⟨IsLocalRing.closedPoint k, rfl, hx.symm⟩
    exact hset ▸ h
  letI : IsClosedImmersion (leftInclusion a b c hab hbc hca) := by
    exact Scheme.Pushout.ClosedImmersion.instInlIsClosedImmersion
      (closedImmersion a b c hab hbc hca) (closedImmersion a b c hab hbc hca)
  letI : IsClosedImmersion (rightInclusion a b c hab hbc hca) := by
    exact Scheme.Pushout.ClosedImmersion.instInrIsClosedImmersion
      (closedImmersion a b c hab hbc hca) (closedImmersion a b c hab hbc hca)
  simpa only [Set.image_singleton, Set.singleton_union, infinityPair] using
    ((Scheme.Hom.isClosedEmbedding (leftInclusion a b c hab hbc hca)).isClosedMap _ hInfinity).union
      ((Scheme.Hom.isClosedEmbedding (rightInclusion a b c hab hbc hca)).isClosedMap _ hInfinity)

/-- The affine open `U ⊂ X` is the complement of the two infinity points, i.e. the image of
`A^1_k ⨿ A^1_k`. -/
def affineOpen [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : (scheme a b c hab hbc hca).Opens :=
  ⟨(infinityPair a b c hab hbc hca)ᶜ, (isClosed_infinityPair a b c hab hbc hca).isOpen_compl⟩

/-- As a set, `affineOpen` is the image of `A^1_k ⨿ A^1_k` in `X`. -/
theorem affineOpen_eq_range [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (affineOpen a b c hab hbc hca : Set (scheme a b c hab hbc hca)) =
      Set.range (affineCoprodToScheme a b c hab hbc hca).base := sorry

/-- The complement of the two infinity points is an affine open of `X`. -/
theorem affineOpen_isAffineOpen [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsAffineOpen (affineOpen a b c hab hbc hca) := sorry

/-- The left affine chart `A^1_k ⟶ X`. -/
def affineChartLeft [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Spec (CommRingCat.of (Polynomial k)) ⟶ scheme a b c hab hbc hca :=
  affineLineι ≫ leftInclusion a b c hab hbc hca

/-- The right affine chart `A^1_k ⟶ X`. -/
def affineChartRight [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Spec (CommRingCat.of (Polynomial k)) ⟶ scheme a b c hab hbc hca :=
  affineLineι ≫ rightInclusion a b c hab hbc hca

/-- The left affine chart lands in the affine open `U`. -/
theorem affineChartLeft_preimage_affineOpen [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ⊤ ≤ affineChartLeft a b c hab hbc hca ⁻¹ᵁ affineOpen a b c hab hbc hca := by
  intro x hx
  change (affineChartLeft a b c hab hbc hca).base x ∈
    (affineOpen a b c hab hbc hca : Set (scheme a b c hab hbc hca))
  rw [affineOpen_eq_range]
  refine ⟨(coprod.inl : Spec (CommRingCat.of (Polynomial k)) ⟶ affineCoprod k).base x, ?_⟩
  change ((coprod.inl : Spec (CommRingCat.of (Polynomial k)) ⟶ affineCoprod k) ≫ affineCoprodToScheme a b c hab hbc hca).base x = _
  rw [affineCoprodToScheme, coprod.inl_desc]
  rfl

/-- The right affine chart lands in the affine open `U`. -/
theorem affineChartRight_preimage_affineOpen [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ⊤ ≤ affineChartRight a b c hab hbc hca ⁻¹ᵁ affineOpen a b c hab hbc hca := by
  intro x hx
  change (affineChartRight a b c hab hbc hca).base x ∈
    (affineOpen a b c hab hbc hca : Set (scheme a b c hab hbc hca))
  rw [affineOpen_eq_range]
  refine ⟨(coprod.inr : Spec (CommRingCat.of (Polynomial k)) ⟶ affineCoprod k).base x, ?_⟩
  change ((coprod.inr : Spec (CommRingCat.of (Polynomial k)) ⟶ affineCoprod k) ≫ affineCoprodToScheme a b c hab hbc hca).base x = _
  rw [affineCoprodToScheme, coprod.inr_desc]
  rfl

/-- The left parallel arrow of the equalizer, reducing the first factor at `a, b, c`. -/
def equalizerLeft (a b c : k) :
    Polynomial k × Polynomial k →+* doublePointRing a × doublePointRing b × doublePointRing c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdeal a)).comp (RingHom.fst (Polynomial k) (Polynomial k)))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdeal b)).comp (RingHom.fst (Polynomial k) (Polynomial k)))
      ((Ideal.Quotient.mk (doublePointIdeal c)).comp (RingHom.fst (Polynomial k) (Polynomial k))))

/-- The right parallel arrow of the equalizer, reducing the second factor at `a, b, c`. -/
def equalizerRight (a b c : k) :
    Polynomial k × Polynomial k →+* doublePointRing a × doublePointRing b × doublePointRing c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdeal a)).comp (RingHom.snd (Polynomial k) (Polynomial k)))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdeal b)).comp (RingHom.snd (Polynomial k) (Polynomial k)))
      ((Ideal.Quotient.mk (doublePointIdeal c)).comp (RingHom.snd (Polynomial k) (Polynomial k))))

/-- The canonical map on sections `Γ(X, U) ⟶ k[t] × k[t]` induced by the two affine charts. -/
def sectionsToAffineCharts [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Γ(scheme a b c hab hbc hca, affineOpen a b c hab hbc hca) ⟶
      CommRingCat.of (Polynomial k × Polynomial k) :=
  CommRingCat.ofHom
    (RingHom.prod
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom).comp
        (CommRingCat.Hom.hom
          ((affineChartLeft a b c hab hbc hca).appLE (affineOpen a b c hab hbc hca) ⊤
            (affineChartLeft_preimage_affineOpen a b c hab hbc hca))))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom).comp
        (CommRingCat.Hom.hom
          ((affineChartRight a b c hab hbc hca).appLE (affineOpen a b c hab hbc hca) ⊤
            (affineChartRight_preimage_affineOpen a b c hab hbc hca)))))

/-- Equal morphisms on an affine overlap give equal maps on sections. -/
private theorem section_comparison {X : Scheme.{u}} {R S : CommRingCat.{u}} (q : R ⟶ S)
    (f g : Spec R ⟶ X) (h : Spec.map q ≫ f = Spec.map q ≫ g)
    (U : X.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
    f.appLE U ⊤ hf ≫ (Scheme.ΓSpecIso R).hom ≫ q =
      g.appLE U ⊤ hg ≫ (Scheme.ΓSpecIso R).hom ≫ q := by
  have happ {p r : Spec S ⟶ X} (hp : ⊤ ≤ p ⁻¹ᵁ U) (hr : ⊤ ≤ r ⁻¹ᵁ U)
      (e : p = r) : p.appLE U ⊤ hp = r.appLE U ⊤ hr := by
    subst r
    rfl
  simp only [← Scheme.ΓSpecIso_naturality, ← Category.assoc]
  change (f.appLE U ⊤ hf ≫ (Spec.map q).appLE ⊤ ⊤ (by simp)) ≫
      (Scheme.ΓSpecIso S).hom =
    (g.appLE U ⊤ hg ≫ (Spec.map q).appLE ⊤ ⊤ (by simp)) ≫
      (Scheme.ΓSpecIso S).hom
  erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun t ↦ t ≫ (Scheme.ΓSpecIso S).hom) (happ _ _ h)

/-- The two affine-chart restrictions equalize the parallel arrows `k[t] × k[t] ⇉ ∏ k[t]/(t - p)^2`. -/
theorem sectionsToAffineCharts_equalizes [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sectionsToAffineCharts a b c hab hbc hca ≫ CommRingCat.ofHom (equalizerLeft a b c) =
      sectionsToAffineCharts a b c hab hbc hca ≫
        CommRingCat.ofHom (equalizerRight a b c) := by
  have H : closedImmersion a b c hab hbc hca ≫ leftInclusion a b c hab hbc hca =
      closedImmersion a b c hab hbc hca ≫ rightInclusion a b c hab hbc hca :=
    pushout.condition
  have ha : doublePointToAffineLine a ≫ affineChartLeft a b c hab hbc hca =
      doublePointToAffineLine a ≫ affineChartRight a b c hab hbc hca := by
    have h := congrArg (fun f : thickening a b c ⟶ scheme a b c hab hbc hca ↦
      (coprod.inl : doublePoint a ⟶ thickening a b c) ≫ f) H
    dsimp only [thickening, closedImmersion] at h
    simpa only [coprod.inl_desc_assoc, doublePointToProjectiveLine,
      affineChartLeft, affineChartRight, Category.assoc] using h
  have hb : doublePointToAffineLine b ≫ affineChartLeft a b c hab hbc hca =
      doublePointToAffineLine b ≫ affineChartRight a b c hab hbc hca := by
    have h := congrArg (fun f : thickening a b c ⟶ scheme a b c hab hbc hca ↦
      (coprod.inl : doublePoint b ⟶ doublePoint b ⨿ doublePoint c) ≫ coprod.inr ≫ f) H
    dsimp only [thickening, closedImmersion] at h
    simpa only [coprod.inr_desc_assoc, coprod.inl_desc_assoc,
      doublePointToProjectiveLine, affineChartLeft, affineChartRight, Category.assoc] using h
  have hc : doublePointToAffineLine c ≫ affineChartLeft a b c hab hbc hca =
      doublePointToAffineLine c ≫ affineChartRight a b c hab hbc hca := by
    have h := congrArg (fun f : thickening a b c ⟶ scheme a b c hab hbc hca ↦
      (coprod.inr : doublePoint c ⟶ doublePoint b ⨿ doublePoint c) ≫ coprod.inr ≫ f) H
    dsimp only [thickening, closedImmersion] at h
    simpa only [coprod.inr_desc_assoc, doublePointToProjectiveLine,
      affineChartLeft, affineChartRight, Category.assoc] using h
  have hsections (d : k)
      (hd : doublePointToAffineLine d ≫ affineChartLeft a b c hab hbc hca =
        doublePointToAffineLine d ≫ affineChartRight a b c hab hbc hca) :=
    section_comparison (CommRingCat.ofHom (Ideal.Quotient.mk (doublePointIdeal d)))
      (affineChartLeft a b c hab hbc hca) (affineChartRight a b c hab hbc hca) hd
      (affineOpen a b c hab hbc hca)
      (affineChartLeft_preimage_affineOpen a b c hab hbc hca)
      (affineChartRight_preimage_affineOpen a b c hab hbc hca)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (hsections a ha) x
  · apply Prod.ext
    · exact ConcreteCategory.congr_hom (hsections b hb) x
    · exact ConcreteCategory.congr_hom (hsections c hc) x

/-- The square of the principal ideal generated by `X - C (algebraMap k (DualNumber k) a)` in `Polynomial (DualNumber k)`. -/
def doublePointIdealDualNumber (a : k) : Ideal (Polynomial (DualNumber k)) :=
  Ideal.span ({X - C (algebraMap k (DualNumber k) a)} : Set (Polynomial (DualNumber k))) ^ 2

/-- The dual-number coordinate ring of one fat point. -/
abbrev doublePointRingDualNumber (a : k) : Type u :=
  Polynomial (DualNumber k) ⧸ doublePointIdealDualNumber a

/-- The left equalizer leg after base change to the dual numbers. -/
def equalizerLeftDualNumber (a b c : k) :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →+*
      doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
      (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdealDualNumber b)).comp
        (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
      ((Ideal.Quotient.mk (doublePointIdealDualNumber c)).comp
        (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k)))))

/-- The right equalizer leg after base change to the dual numbers. -/
def equalizerRightDualNumber (a b c : k) :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →+*
      doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
      (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdealDualNumber b)).comp
        (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
      ((Ideal.Quotient.mk (doublePointIdealDualNumber c)).comp
        (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k)))))

/-- The product of translations on the two affine charts. -/
def translationProd :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →ₐ[DualNumber k]
      Polynomial (DualNumber k) × Polynomial (DualNumber k) :=
  AlgHom.prodMap
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom

/-- In characteristic `2`, translation sends `(t - a)^2` into itself. -/
theorem translation_comp_mk_eq_zero [CharP k 2] (a : k) :
    ∀ p : Polynomial (DualNumber k), p ∈ doublePointIdealDualNumber a →
      ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
          (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.toRingHom)
        p = 0 := by
  intro p hp
  rw [doublePointIdealDualNumber, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at hp
  obtain ⟨g, rfl⟩ := hp
  change Ideal.Quotient.mk _ ((Polynomial.algEquivAevalXAddC
    (ε : DualNumber k)) (g * (X - C (algebraMap k (DualNumber k) a)) ^ 2)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hs : (X + C (ε : DualNumber k) - C (algebraMap k (DualNumber k) a)) ^ 2 =
      (X - C (algebraMap k (DualNumber k) a)) ^ 2 := by
    rw [add_sub_right_comm, CharTwo.add_sq, ← map_pow, DualNumber.eps_pow_two,
      map_zero, add_zero]
  simp only [map_mul, map_pow, map_sub, Polynomial.algEquivAevalXAddC_apply,
    aeval_X, aeval_C, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hs, doublePointIdealDualNumber, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩

/-- The automorphism of one fat-point ring induced by `t ↦ t + ε`. -/
def quotientTranslation [CharP k 2] (a : k) :
    doublePointRingDualNumber a →+* doublePointRingDualNumber a :=
  Ideal.Quotient.lift (doublePointIdealDualNumber a)
    ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
      (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.toRingHom)
    (translation_comp_mk_eq_zero a)

/-- The induced quotient map agrees with translation on representatives. -/
theorem quotientTranslation_comp_mk [CharP k 2] (a : k) :
    (quotientTranslation a).comp (Ideal.Quotient.mk (doublePointIdealDualNumber a)) =
      (Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
        (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.toRingHom := by
  rfl

/-- The product of the three descended translations on the fat-point rings. -/
def quotientTranslationProd [CharP k 2] (a b c : k) :
    doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c →+*
      doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c :=
  RingHom.prodMap (quotientTranslation a)
    (RingHom.prodMap (quotientTranslation b) (quotientTranslation c))

/-- The equalizer of the dual-number parallel pair `A[t] × A[t] ⇉ ∏ A[t]/(t - p)^2`. -/
def equalizerDualNumber (a b c : k) :
    Subring (Polynomial (DualNumber k) × Polynomial (DualNumber k)) :=
  (equalizerLeftDualNumber a b c).eqLocus (equalizerRightDualNumber a b c)

/-- Membership in the dual-number equalizer is equality of the two parallel arrows. -/
theorem mem_equalizerDualNumber (a b c : k)
    {x : Polynomial (DualNumber k) × Polynomial (DualNumber k)} :
    x ∈ equalizerDualNumber a b c ↔
      equalizerLeftDualNumber a b c x = equalizerRightDualNumber a b c x := by
  rfl

/-- In characteristic `2`, translation preserves the dual-number equalizer. -/
theorem translationProd_mem_equalizerDualNumber [CharP k 2] (a b c : k)
    {x : Polynomial (DualNumber k) × Polynomial (DualNumber k)}
    (hx : x ∈ equalizerDualNumber a b c) :
    translationProd x ∈ equalizerDualNumber a b c := by
  change equalizerLeftDualNumber a b c (translationProd x) =
    equalizerRightDualNumber a b c (translationProd x)
  exact congrArg (quotientTranslationProd a b c) hx

/-- The endomorphism of the dual-number equalizer induced by `t ↦ t + ε`. -/
def translationEqualizer [CharP k 2] (a b c : k) :
    equalizerDualNumber a b c →+* equalizerDualNumber a b c :=
  RingHom.restrict translationProd.toRingHom (equalizerDualNumber a b c)
    (equalizerDualNumber a b c) fun _ hx ↦
      translationProd_mem_equalizerDualNumber a b c hx

/-- The induced equalizer map is restriction of `translationProd`. -/
theorem translationEqualizer_subtype [CharP k 2] (a b c : k) :
    (equalizerDualNumber a b c).subtype.comp (translationEqualizer a b c) =
      translationProd.toRingHom.comp (equalizerDualNumber a b c).subtype := by
  rfl

/-- Base change of the affine line from `k` to `DualNumber k`. -/
def polynomialBaseChange :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap k (DualNumber k))))

/-- The scheme morphism `Spec(A[t]) ⟶ Spec(A[t])` associated to translation `t ↦ t + ε`. -/
def translationSpec :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      Spec (CommRingCat.of (Polynomial (DualNumber k))) :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.toRingHom)

/-- The pushout `X`, base-changed to the dual numbers, as a scheme over `Spec (DualNumber k)`. -/
def schemeOverDualNumber [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Over (Spec (CommRingCat.of (DualNumber k))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))).obj
    (schemeOver a b c hab hbc hca)

/-- Restriction of automorphisms of `X` over `k` along `Spec (DualNumber k) ⟶ Spec k`. -/
def autRestriction [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Aut (schemeOver a b c hab hbc hca) →*
      Aut (schemeOverDualNumber a b c hab hbc hca) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))).mapAut
    (schemeOver a b c hab hbc hca)

/-- The left affine chart over `DualNumber k` commutes with the two projections of the
base-change pullback. -/
theorem affineChartLeftDualNumber_comm [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (polynomialBaseChange ≫ affineChartLeft a b c hab hbc hca) ≫
        schemeToSpec a b c hab hbc hca =
      Spec.map (CommRingCat.ofHom (algebraMap (DualNumber k) (Polynomial (DualNumber k)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by
  dsimp only [affineChartLeft, schemeToSpec, leftInclusion, scheme]
  simp only [Category.assoc, pushout.inl_desc]
  rw [affineLineι_toSpec]
  simp only [polynomialBaseChange, ← Spec.map_comp]
  congr 1
  ext r : 2
  simp

/-- The right affine chart over `DualNumber k` commutes with the two projections of the
base-change pullback. -/
theorem affineChartRightDualNumber_comm [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (polynomialBaseChange ≫ affineChartRight a b c hab hbc hca) ≫
        schemeToSpec a b c hab hbc hca =
      Spec.map (CommRingCat.ofHom (algebraMap (DualNumber k) (Polynomial (DualNumber k)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by
  dsimp only [affineChartRight, schemeToSpec, rightInclusion, scheme]
  simp only [Category.assoc, pushout.inr_desc]
  rw [affineLineι_toSpec]
  simp only [polynomialBaseChange, ← Spec.map_comp]
  congr 1
  ext r : 2
  simp

/-- The left affine chart of `X` after base change to the dual numbers. -/
def affineChartLeftDualNumber [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      (schemeOverDualNumber a b c hab hbc hca).left :=
  pullback.lift
    (polynomialBaseChange ≫ affineChartLeft a b c hab hbc hca)
    (Spec.map (CommRingCat.ofHom (algebraMap (DualNumber k) (Polynomial (DualNumber k)))))
    (affineChartLeftDualNumber_comm a b c hab hbc hca)

/-- The right affine chart of `X` after base change to the dual numbers. -/
def affineChartRightDualNumber [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      (schemeOverDualNumber a b c hab hbc hca).left :=
  pullback.lift
    (polynomialBaseChange ≫ affineChartRight a b c hab hbc hca)
    (Spec.map (CommRingCat.ofHom (algebraMap (DualNumber k) (Polynomial (DualNumber k)))))
    (affineChartRightDualNumber_comm a b c hab hbc hca)

/-- Sections on the affine open form the equalizer of the two fat-point restriction maps. -/
theorem sectionsToAffineCharts_isEqualizer [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsEqualizer (sectionsToAffineCharts a b c hab hbc hca)
      (CommRingCat.ofHom (equalizerLeft a b c))
      (CommRingCat.ofHom (equalizerRight a b c))
      (sectionsToAffineCharts_equalizes a b c hab hbc hca) := sorry

/-- Simultaneous dual-number translation on both affine branches extends to an automorphism of the curve. -/
theorem existsAutOverDualNumber [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ φ : Aut (schemeOverDualNumber a b c hab hbc hca),
      affineChartLeftDualNumber a b c hab hbc hca ≫ φ.hom.left =
          translationSpec ≫ affineChartLeftDualNumber a b c hab hbc hca ∧
        affineChartRightDualNumber a b c hab hbc hca ≫ φ.hom.left =
          translationSpec ≫ affineChartRightDualNumber a b c hab hbc hca := sorry

/-- The automorphism group of the glued curve over its algebraically closed base field is finite. -/
theorem autFinite [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Finite (Aut (schemeOver a b c hab hbc hca)) := sorry

attribute [instance] autFinite

/-- Base change to the dual numbers does not surject onto the automorphisms of the glued curve. -/
theorem autRestriction_not_surjective [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ Function.Surjective (autRestriction a b c hab hbc hca) := sorry

/-- Dual-number translation is not the identity on the polynomial ring. -/
theorem translation_ne_id [CharP k 2] :
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom ≠
      AlgHom.id (DualNumber k) (Polynomial (DualNumber k)) := by
  intro h
  have hX := DFunLike.congr_fun h X
  have hε : (ε : DualNumber k) = 0 := by
    simpa [Polynomial.algEquivAevalXAddC_apply] using hX
  have := congrArg TrivSqZeroExt.snd hε
  simpa using this

/-- Dual-number translation is an involution in characteristic two. -/
theorem translation_comp_self [CharP k 2] :
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.comp
        (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom =
      AlgHom.id (DualNumber k) (Polynomial (DualNumber k)) := by
  apply Polynomial.algHom_ext
  simp [Polynomial.algEquivAevalXAddC_apply, CharTwo.add_self_eq_zero, add_assoc]

/-- Simultaneous translation on the three double-point coordinate rings is an involution. -/
theorem quotientTranslationProd_comp_self [CharP k 2] (a b c : k) :
    (quotientTranslationProd a b c).comp (quotientTranslationProd a b c) =
      RingHom.id (doublePointRingDualNumber a × doublePointRingDualNumber b ×
        doublePointRingDualNumber c) := by
  have h (d : k) : (quotientTranslation d).comp (quotientTranslation d) =
      RingHom.id (doublePointRingDualNumber d) := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    change Ideal.Quotient.mk _ ((Polynomial.algEquivAevalXAddC
      (ε : DualNumber k)) ((Polynomial.algEquivAevalXAddC (ε : DualNumber k)) p)) =
        Ideal.Quotient.mk _ p
    exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun
      (translation_comp_self (k := k)) p)
  ext x <;> exact DFunLike.congr_fun (h _) _

/-- Simultaneous translation commutes with restriction from the first affine branch. -/
theorem equalizerLeftDualNumber_comp_translationProd [CharP k 2] (a b c : k) :
    (equalizerLeftDualNumber a b c).comp translationProd.toRingHom =
      (quotientTranslationProd a b c).comp (equalizerLeftDualNumber a b c) := by
  ext x <;> rfl

/-- Simultaneous translation commutes with restriction from the second affine branch. -/
theorem equalizerRightDualNumber_comp_translationProd [CharP k 2] (a b c : k) :
    (equalizerRightDualNumber a b c).comp translationProd.toRingHom =
      (quotientTranslationProd a b c).comp (equalizerRightDualNumber a b c) := by
  ext x <;> rfl

/-- Translation restricted to the equalizer ring is an involution. -/
theorem translationEqualizer_comp_self [CharP k 2] (a b c : k) :
    (translationEqualizer a b c).comp (translationEqualizer a b c) =
      RingHom.id (equalizerDualNumber a b c) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change translationProd (translationProd x.val) = x.val
  apply Prod.ext
  · exact DFunLike.congr_fun (translation_comp_self (k := k)) x.val.1
  · exact DFunLike.congr_fun (translation_comp_self (k := k)) x.val.2

/-- Translation restricted to the equalizer ring is not the identity. -/
theorem translationEqualizer_ne_id [CharP k 2] (a b c : k) :
    translationEqualizer a b c ≠ RingHom.id (equalizerDualNumber a b c) := by
  intro h
  let x : equalizerDualNumber a b c := ⟨(X, X), rfl⟩
  have hx := congrArg (fun f : equalizerDualNumber a b c →+* equalizerDualNumber a b c ↦
    (f x).val.1) h
  change (Polynomial.algEquivAevalXAddC (ε : DualNumber k)) X = X at hx
  have hε : (ε : DualNumber k) = 0 := by
    simpa [Polynomial.algEquivAevalXAddC_apply] using hx
  have := congrArg TrivSqZeroExt.snd hε
  simpa using this

/-- The automorphisms of the curve glued along three double points are represented by a
non-reduced scheme carrying a universal automorphism family. -/
theorem existsNonreducedAutScheme [IsAlgClosed k] [CharP k 2] (a b c : k)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ (G : SchemeOverField k)
      (α : Aut ((Over.pullback G.hom).obj (schemeOver a b c hab hbc hca))),
      SchemeOverField.Automorphism.IsUniversalFamily (schemeOver a b c hab hbc hca) α ∧
        ¬ IsReduced G.left := sorry

end AlgebraicGeometry.FatPointPushout
