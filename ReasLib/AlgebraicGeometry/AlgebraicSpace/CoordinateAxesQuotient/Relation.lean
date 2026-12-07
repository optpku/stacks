module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Coordinate-axes étale equivalence relation

This module records the union of coordinate axes `U = Spec(k[x, y] / (xy))` in `𝔸²_k`
and the étale equivalence relation `R = Δ(U) ⨿ Δ'(U \ {0_U})` whose second summand is
the graph of the axis-flipping automorphism `σ : (x, y) ↦ (y, x)` on `D(x + y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open MvPolynomial
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient

/-- The base scheme `Spec k`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of.{u} k)


/-- The relation polynomial `xy` in `k[x, y]`. -/
def relationPoly (k : Type u) [Field k] : MvPolynomial (ULift.{u} (Fin 2)) k :=
  X (ULift.up (0 : Fin 2)) * X (ULift.up (1 : Fin 2))


/-- The principal ideal `(xy)` in `k[x, y]`. -/
def relationIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (ULift.{u} (Fin 2)) k) :=
  Ideal.span {relationPoly k}


/-- The generator `xy` lies in the relation ideal. -/
private theorem mem_span_relationPoly (k : Type u) [Field k] :
    relationPoly k ∈ relationIdeal k :=
  Ideal.subset_span (Set.mem_singleton _)

/-- The coordinate ring `k[x, y] / (xy)` of the union of the coordinate axes. -/
def coordinateRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k


/-- The coordinate ring is a commutative ring. -/
instance instCommRing_coordinateRing (k : Type u) [Field k] : CommRing (coordinateRing k) :=
  inferInstanceAs (CommRing (MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k))

/-- The coordinate ring is a `k`-algebra. -/
instance instAlgebra_coordinateRing (k : Type u) [Field k] : Algebra k (coordinateRing k) :=
  inferInstanceAs (Algebra k (MvPolynomial (ULift.{u} (Fin 2)) k ⧸ relationIdeal k))

/-- The union of the coordinate axes `U = Spec(k[x, y] / (xy))` as a scheme over `Spec k`. -/
def cover (k : Type u) [Field k] : Over (base k) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))))

/-- The underlying scheme of the cover is the spectrum of the coordinate ring. -/
theorem cover_left (k : Type u) [Field k] :
    (cover k).left = Spec (CommRingCat.of (coordinateRing k)) := rfl

/-- The structure morphism of the cover is `Spec` of the algebra map `k → k[x, y] / (xy)`. -/
theorem cover_hom (k : Type u) [Field k] :
    (cover k).hom = Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))) := rfl

/-- The closed immersion of the coordinate axes into `𝔸²_k`. -/
def toAffinePlane (k : Type u) [Field k] : (cover k).left ⟶ 𝔸(ULift.{u} (Fin 2); base k) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k))) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of.{u} k)).inv

/-- The closed immersion into the affine plane composes with the structure morphism of
`𝔸²_k` to the structure morphism of `U`. -/
theorem toAffinePlane_comp_hom (k : Type u) [Field k] :
    toAffinePlane k ≫ (𝔸(ULift.{u} (Fin 2); base k) ↘ base k) = (cover k).hom := by
  rw [toAffinePlane, Category.assoc, AffineSpace.SpecIso_inv_over]
  exact (Spec.map_comp (CommRingCat.ofHom C)
    (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k)))).symm

/-- The morphism `U ⟶ 𝔸²_k` is a closed immersion. -/
instance instIsClosedImmersion_toAffinePlane (k : Type u) [Field k] :
    IsClosedImmersion (toAffinePlane k) := by
  exact @IsClosedImmersion.comp _ _ _ _ _
    (IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk (relationIdeal k))) Ideal.Quotient.mk_surjective)
    inferInstance

/-- The class of the `i`-th coordinate in the global sections of `U`. -/
def coord (k : Type u) [Field k] (i : ULift.{u} (Fin 2)) : Γ((cover k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv
    (Ideal.Quotient.mk (relationIdeal k) (X i))


/-- The global section `x + y` on `U`. -/
def sumSection (k : Type u) [Field k] : Γ((cover k).left, ⊤) :=
  coord k (ULift.up (0 : Fin 2)) + coord k (ULift.up (1 : Fin 2))


/-- The automorphism of `k[x, y]` swapping the two variables. -/
def flipRename (k : Type u) [Field k] :
    MvPolynomial (ULift.{u} (Fin 2)) k ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 2)) k :=
  MvPolynomial.renameEquiv k
    (Equiv.swap (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)))


/-- Renaming by the coordinate swap sends the relation ideal into itself. -/
private theorem flipRename_eq_zero_of_mem (k : Type u) [Field k]
    (a : MvPolynomial (ULift.{u} (Fin 2)) k) (ha : a ∈ relationIdeal k) :
    Ideal.Quotient.mk (relationIdeal k) (flipRename k a) = 0 := by
  have h : relationIdeal k ≤ RingHom.ker
      ((Ideal.Quotient.mk (relationIdeal k)).comp (flipRename k).toRingHom) := by
    rw [relationIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk (relationIdeal k) (flipRename k (relationPoly k)) = 0
    have hflip : flipRename k (relationPoly k) = relationPoly k := by
      simp [flipRename, relationPoly, mul_comm]
    rw [hflip]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_relationPoly k)
  exact RingHom.mem_ker.mp (h ha)

/-- The induced automorphism of `k[x, y] / (xy)` swapping the two coordinates. -/
def flipRingHom (k : Type u) [Field k] : coordinateRing k →+* coordinateRing k :=
  Ideal.Quotient.lift (relationIdeal k)
    ((Ideal.Quotient.mk (relationIdeal k)).comp (flipRename k).toRingHom)
    (by exact flipRename_eq_zero_of_mem k)


/-- The axis-flipping automorphism of `U` commutes with the structure morphism to `Spec k`. -/
private theorem flip_w (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (flipRingHom k)) ≫ (cover k).hom = (cover k).hom := by
  change Spec.map (CommRingCat.ofHom (flipRingHom k)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (coordinateRing k))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext c
  change flipRingHom k (Ideal.Quotient.mk (relationIdeal k) (C c)) =
    Ideal.Quotient.mk (relationIdeal k) (C c)
  change Ideal.Quotient.mk (relationIdeal k) (flipRename k (C c)) =
    Ideal.Quotient.mk (relationIdeal k) (C c)
  congr 1
  exact (flipRename k).commutes c

/-- The automorphism `σ : U ⟶ U` flipping the coordinate axes, `(x, y) ↦ (y, x)`. -/
def flip (k : Type u) [Field k] : cover k ⟶ cover k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (flipRingHom k))) (by exact flip_w k)

/-- The underlying scheme map of `flip` is `Spec` of the coordinate-swapping automorphism. -/
theorem flip_left (k : Type u) [Field k] :
    (flip k).left = Spec.map (CommRingCat.ofHom (flipRingHom k)) := rfl

/-- The quotient coordinate swap is its own inverse. -/
private theorem flipRingHom_comp_self (k : Type u) [Field k] :
    (flipRingHom k).comp (flipRingHom k) = RingHom.id (coordinateRing k) := by
  apply RingHom.ext
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change flipRingHom k (flipRingHom k (Ideal.Quotient.mk (relationIdeal k) a)) = _
  change Ideal.Quotient.mk (relationIdeal k) (flipRename k (flipRename k a)) =
    Ideal.Quotient.mk (relationIdeal k) a
  exact congrArg (Ideal.Quotient.mk (relationIdeal k)) ((flipRename k).symm_apply_apply a)

/-- The scheme coordinate swap is its own inverse. -/
private theorem flip_left_comp_self (k : Type u) [Field k] :
    (flip k).left ≫ (flip k).left = 𝟙 (cover k).left := by
  change Spec.map (CommRingCat.ofHom (flipRingHom k)) ≫
    Spec.map (CommRingCat.ofHom (flipRingHom k)) = _
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((flipRingHom k).comp (flipRingHom k))) = _
  rw [flipRingHom_comp_self]
  exact Spec.map_id _

/-- Flipping the axes is an isomorphism of `U` over `Spec k`. -/
instance instIsIso_flip (k : Type u) [Field k] : IsIso (flip k) := by
  have h : flip k ≫ flip k = 𝟙 (cover k) := by
    apply Over.OverMorphism.ext
    exact flip_left_comp_self k
  exact ⟨⟨flip k, h, h⟩⟩

/-- The axis-flipping automorphism is an involution. -/
theorem flip_comp_flip (k : Type u) [Field k] : flip k ≫ flip k = 𝟙 (cover k) := by
  apply Over.OverMorphism.ext
  exact flip_left_comp_self k

/-- On global sections, `flip` swaps the two coordinates. -/
theorem flip_appTop_coord (k : Type u) [Field k] (i : ULift.{u} (Fin 2)) :
    (flip k).left.appTop (coord k i) =
      coord k (Equiv.swap (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)) i) := by
  change (Spec.map (CommRingCat.ofHom (flipRingHom k))).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv
    (Ideal.Quotient.mk (relationIdeal k) (flipRename k (X i))) = _
  rw [show flipRename k (X i) = X
    (Equiv.swap (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2)) i) from
      MvPolynomial.rename_X _ _]
  rfl

/-- Evaluation of polynomials at the origin `(0, 0)`. -/
def originEvalPoly (k : Type u) [Field k] : MvPolynomial (ULift.{u} (Fin 2)) k →+* k :=
  MvPolynomial.eval₂Hom (RingHom.id k) (fun _ ↦ 0)

/-- The origin evaluation kills the relation ideal. -/
private theorem originEvalPoly_eq_zero_of_mem (k : Type u) [Field k]
    (a : MvPolynomial (ULift.{u} (Fin 2)) k) (ha : a ∈ relationIdeal k) :
    originEvalPoly k a = 0 := by
  have h : relationIdeal k ≤ RingHom.ker (originEvalPoly k) := by
    rw [relationIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [originEvalPoly, relationPoly]
  exact RingHom.mem_ker.mp (h ha)

/-- The unique `k`-algebra map `k[x, y] / (xy) → k` sending both coordinates to `0`. -/
def originEval (k : Type u) [Field k] : coordinateRing k →+* k :=
  Ideal.Quotient.lift (relationIdeal k) (originEvalPoly k) (by exact originEvalPoly_eq_zero_of_mem k)


/-- The underlying scheme morphism of the origin of `U`. -/
def originToCoverLeft (k : Type u) [Field k] : base k ⟶ (cover k).left :=
  Spec.map (CommRingCat.ofHom (originEval k))


/-- The origin `Spec k` of `U`, viewed as a scheme over `Spec k`. -/
def originOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk (originToCoverLeft k ≫ (cover k).hom)


/-- The origin morphism `Spec k ⟶ U` over `Spec k`. -/
def originToCover (k : Type u) [Field k] : originOver k ⟶ cover k :=
  Over.homMk (originToCoverLeft k)

/-- The origin of `U` is irreducible, as it is `Spec k`. -/
instance instIrreducibleSpace_originOver (k : Type u) [Field k] :
    IrreducibleSpace (originOver k).left := inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of k)))

/-- The underlying scheme morphism of `originToCover` is evaluation at the origin. -/
theorem originToCover_left (k : Type u) [Field k] :
    (originToCover k).left = originToCoverLeft k := rfl

/-- The origin point `0_U ∈ U`. -/
def originPoint (k : Type u) [Field k] : (cover k).left :=
  (originToCover k).left.base (genericPoint (originOver k).left)


/-- The basic open `D(x + y) ⊆ U`, which is `U \ {0_U}`. -/
def puncturedOpen (k : Type u) [Field k] : (cover k).left.Opens :=
  (cover k).left.basicOpen (sumSection k)


/-- A point of `U` lies in `D(x + y)` exactly when it is not the origin. -/
theorem mem_puncturedOpen_iff_ne_origin (k : Type u) [Field k] (x : (cover k).left) :
    x ∈ puncturedOpen k ↔ x ≠ originPoint k := by
  let a : coordinateRing k := Ideal.Quotient.mk (relationIdeal k) (X (ULift.up (0 : Fin 2)))
  let b : coordinateRing k := Ideal.Quotient.mk (relationIdeal k) (X (ULift.up (1 : Fin 2)))
  have hab : a * b = 0 := by
    change Ideal.Quotient.mk (relationIdeal k) (relationPoly k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_relationPoly k)
  have horigin : (originPoint k).asIdeal = RingHom.ker (originEval k) := by
    change Ideal.comap (originEval k)
      (genericPoint (originOver k).left : PrimeSpectrum k).asIdeal = _
    have hpoint : (genericPoint (originOver k).left : PrimeSpectrum k) =
        (⊥ : PrimeSpectrum k) :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [hpoint]
    rfl
  have hsum : sumSection k = (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv
      (a + b) := (map_add _ _ _).symm
  unfold puncturedOpen
  rw [hsum]
  erw [basicOpen_eq_of_affine]
  change (a + b ∉ x.asIdeal) ↔ x ≠ originPoint k
  apply not_congr
  constructor
  · intro hsum_mem
    have ha_mem : a ∈ x.asIdeal := by
      rcases x.isPrime.mem_or_mem (hab.symm ▸ x.asIdeal.zero_mem) with ha | hb
      · exact ha
      · simpa using x.asIdeal.sub_mem hsum_mem hb
    have hb_mem : b ∈ x.asIdeal := by
      simpa using x.asIdeal.sub_mem hsum_mem ha_mem
    let q := Ideal.Quotient.mk x.asIdeal
    have heval : q.comp (Ideal.Quotient.mk (relationIdeal k)) =
        (q.comp (algebraMap k (coordinateRing k))).comp (originEvalPoly k) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change q (Ideal.Quotient.mk (relationIdeal k) (C c)) =
          q (algebraMap k (coordinateRing k) (originEvalPoly k (C c)))
        simp only [originEvalPoly, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        rfl
      · intro i
        have hi : Ideal.Quotient.mk (relationIdeal k) (X i) ∈ x.asIdeal := by
          obtain ⟨i⟩ := i
          fin_cases i
          · exact ha_mem
          · exact hb_mem
        change q (Ideal.Quotient.mk (relationIdeal k) (X i)) =
          q (algebraMap k (coordinateRing k) (originEvalPoly k (X i)))
        rw [show q (Ideal.Quotient.mk (relationIdeal k) (X i)) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr hi]
        simp [originEvalPoly]
    have hle : RingHom.ker (originEval k) ≤ x.asIdeal := by
      intro f hf
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hp : originEvalPoly k p = 0 := RingHom.mem_ker.mp hf
      have he := RingHom.congr_fun heval p
      change q (Ideal.Quotient.mk (relationIdeal k) p) =
        q (algebraMap k (coordinateRing k) (originEvalPoly k p)) at he
      change q (Ideal.Quotient.mk (relationIdeal k) p) = 0
      rw [he, hp, map_zero, map_zero]
    have hsurj : Function.Surjective (originEval k) := by
      intro c
      refine ⟨Ideal.Quotient.mk (relationIdeal k) (C c), ?_⟩
      change originEvalPoly k (C c) = c
      simp [originEvalPoly]
    apply PrimeSpectrum.ext
    exact ((RingHom.ker_isMaximal_of_surjective (originEval k) hsurj).eq_of_le
      x.isPrime.ne_top hle).symm.trans horigin.symm
  · rintro rfl
    rw [horigin, RingHom.mem_ker, map_add]
    change originEvalPoly k (X (ULift.up (0 : Fin 2))) +
      originEvalPoly k (X (ULift.up (1 : Fin 2))) = 0
    simp [originEvalPoly]

/-- The open `U \ {0_U}` as a scheme over `Spec k`. -/
def puncturedOver (k : Type u) [Field k] : Over (base k) :=
  Over.mk ((puncturedOpen k).ι ≫ (cover k).hom)

/-- The structure morphism of `puncturedOver` is the composite of the open immersion with the
structure map of `U`. -/
theorem puncturedOver_hom (k : Type u) [Field k] :
    (puncturedOver k).hom = (puncturedOpen k).ι ≫ (cover k).hom := rfl

/-- The open immersion `U \ {0_U} ⟶ U` as a morphism over `Spec k`. -/
def puncturedι (k : Type u) [Field k] : puncturedOver k ⟶ cover k :=
  Over.homMk (puncturedOpen k).ι

/-- The underlying scheme map of `puncturedι` is the open immersion of `D(x + y)`. -/
theorem puncturedι_left (k : Type u) [Field k] :
    (puncturedι k).left = (puncturedOpen k).ι := rfl

/-- The inclusion of `U \ {0_U}` into `U` is an open immersion. -/
instance instIsOpenImmersion_puncturedι (k : Type u) [Field k] :
    IsOpenImmersion (puncturedι k).left := inferInstanceAs (IsOpenImmersion (puncturedOpen k).ι)

/-- The relative diagonal `Δ ⟶ U ×_k U`. -/
def diagonalHom (k : Type u) [Field k] : cover k ⟶ cover k ⨯ cover k :=
  prod.lift (𝟙 (cover k)) (𝟙 (cover k))


/-- The graph of `σ` on `U \ {0_U}`, as a morphism `Δ' ⟶ U ×_k U`. -/
def graphHom (k : Type u) [Field k] : puncturedOver k ⟶ cover k ⨯ cover k :=
  puncturedι k ≫ prod.lift (𝟙 (cover k)) (flip k)

/-- The first projection of the graph summand is the open immersion `U \ {0_U} ⟶ U`. -/
theorem graphHom_fst (k : Type u) [Field k] :
    graphHom k ≫ prod.fst = puncturedι k := by
  unfold graphHom
  rw [Category.assoc, prod.lift_fst (𝟙 (cover k)) (flip k), Category.comp_id]

/-- The second projection of the graph summand is the composite of the open immersion with
axis-flipping. -/
theorem graphHom_snd (k : Type u) [Field k] :
    graphHom k ≫ prod.snd = puncturedι k ≫ flip k := by
  unfold graphHom
  rw [Category.assoc, prod.lift_snd (𝟙 (cover k)) (flip k)]

/-- The `i`-th summand of the relation scheme: `U` on the diagonal index, and `U \ {0_U}`
on the graph index. -/
def relationComponent (k : Type u) [Field k] : Bool → Over (base k)
  | false => cover k
  | true => puncturedOver k

/-- The diagonal summand of the relation is the cover `U`. -/
theorem relationComponent_false (k : Type u) [Field k] :
    relationComponent k false = cover k := rfl

/-- The graph summand of the relation is the punctured cover `U \ {0_U}`. -/
theorem relationComponent_true (k : Type u) [Field k] :
    relationComponent k true = puncturedOver k := rfl

/-- The component of `j` on the summand indexed by `i`: the relative diagonal on `U`, and the
graph of axis-flipping on `U \ {0_U}`. -/
def relationComponentHom (k : Type u) [Field k] :
    (i : Bool) → relationComponent k i ⟶ cover k ⨯ cover k
  | false => diagonalHom k
  | true => graphHom k

/-- On the diagonal summand, `j` is the relative diagonal of `U` over `Spec k`. -/
theorem relationComponentHom_false (k : Type u) [Field k] :
    relationComponentHom k false = diagonalHom k := rfl

/-- On the graph summand, `j` is the graph of `σ` on `U \ {0_U}`. -/
theorem relationComponentHom_true (k : Type u) [Field k] :
    relationComponentHom k true = graphHom k := rfl

/-- The relation scheme `R = Δ ⨿ Δ'` as an object over `Spec k`. -/
def relationOver (k : Type u) [Field k] : Over (base k) :=
  ∐ relationComponent k


/-- The morphism `j : R ⟶ U ×_k U` equal to the relative diagonal on `Δ` and to the graph of
axis-flipping on `Δ'`. -/
def relationHom (k : Type u) [Field k] : relationOver k ⟶ cover k ⨯ cover k :=
  Sigma.desc (relationComponentHom k)


/-- The pre-relation on `U` over `Spec k` with source `R` and defining map `j`. -/
def preRelation (k : Type u) [Field k] : Scheme.PreRelation (cover k) :=
  Scheme.PreRelation.ofHom (relationHom k)

/-- The defining arrow of `preRelation k` is `relationHom k`. -/
theorem preRelation_hom (k : Type u) [Field k] :
    (preRelation k).hom = relationHom k := rfl

/-- The first projection of the relation, restricted to the diagonal summand, is the identity. -/
theorem preRelation_t_false (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) false ≫ (preRelation k).t = 𝟙 (cover k) := by
  change Sigma.ι (relationComponent k) false ≫ (relationHom k ≫ prod.fst) = _
  rw [← Category.assoc, relationHom, Sigma.ι_desc]
  exact prod.lift_fst (𝟙 (cover k)) (𝟙 (cover k))

/-- The second projection of the relation, restricted to the diagonal summand, is the identity. -/
theorem preRelation_s_false (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) false ≫ (preRelation k).s = 𝟙 (cover k) := by
  change Sigma.ι (relationComponent k) false ≫ (relationHom k ≫ prod.snd) = _
  rw [← Category.assoc, relationHom, Sigma.ι_desc]
  exact prod.lift_snd (𝟙 (cover k)) (𝟙 (cover k))

/-- The first projection of the relation, restricted to the graph summand, is the open
immersion `U \ {0_U} ⟶ U`. -/
theorem preRelation_t_true (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) true ≫ (preRelation k).t = puncturedι k := by
  change Sigma.ι (relationComponent k) true ≫ (relationHom k ≫ prod.fst) = _
  rw [← Category.assoc, relationHom, Sigma.ι_desc]
  exact graphHom_fst k

/-- The second projection of the relation, restricted to the graph summand, is the graph of
axis-flipping. -/
theorem preRelation_s_true (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) true ≫ (preRelation k).s =
      puncturedι k ≫ flip k := by
  change Sigma.ι (relationComponent k) true ≫ (relationHom k ≫ prod.snd) = _
  rw [← Category.assoc, relationHom, Sigma.ι_desc]
  exact graphHom_snd k

/-- The coordinate swap preserves the function cutting out the punctured open. -/
theorem flip_appTop_sumSection (k : Type u) [Field k] :
    (flip k).left.appTop (sumSection k) = sumSection k := by
  simp [sumSection, flip_appTop_coord, add_comm]

/-- The punctured open is invariant under the coordinate swap. -/
theorem flip_preimage_puncturedOpen (k : Type u) [Field k] :
    (flip k).left ⁻¹ᵁ puncturedOpen k = puncturedOpen k := by
  rw [puncturedOpen, Scheme.Hom.preimage_basicOpen_top, flip_appTop_sumSection]

/-- The coordinate swap has no fixed point away from the origin, in every characteristic. -/
theorem flip_ne_self_of_mem_puncturedOpen (k : Type u) [Field k]
    (x : (cover k).left) (hx : x ∈ puncturedOpen k) : (flip k).left x ≠ x := by
  let a : coordinateRing k := Ideal.Quotient.mk (relationIdeal k) (X (ULift.up (0 : Fin 2)))
  let b : coordinateRing k := Ideal.Quotient.mk (relationIdeal k) (X (ULift.up (1 : Fin 2)))
  have hab : a * b = 0 := by
    change Ideal.Quotient.mk (relationIdeal k) (relationPoly k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_relationPoly k)
  have hfa : flipRingHom k a = b := by
    change Ideal.Quotient.mk (relationIdeal k) (flipRename k (X (ULift.up (0 : Fin 2)))) = b
    simp [flipRename, b]
  have hsum : sumSection k = (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing k))).inv
      (a + b) := (map_add _ _ _).symm
  change x ∈ (cover k).left.basicOpen (sumSection k) at hx
  rw [hsum] at hx
  erw [basicOpen_eq_of_affine] at hx
  change a + b ∉ x.asIdeal at hx
  intro he
  have hp := congrArg (fun y : (cover k).left ↦ y.asIdeal) he
  change Ideal.comap (flipRingHom k) x.asIdeal = x.asIdeal at hp
  have ha : a ∈ x.asIdeal ↔ b ∈ x.asIdeal := by
    have h := SetLike.ext_iff.mp hp a
    change flipRingHom k a ∈ x.asIdeal ↔ a ∈ x.asIdeal at h
    simpa only [hfa] using h.symm
  rcases x.isPrime.mem_or_mem (hab.symm ▸ x.asIdeal.zero_mem) with h | h
  · exact hx (x.asIdeal.add_mem h (ha.mp h))
  · exact hx (x.asIdeal.add_mem (ha.mpr h) h)

/-- A map into the punctured open cannot agree with its coordinate swap on a nonempty scheme. -/
theorem isEmpty_of_punctured_comp_flip_eq (k : Type u) [Field k] {T : Scheme.{u}}
    (f : T ⟶ (puncturedOver k).left)
    (h : f ≫ (puncturedι k).left ≫ (flip k).left = f ≫ (puncturedι k).left) :
    IsEmpty T := by
  refine ⟨fun x ↦ ?_⟩
  apply flip_ne_self_of_mem_puncturedOpen k ((puncturedι k).left (f x)) (f x).property
  exact congrArg (fun g : T ⟶ (cover k).left ↦ g x) h

/-- Each projection is étale on both components, hence on their disjoint union. -/
private theorem etale_relation_projection (k : Type u) [Field k]
    (f : relationOver k ⟶ cover k)
    (hf : ∀ i, Etale (Sigma.ι (relationComponent k) i ≫ f).left) : Etale f.left := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
    (sigmaComparison (Over.forget (base k)) (relationComponent k)) f.left).mp
  have h : sigmaComparison (Over.forget (base k)) (relationComponent k) ≫ f.left =
      Sigma.desc (fun i ↦ (Sigma.ι (relationComponent k) i ≫ f).left) := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc]
    exact (Sigma.ι_desc (fun i ↦ (Sigma.ι (relationComponent k) i ≫ f).left) i).symm
  rw [h]
  exact IsZariskiLocalAtSource.sigmaDesc hf

set_option backward.isDefEq.respectTransparency false in
/-- The first projection is étale: identity on the diagonal and open inclusion on the graph. -/
instance instEtale_preRelation_t (k : Type u) [Field k] : Etale (preRelation k).t.left := by
  apply etale_relation_projection
  intro i
  cases i
  · rw [preRelation_t_false]
    change Etale (𝟙 (cover k).left)
    infer_instance
  · rw [preRelation_t_true]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The second projection is étale: identity on the diagonal and inclusion followed by the swap. -/
instance instEtale_preRelation_s (k : Type u) [Field k] : Etale (preRelation k).s.left := by
  apply etale_relation_projection
  intro i
  cases i
  · rw [preRelation_s_false]
    change Etale (𝟙 (cover k).left)
    infer_instance
  · rw [preRelation_s_true]
    change Etale ((puncturedι k).left ≫ (flip k).left)
    letI : IsIso (flip k).left :=
      inferInstanceAs (IsIso ((Over.forget (base k)).map (flip k)))
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The two relation components form an open cover of the underlying relation scheme. -/
def relationOpenCover (k : Type u) [Field k] : (relationOver k).left.OpenCover := by
  let e := (PreservesCoproduct.iso (Over.forget (base k)) (relationComponent k)).symm
  have hi (i : Bool) : Sigma.ι (fun i ↦ (relationComponent k i).left) i ≫ e.hom =
      (Sigma.ι (relationComponent k) i).left :=
    ι_comp_sigmaComparison (Over.forget (base k)) (relationComponent k) i
  refine Cover.mkOfCovers Bool (fun i ↦ (relationComponent k i).left)
    (fun i ↦ (Sigma.ι (relationComponent k) i).left) ?_ ?_
  · intro x
    obtain ⟨i, y, hy⟩ : ∃ (i : Bool) (y : (relationComponent k i).left),
        Sigma.ι (fun i ↦ (relationComponent k i).left) i y = e.inv x :=
      (sigmaOpenCover (fun i ↦ (relationComponent k i).left)).exists_eq (e.inv x)
    refine ⟨i, y, ?_⟩
    change Sigma.ι (fun i ↦ (relationComponent k i).left) i y = e.inv x at hy
    calc
      (Sigma.ι (relationComponent k) i).left y =
          e.hom (Sigma.ι (fun i ↦ (relationComponent k i).left) i y) := by
        exact (congrArg (fun f : (relationComponent k i).left ⟶ (relationOver k).left ↦ f y)
          (hi i)).symm
      _ = e.hom (e.inv x) := congrArg (fun z ↦ e.hom z) hy
      _ = x := (Scheme.homeoOfIso e).apply_symm_apply x
  · intro i
    letI : IsOpenImmersion (Sigma.ι (fun i ↦ (relationComponent k i).left) i) :=
      (sigmaOpenCover (fun i ↦ (relationComponent k i).left)).map_prop i
    rw [← hi]
    infer_instance


set_option backward.isDefEq.respectTransparency false in
/-- The swap restricts to the punctured open, by the universal property of open immersions. -/
theorem exists_puncturedFlip (k : Type u) [Field k] :
    ∃ f : puncturedOver k ⟶ puncturedOver k, f ≫ puncturedι k = puncturedι k ≫ flip k := by
  have hr : Set.range ((puncturedι k).left ≫ (flip k).left) ⊆ Set.range (puncturedι k).left := by
    rintro _ ⟨x, rfl⟩
    change (flip k).left ((puncturedι k).left x) ∈ Set.range (puncturedOpen k).ι
    rw [Scheme.Opens.range_ι]
    change (puncturedι k).left x ∈ (flip k).left ⁻¹ᵁ puncturedOpen k
    rw [flip_preimage_puncturedOpen]
    exact x.property
  let f := IsOpenImmersion.lift (puncturedι k).left
    ((puncturedι k).left ≫ (flip k).left) hr
  have hf : f ≫ (puncturedι k).left = (puncturedι k).left ≫ (flip k).left :=
    IsOpenImmersion.lift_fac _ _ hr
  have hw : f ≫ (puncturedOver k).hom = (puncturedOver k).hom := by
    change f ≫ ((puncturedι k).left ≫ (cover k).hom) = _
    rw [← Category.assoc, hf, Category.assoc, Over.w]
    rfl
  exact ⟨Over.homMk f hw, Over.OverMorphism.ext hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two component points with the same projections agree as points of the relation. -/
theorem relationComponent_hom_ext (k : Type u) [Field k] {T : Scheme.{u}}
    (i j : Bool) (a : T ⟶ (relationComponent k i).left) (b : T ⟶ (relationComponent k j).left)
    (ht : a ≫ (Sigma.ι (relationComponent k) i).left ≫ (preRelation k).t.left =
      b ≫ (Sigma.ι (relationComponent k) j).left ≫ (preRelation k).t.left)
    (hs : a ≫ (Sigma.ι (relationComponent k) i).left ≫ (preRelation k).s.left =
      b ≫ (Sigma.ι (relationComponent k) j).left ≫ (preRelation k).s.left) :
    a ≫ (Sigma.ι (relationComponent k) i).left = b ≫ (Sigma.ι (relationComponent k) j).left := by
  cases i <;> cases j
  · simp only [← Over.comp_left, preRelation_t_false, Over.id_left] at ht
    change a = b at ht
    rw [ht]
  · simp only [← Over.comp_left, preRelation_t_false, preRelation_t_true,
      preRelation_s_false, preRelation_s_true, Over.id_left] at ht hs
    change a = b ≫ (puncturedι k).left at ht
    change a = b ≫ (puncturedι k).left ≫ (flip k).left at hs
    letI := isEmpty_of_punctured_comp_flip_eq k b (hs.symm.trans ht)
    exact (isInitialOfIsEmpty (X := T)).hom_ext _ _
  · simp only [← Over.comp_left, preRelation_t_false, preRelation_t_true,
      preRelation_s_false, preRelation_s_true, Over.id_left] at ht hs
    change a ≫ (puncturedι k).left = b at ht
    change a ≫ (puncturedι k).left ≫ (flip k).left = b at hs
    letI := isEmpty_of_punctured_comp_flip_eq k a (hs.trans ht.symm)
    exact (isInitialOfIsEmpty (X := T)).hom_ext _ _
  · simp only [← Over.comp_left, preRelation_t_true] at ht
    have hab : a = b := (cancel_mono (puncturedι k).left).mp ht
    rw [hab]

set_option backward.isDefEq.respectTransparency false in
/-- Joint monicity is checked after pulling back both component covers; no connectedness
assumption on the test scheme is needed. -/
theorem jointlyMono_preRelation_left (k : Type u) [Field k] :
    JointlyMono₂ (preRelation k).t.left (preRelation k).s.left := by
  let 𝒞 := relationOpenCover k
  refine ⟨fun {T} f g ht hs ↦ ?_⟩
  apply Cover.hom_ext (𝒞.pullback₁ f)
  intro i
  apply Cover.hom_ext (𝒞.pullback₁ ((𝒞.pullback₁ f).f i ≫ g))
  intro j
  let V := 𝒞.pullback₁ ((𝒞.pullback₁ f).f i ≫ g)
  let a : V.X j ⟶ (relationComponent k i).left := V.f j ≫ 𝒞.pullbackHom f i
  let b : V.X j ⟶ (relationComponent k j).left :=
    𝒞.pullbackHom ((𝒞.pullback₁ f).f i ≫ g) j
  have ha : a ≫ (Sigma.ι (relationComponent k) i).left =
      V.f j ≫ (𝒞.pullback₁ f).f i ≫ f := by
    change (V.f j ≫ 𝒞.pullbackHom f i) ≫ 𝒞.f i = _
    simp only [Category.assoc, Cover.pullbackHom_map]
  have hb : b ≫ (Sigma.ι (relationComponent k) j).left =
      V.f j ≫ (𝒞.pullback₁ f).f i ≫ g :=
    𝒞.pullbackHom_map _ j
  have hproj (p : (relationOver k).left ⟶ (cover k).left) (hp : f ≫ p = g ≫ p) :
      (a ≫ (Sigma.ι (relationComponent k) i).left) ≫ p =
        (b ≫ (Sigma.ι (relationComponent k) j).left) ≫ p := by
    rw [ha, hb]
    simp only [Category.assoc, hp]
  have he := relationComponent_hom_ext k i j a b
    (by simpa only [Category.assoc] using hproj _ ht)
    (by simpa only [Category.assoc] using hproj _ hs)
  simpa only [Category.assoc] using ha.symm.trans (he.trans hb)

set_option backward.isDefEq.respectTransparency false in
/-- Composition of two component arrows is given by the four cases of the involution law. -/
theorem relationComponent_exists_comp (k : Type u) [Field k] {T : Scheme.{u}}
    (i j : Bool) (a : T ⟶ (relationComponent k i).left) (b : T ⟶ (relationComponent k j).left)
    (h : a ≫ (Sigma.ι (relationComponent k) i).left ≫ (preRelation k).s.left =
      b ≫ (Sigma.ι (relationComponent k) j).left ≫ (preRelation k).t.left) :
    ∃ m : T ⟶ (relationOver k).left,
      m ≫ (preRelation k).t.left = a ≫ (Sigma.ι (relationComponent k) i).left ≫ (preRelation k).t.left ∧
      m ≫ (preRelation k).s.left = b ≫ (Sigma.ι (relationComponent k) j).left ≫ (preRelation k).s.left := by
  have ht₀ := congrArg (fun f ↦ f.left) (preRelation_t_false k)
  have ht₁ := congrArg (fun f ↦ f.left) (preRelation_t_true k)
  have hs₀ := congrArg (fun f ↦ f.left) (preRelation_s_false k)
  have hs₁ := congrArg (fun f ↦ f.left) (preRelation_s_true k)
  change (Sigma.ι (relationComponent k) false).left ≫ (preRelation k).t.left = 𝟙 _ at ht₀
  change (Sigma.ι (relationComponent k) true).left ≫ (preRelation k).t.left = (puncturedι k).left at ht₁
  change (Sigma.ι (relationComponent k) false).left ≫ (preRelation k).s.left = 𝟙 _ at hs₀
  change (Sigma.ι (relationComponent k) true).left ≫ (preRelation k).s.left =
    (puncturedι k).left ≫ (flip k).left at hs₁
  cases i <;> cases j
  · refine ⟨a ≫ (Sigma.ι (relationComponent k) false).left, rfl, ?_⟩
    simpa only [Category.assoc, hs₀, ht₀, Category.comp_id] using h
  · refine ⟨b ≫ (Sigma.ι (relationComponent k) true).left, ?_, rfl⟩
    simpa only [Category.assoc, hs₀, ht₀, ht₁, Category.comp_id] using h.symm
  · refine ⟨a ≫ (Sigma.ι (relationComponent k) true).left, rfl, ?_⟩
    simpa only [Category.assoc, hs₁, ht₀, hs₀, Category.comp_id] using h
  · refine ⟨a ≫ (puncturedι k).left ≫ (Sigma.ι (relationComponent k) false).left, ?_, ?_⟩
    · simp only [Category.assoc, ht₀, ht₁]
      change a ≫ (puncturedι k).left = a ≫ (puncturedι k).left
      rfl
    · simp only [Category.assoc, hs₀, hs₁]
      change a ≫ (puncturedι k).left = b ≫ (puncturedι k).left ≫ (flip k).left
      have hf : (flip k).left ≫ (flip k).left = 𝟙 _ :=
        congrArg (fun f ↦ f.left) (flip_comp_flip k)
      simp only [hs₁, ht₁] at h
      have he := congrArg (fun f ↦ f ≫ (flip k).left) h
      simpa only [Category.assoc, hf, Category.comp_id] using he

set_option backward.isDefEq.respectTransparency false in
/-- Composable relation arrows compose on arbitrary schemes by gluing the four component cases. -/
theorem preRelation_exists_comp (k : Type u) [Field k] {T : Over (base k)}
    (r₁ r₂ : T ⟶ (preRelation k).left)
    (h : r₁ ≫ (preRelation k).s = r₂ ≫ (preRelation k).t) :
    ∃ r : T ⟶ (preRelation k).left,
      r ≫ (preRelation k).t = r₁ ≫ (preRelation k).t ∧
      r ≫ (preRelation k).s = r₂ ≫ (preRelation k).s := by
  have hc : r₁.left ≫ (preRelation k).s.left = r₂.left ≫ (preRelation k).t.left :=
    congrArg (fun f ↦ f.left) h
  let 𝒞 := relationOpenCover k
  let 𝒜 := 𝒞.pullback₁ r₁.left
  let ℬ (i : Bool) := 𝒞.pullback₁ (𝒜.f i ≫ r₂.left)
  let 𝒱 := 𝒜.bind ℬ
  let a (p : 𝒱.I₀) : 𝒱.X p ⟶ (relationComponent k p.1).left :=
    (ℬ p.1).f p.2 ≫ 𝒞.pullbackHom r₁.left p.1
  let b (p : 𝒱.I₀) : 𝒱.X p ⟶ (relationComponent k p.2).left :=
    𝒞.pullbackHom (𝒜.f p.1 ≫ r₂.left) p.2
  have ha (p : 𝒱.I₀) : a p ≫ (Sigma.ι (relationComponent k) p.1).left =
      𝒱.f p ≫ r₁.left := by
    change ((ℬ p.1).f p.2 ≫ 𝒞.pullbackHom r₁.left p.1) ≫ 𝒞.f p.1 =
      ((ℬ p.1).f p.2 ≫ 𝒜.f p.1) ≫ r₁.left
    simp only [Category.assoc, Cover.pullbackHom_map]; rfl
  have hb (p : 𝒱.I₀) : b p ≫ (Sigma.ι (relationComponent k) p.2).left =
      𝒱.f p ≫ r₂.left := by
    change 𝒞.pullbackHom (𝒜.f p.1 ≫ r₂.left) p.2 ≫ 𝒞.f p.2 =
      ((ℬ p.1).f p.2 ≫ 𝒜.f p.1) ≫ r₂.left
    simpa only [Category.assoc] using 𝒞.pullbackHom_map (𝒜.f p.1 ≫ r₂.left) p.2
  have hab (p : 𝒱.I₀) : a p ≫ (Sigma.ι (relationComponent k) p.1).left ≫ (preRelation k).s.left =
      b p ≫ (Sigma.ι (relationComponent k) p.2).left ≫ (preRelation k).t.left := by
    rw [← Category.assoc, ha, ← Category.assoc, hb]
    simp only [Category.assoc, hc]
  choose m hmt hms using fun p : 𝒱.I₀ ↦
    relationComponent_exists_comp k p.1 p.2 (a p) (b p) (hab p)
  have hmt' (p : 𝒱.I₀) : m p ≫ (preRelation k).t.left =
      𝒱.f p ≫ r₁.left ≫ (preRelation k).t.left := by
    rw [hmt, ← Category.assoc, ha, Category.assoc]
  have hms' (p : 𝒱.I₀) : m p ≫ (preRelation k).s.left =
      𝒱.f p ≫ r₂.left ≫ (preRelation k).s.left := by
    rw [hms, ← Category.assoc, hb, Category.assoc]
  letI := jointlyMono_preRelation_left k
  have hm (p q : 𝒱.I₀) : pullback.fst (𝒱.f p) (𝒱.f q) ≫ m p =
      pullback.snd (𝒱.f p) (𝒱.f q) ≫ m q := by
    apply JointlyMono₂.right_cancellation (p₁ := (preRelation k).t.left)
      (p₂ := (preRelation k).s.left)
    · simp only [Category.assoc, hmt', ← pullback.condition_assoc]
    · simp only [Category.assoc, hms', ← pullback.condition_assoc]
  let r := Cover.glueMorphisms 𝒱 m hm
  have hrt : r ≫ (preRelation k).t.left = r₁.left ≫ (preRelation k).t.left := by
    apply Cover.hom_ext 𝒱
    intro p
    rw [← Category.assoc, Cover.ι_glueMorphisms, hmt']
  have hrs : r ≫ (preRelation k).s.left = r₂.left ≫ (preRelation k).s.left := by
    apply Cover.hom_ext 𝒱
    intro p
    rw [← Category.assoc, Cover.ι_glueMorphisms, hms']
  have hw : r ≫ (preRelation k).left.hom = T.hom := by
    rw [← Over.w (preRelation k).s, ← Category.assoc, hrs, Category.assoc, Over.w, Over.w]
  exact ⟨Over.homMk r hw, Over.OverMorphism.ext hrt, Over.OverMorphism.ext hrs⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two projections of `j` are étale and `j` is an equivalence relation. -/
instance instIsEtaleEquivalenceRelation_preRelation (k : Type u) [Field k] :
    (preRelation k).IsEtaleEquivalenceRelation := by
  obtain ⟨f, hf⟩ := exists_puncturedFlip k
  obtain ⟨m, hmt, hms⟩ := preRelation_exists_comp k
    (pullback.fst (preRelation k).s (preRelation k).t)
    (pullback.snd (preRelation k).s (preRelation k).t) pullback.condition
  letI := jointlyMono_preRelation_left k
  refine ⟨⟨⟨{
    right_cancellation := ?_
    r := Sigma.ι (relationComponent k) false
    reflexivity₁ := preRelation_t_false k
    reflexivity₂ := preRelation_s_false k
    s := Sigma.desc (fun i ↦ match i with
      | false => Sigma.ι (relationComponent k) false
      | true => f ≫ Sigma.ι (relationComponent k) true)
    symmetry₁ := ?_
    symmetry₂ := ?_
    c := pullback.cone (preRelation k).s (preRelation k).t
    isLimit := pullback.isLimit (preRelation k).s (preRelation k).t
    t := m
    transitivity₁ := hmt
    transitivity₂ := hms
  }⟩⟩, inferInstance, inferInstance⟩
  · intro T a b ht hs
    apply Over.OverMorphism.ext
    exact JointlyMono₂.right_cancellation a.left b.left
      (congrArg (fun f ↦ f.left) ht) (congrArg (fun f ↦ f.left) hs)
  · apply Sigma.hom_ext
    intro i
    cases i
    · simp only [Sigma.ι_desc_assoc, preRelation_t_false, preRelation_s_false]
    · simp only [Sigma.ι_desc_assoc, Category.assoc, preRelation_t_true, preRelation_s_true]
      exact hf
  · apply Sigma.hom_ext
    intro i
    cases i
    · simp only [Sigma.ι_desc_assoc, preRelation_t_false, preRelation_s_false]
    · simp only [Sigma.ι_desc_assoc, Category.assoc, preRelation_s_true, preRelation_t_true]
      rw [← Category.assoc, hf, Category.assoc, flip_comp_flip, Category.comp_id]


/-- The relation scheme `R = Δ ⨿ Δ'` is quasi-compact. -/
instance instCompactSpace_relationOver (k : Type u) [Field k] :
    CompactSpace (relationOver k).left := by
  letI : IsAffine (cover k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (coordinateRing k))))
  letI : IsAffine (puncturedOver k).left :=
    inferInstanceAs (IsAffine ((cover k).left.basicOpen (sumSection k)))
  letI (i : Bool) : IsAffine (relationComponent k i).left := by
    cases i
    · exact inferInstanceAs (IsAffine (cover k).left)
    · exact inferInstanceAs (IsAffine (puncturedOver k).left)
  letI : IsAffine (∐ fun i ↦ (Over.forget (base k)).obj (relationComponent k i)) := by
    change IsAffine (∐ fun i ↦ (relationComponent k i).left)
    infer_instance
  letI : IsAffine (relationOver k).left :=
    IsAffine.of_isIso
      (PreservesCoproduct.iso (Over.forget (base k)) (relationComponent k)).hom
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.CoordinateAxesQuotient
