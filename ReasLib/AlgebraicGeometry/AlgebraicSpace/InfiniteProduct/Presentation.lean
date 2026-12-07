module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.RingTheory.Ideal.Span
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Infinite product étale equivalence relation

This module records the affine cover `Spec(ℕ → k)` over `Spec k` and the étale equivalence
relation obtained by attaching off-diagonal copies of `Spec k` to the relative diagonal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

/-- The infinite product ring `ℕ → k`. -/
abbrev productRing (k : Type u) [Field k] : Type u := ℕ → k

/-- The underlying ring of `productRing k` is the pointwise product. -/
theorem productRing_eq (k : Type u) [Field k] : productRing k = (ℕ → k) := by rfl

/-- The pairs of distinct natural numbers indexing off-diagonal copies of `S`. -/
abbrev offDiagonal : Type := { p : ℕ × ℕ // p.1 ≠ p.2 }

/-- Membership in `offDiagonal` is inequality of the two coordinates. -/
theorem mem_offDiagonal_iff (p : ℕ × ℕ) : p ∈ { q : ℕ × ℕ | q.1 ≠ q.2 } ↔ p.1 ≠ p.2 := by rfl

/-- The index type of the relation scheme: the diagonal summand together with an
off-diagonal copy of `S` for each `n ≠ m`. -/
abbrev relationIndex : Type := Option offDiagonal

/-- The relation index is the option type on off-diagonal pairs. -/
theorem relationIndex_eq : relationIndex = Option offDiagonal := by rfl

/-- The relation index is `u`-small, so the coproduct of relation summands exists in `Scheme`. -/
instance instSmallRelationIndex : Small.{u} relationIndex := inferInstance

/-- The base scheme `S = Spec(k)`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

/-- The base scheme is the spectrum of `k`. -/
theorem base_eq (k : Type u) [Field k] : base k = Spec (CommRingCat.of k) := by rfl

/-- The structure morphism of the infinite product, induced by the constant algebra map. -/
def productAlgebraMap (k : Type u) [Field k] :
    CommRingCat.of k ⟶ CommRingCat.of (productRing k) :=
  CommRingCat.ofHom (algebraMap k (productRing k))

/-- The structure map is the constant algebra map `k → ℕ → k`. -/
theorem productAlgebraMap_eq (k : Type u) [Field k] :
    productAlgebraMap k = CommRingCat.ofHom (algebraMap k (ℕ → k)) := by rfl

/-- The scheme `U = Spec(ℕ → k)` over `S = Spec(k)`. -/
def cover (k : Type u) [Field k] : Over (base k) :=
  OverSpec.affine (productAlgebraMap k)

/-- The underlying scheme of the cover is `Spec(ℕ → k)`. -/
theorem cover_left (k : Type u) [Field k] :
    (cover k).left = Spec (CommRingCat.of (ℕ → k)) := by rfl

/-- The structure morphism of the cover is `Spec` of the constant algebra map. -/
theorem cover_hom (k : Type u) [Field k] :
    (cover k).hom = Spec.map (productAlgebraMap k) := by rfl

/-- The open-and-closed immersion `f_n : S ⟶ U` induced by the projection `pr_n : A → k`. -/
def immersion (k : Type u) [Field k] (n : ℕ) : base k ⟶ (cover k).left :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k) n))

/-- The immersion `f_n` is `Spec` of the product projection at `n`. -/
theorem immersion_def (k : Type u) [Field k] (n : ℕ) :
    immersion k n =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k) n)) := by rfl

/-- The projection `pr_n` is compatible with the structure map of `U` over `S`. -/
theorem immersion_comp_cover_hom (k : Type u) [Field k] (n : ℕ) :
    immersion k n ≫ (cover k).hom = 𝟙 (base k) := by
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k) n)) ≫
      Spec.map (productAlgebraMap k) = 𝟙 (base k)
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

/-- Each projection `pr_n` defines an open immersion `f_n : S ⟶ U`. -/
instance instIsOpenImmersion_immersion (k : Type u) [Field k] (n : ℕ) :
    IsOpenImmersion (immersion k n) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ k) n)))
  infer_instance

/-- Each projection `pr_n` defines a closed immersion `f_n : S ⟶ U`. -/
instance instIsClosedImmersion_immersion (k : Type u) [Field k] (n : ℕ) :
    IsClosedImmersion (immersion k n) :=
  IsClosedImmersion.spec_of_surjective _ (Function.surjective_eval n)

set_option backward.isDefEq.respectTransparency false in
/-- Images of coordinate immersions can meet only when their indices agree. -/
theorem immersion_index_eq_of_apply_eq (k : Type u) [Field k] {n m : ℕ}
    (x y : base k) (h : immersion k n x = immersion k m y) : n = m := by
  change PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ℕ ↦ k) n) x =
    PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ℕ ↦ k) m) y at h
  by_contra hnm
  have he : Pi.single (M := fun _ : ℕ ↦ k) m (1 : k) m ∈ y.asIdeal :=
    (PrimeSpectrum.ext_iff.mp h).le (x := Pi.single (M := fun _ : ℕ ↦ k) m (1 : k))
      (show Pi.single (M := fun _ : ℕ ↦ k) m (1 : k) n ∈ x.asIdeal by simp [Ne.symm hnm])
  simpa [← Ideal.eq_top_iff_one, y.2.ne_top] using he

/-- The morphism `f_n` as a morphism of schemes over `S`. -/
def immersionOver (k : Type u) [Field k] (n : ℕ) :
    Over.mk (𝟙 (base k)) ⟶ cover k :=
  Over.homMk (immersion k n) (immersion_comp_cover_hom k n)

/-- The underlying scheme morphism of `immersionOver k n` is `immersion k n`. -/
theorem immersionOver_left (k : Type u) [Field k] (n : ℕ) :
    (immersionOver k n).left = immersion k n := by rfl

/-- The `i`-th summand of the relation scheme: the cover on the diagonal index, and a copy of
`S` on each off-diagonal index. -/
def relationComponent (k : Type u) [Field k] : relationIndex → Over (base k)
  | none => cover k
  | some _ => Over.mk (𝟙 (base k))

/-- The diagonal summand of the relation is the cover `U`. -/
theorem relationComponent_none (k : Type u) [Field k] :
    relationComponent k none = cover k := by rfl

/-- An off-diagonal summand of the relation is a copy of `S` over `S`. -/
theorem relationComponent_some (k : Type u) [Field k] (p : offDiagonal) :
    relationComponent k (some p) = Over.mk (𝟙 (base k)) := by rfl

/-- The component of `j` on the summand indexed by `i`: the relative diagonal on `U`, and
`(f_n, f_m)` on the copy of `S` indexed by `(n, m)`. -/
def relationComponentHom (k : Type u) [Field k] :
    (i : relationIndex) → relationComponent k i ⟶ cover k ⨯ cover k
  | none => prod.lift (𝟙 (cover k)) (𝟙 (cover k))
  | some p => prod.lift (immersionOver k p.1.1) (immersionOver k p.1.2)

/-- On the diagonal summand, `j` is the relative diagonal of `U` over `S`. -/
theorem relationComponentHom_none (k : Type u) [Field k] :
    relationComponentHom k none = prod.lift (𝟙 (cover k)) (𝟙 (cover k)) := by rfl

/-- On the `(n, m)` summand, `j` is the pair `(f_n, f_m)`. -/
theorem relationComponentHom_some (k : Type u) [Field k] (p : offDiagonal) :
    relationComponentHom k (some p) =
      prod.lift (immersionOver k p.1.1) (immersionOver k p.1.2) := by rfl

/-- The relation scheme `R = U ⨿ ∐_{n ≠ m} S` as an object over `S`. -/
def relationOver (k : Type u) [Field k] : Over (base k) :=
  ∐ relationComponent k

/-- The underlying scheme of `relationOver` is the coproduct of the relation summands. -/
theorem relationOver_eq (k : Type u) [Field k] :
    relationOver k = ∐ relationComponent k := by rfl

/-- The morphism `j : R ⟶ U ×_S U` equal to `Δ_{U/S}` on the `U` summand and to
`(f_n, f_m)` on the `(n, m)` summand. -/
def relationHom (k : Type u) [Field k] : relationOver k ⟶ cover k ⨯ cover k :=
  Sigma.desc (relationComponentHom k)

/-- The defining map of the relation is the coproduct fold of the component maps. -/
theorem relationHom_eq (k : Type u) [Field k] :
    relationHom k = Sigma.desc (relationComponentHom k) := by rfl

/-- The pre-relation on `U` over `S` with source `R` and defining map `j`. -/
def preRelation (k : Type u) [Field k] : Scheme.PreRelation (cover k) :=
  Scheme.PreRelation.ofHom (relationHom k)

/-- The defining arrow of `preRelation k` is `relationHom k`. -/
theorem preRelation_hom (k : Type u) [Field k] :
    (preRelation k).hom = relationHom k := by rfl

/-- The first projection of the relation, restricted to the diagonal summand, is the identity. -/
theorem preRelation_t_none (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) none ≫ (preRelation k).t = 𝟙 (cover k) := by
  change Sigma.ι (relationComponent k) none ≫ Sigma.desc (relationComponentHom k) ≫ prod.fst =
    𝟙 (relationComponent k none)
  simp only [Sigma.ι_desc_assoc, relationComponentHom]
  rw [prod.lift_fst]
  rfl

/-- The second projection of the relation, restricted to the diagonal summand, is the identity. -/
theorem preRelation_s_none (k : Type u) [Field k] :
    Sigma.ι (relationComponent k) none ≫ (preRelation k).s = 𝟙 (cover k) := by
  change Sigma.ι (relationComponent k) none ≫ Sigma.desc (relationComponentHom k) ≫ prod.snd =
    𝟙 (relationComponent k none)
  simp only [Sigma.ι_desc_assoc, relationComponentHom]
  rw [prod.lift_snd]
  rfl

/-- The first projection of the relation, restricted to the `(n, m)` summand, is `f_n`. -/
theorem preRelation_t_some (k : Type u) [Field k] (p : offDiagonal) :
    Sigma.ι (relationComponent k) (some p) ≫ (preRelation k).t = immersionOver k p.1.1 := by
  change Sigma.ι (relationComponent k) (some p) ≫ Sigma.desc (relationComponentHom k) ≫ prod.fst =
    immersionOver k p.1.1
  simp only [Sigma.ι_desc_assoc, relationComponentHom]
  rw [prod.lift_fst]

/-- The second projection of the relation, restricted to the `(n, m)` summand, is `f_m`. -/
theorem preRelation_s_some (k : Type u) [Field k] (p : offDiagonal) :
    Sigma.ι (relationComponent k) (some p) ≫ (preRelation k).s = immersionOver k p.1.2 := by
  change Sigma.ι (relationComponent k) (some p) ≫ Sigma.desc (relationComponentHom k) ≫ prod.snd =
    immersionOver k p.1.2
  simp only [Sigma.ι_desc_assoc, relationComponentHom]
  rw [prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem property_of_relationComponents (k : Type u) [Field k]
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    (f : relationOver k ⟶ cover k)
    (hf : ∀ i, P (Sigma.ι (relationComponent k) i ≫ f).left) : P f.left := by
  let q := sigmaComparison (Over.forget (base k)) (relationComponent k)
  have hq : IsIso q := by dsimp [q]; infer_instance
  have heq : q ≫ f.left =
      Sigma.desc (fun i ↦ (Sigma.ι (relationComponent k) i ≫ f).left) := by
    apply Sigma.hom_ext
    intro i
    simp only [q, Sigma.ι_desc, ι_comp_sigmaComparison_assoc, Over.comp_left]
    rfl
  apply (MorphismProperty.cancel_left_of_respectsIso P q f.left).mp
  rw [heq]
  exact IsZariskiLocalAtSource.sigmaDesc hf

set_option backward.isDefEq.respectTransparency false in
/-- The first relation projection is étale, since its restrictions to the coproduct
summands are the identity and the open immersions `f_n`. -/
theorem etale_preRelation_t (k : Type u) [Field k] : Etale (preRelation k).t.left := by
  apply property_of_relationComponents k (@Etale)
  intro i
  cases i with
  | none =>
      rw [preRelation_t_none]
      change Etale (𝟙 (cover k).left)
      infer_instance
  | some p =>
      rw [preRelation_t_some]
      change Etale (immersion k p.1.1)
      infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The second relation projection is étale, by the same coproduct-local criterion. -/
theorem etale_preRelation_s (k : Type u) [Field k] : Etale (preRelation k).s.left := by
  apply property_of_relationComponents k (@Etale)
  intro i
  cases i with
  | none =>
      rw [preRelation_s_none]
      change Etale (𝟙 (cover k).left)
      infer_instance
  | some p =>
      rw [preRelation_s_some]
      change Etale (immersion k p.1.2)
      infer_instance

/-- Inversion fixes the diagonal summand and interchanges the `(n, m)` and `(m, n)`
summands. This is an explicit coproduct map. -/
def relationInverse (k : Type u) [Field k] : relationOver k ⟶ relationOver k :=
  Sigma.desc fun
    | none => Sigma.ι (relationComponent k) none
    | some p => Sigma.ι (relationComponent k) (some ⟨(p.1.2, p.1.1), p.2.symm⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Inversion exchanges the first and second projections. -/
theorem relationInverse_t (k : Type u) [Field k] :
    relationInverse k ≫ (preRelation k).t = (preRelation k).s := by
  apply Sigma.hom_ext
  intro i
  cases i with
  | none => simp [relationInverse, preRelation_t_none, preRelation_s_none]
  | some p => simp [relationInverse, preRelation_t_some, preRelation_s_some]

set_option backward.isDefEq.respectTransparency false in
/-- Inversion exchanges the second and first projections. -/
theorem relationInverse_s (k : Type u) [Field k] :
    relationInverse k ≫ (preRelation k).s = (preRelation k).t := by
  apply Sigma.hom_ext
  intro i
  cases i with
  | none => simp [relationInverse, preRelation_t_none, preRelation_s_none]
  | some p => simp [relationInverse, preRelation_t_some, preRelation_s_some]

set_option backward.isDefEq.respectTransparency false in
/-- Inverting twice is the identity on the relation scheme. -/
theorem relationInverse_involutive (k : Type u) [Field k] :
    relationInverse k ≫ relationInverse k = 𝟙 (relationOver k) := by
  apply Sigma.hom_ext
  intro i
  change Sigma.ι (relationComponent k) i ≫ relationInverse k ≫ relationInverse k =
    Sigma.ι (relationComponent k) i
  cases i <;> simp [relationInverse]

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal summand witnesses reflexivity on every scheme of points over `S`. -/
theorem preRelation_pointRel_refl (k : Type u) [Field k] (T : Over (base k))
    (x : T ⟶ cover k) : (preRelation k).pointRel T x x := by
  refine ⟨x ≫ Sigma.ι (relationComponent k) none, ?_, ?_⟩
  · rw [Category.assoc, preRelation_t_none, Category.comp_id]
  · rw [Category.assoc, preRelation_s_none, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse witnesses symmetry on every scheme of points over `S`. -/
theorem preRelation_pointRel_symm (k : Type u) [Field k] (T : Over (base k))
    {x y : T ⟶ cover k} (h : (preRelation k).pointRel T x y) :
    (preRelation k).pointRel T y x := by
  obtain ⟨r, ht, hs⟩ := h
  exact ⟨r ≫ relationInverse k, by simpa [Category.assoc, relationInverse_t] using hs,
    by simpa [Category.assoc, relationInverse_s] using ht⟩

set_option backward.isDefEq.respectTransparency false in
private def relationOpenCover (k : Type u) [Field k] : (relationOver k).left.OpenCover :=
  (sigmaOpenCover (fun i ↦ (relationComponent k i).left)).pushforwardIso
    (sigmaComparison (Over.forget (base k)) (relationComponent k))

set_option backward.isDefEq.respectTransparency false in
private theorem relationOpenCover_f (k : Type u) [Field k] (i : relationIndex) :
    (relationOpenCover k).f i = (Sigma.ι (relationComponent k) i).left := by
  change Sigma.ι (fun i ↦ (relationComponent k i).left) i ≫
    sigmaComparison (Over.forget (base k)) (relationComponent k) = _
  exact ι_comp_sigmaComparison (Over.forget (base k)) (relationComponent k) i

set_option backward.isDefEq.respectTransparency false in
/-- The relation projections jointly distinguish points of the relation scheme. -/
theorem preRelation_jointlyInjective (k : Type u) [Field k]
    (r r' : (relationOver k).left)
    (ht : (preRelation k).t.left r = (preRelation k).t.left r')
    (hs : (preRelation k).s.left r = (preRelation k).s.left r') : r = r' := by
  obtain ⟨i, x, hx⟩ := (relationOpenCover k).exists_eq r
  obtain ⟨j, y, hy⟩ := (relationOpenCover k).exists_eq r'
  change (relationComponent k i).left at x
  change (relationComponent k j).left at y
  simp only [relationOpenCover_f] at hx hy
  subst r
  subst r'
  change (Sigma.ι (relationComponent k) i ≫ (preRelation k).t).left x =
    (Sigma.ι (relationComponent k) j ≫ (preRelation k).t).left y at ht
  change (Sigma.ι (relationComponent k) i ≫ (preRelation k).s).left x =
    (Sigma.ι (relationComponent k) j ≫ (preRelation k).s).left y at hs
  cases i <;> cases j
  all_goals
    simp only [preRelation_t_none, preRelation_t_some, preRelation_s_none,
      preRelation_s_some, Over.id_left, immersionOver_left] at ht hs
  · exact congrArg (fun z ↦ (Sigma.ι (relationComponent k) none).left z) ht
  · rename_i q
    exact (q.2 (immersion_index_eq_of_apply_eq k y y (ht.symm.trans hs))).elim
  · rename_i p
    exact (p.2 (immersion_index_eq_of_apply_eq k x x (ht.trans hs.symm))).elim
  · rename_i p q
    have hpq : p = q := Subtype.ext (Prod.ext
      (immersion_index_eq_of_apply_eq k x y ht)
      (immersion_index_eq_of_apply_eq k x y hs))
    subst q
    have hxy : x = y := (inferInstance : Subsingleton (base k)).elim x y
    subst y
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first projection is surjective on stalks: on every summand it is an open immersion. -/
theorem surjectiveOnStalks_preRelation_t (k : Type u) [Field k] :
    SurjectiveOnStalks (preRelation k).t.left := by
  apply property_of_relationComponents k (@SurjectiveOnStalks)
  intro i
  cases i with
  | none =>
      rw [preRelation_t_none]
      change SurjectiveOnStalks (𝟙 (cover k).left)
      infer_instance
  | some p =>
      rw [preRelation_t_some]
      change SurjectiveOnStalks (immersion k p.1.1)
      infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The defining arrow of the relation is a monomorphism of schemes. -/
theorem mono_relationHom_left (k : Type u) [Field k] : Mono (relationHom k).left := by
  haveI : SurjectiveOnStalks ((relationHom k).left ≫
      (prod.fst (X := cover k) (Y := cover k)).left) := surjectiveOnStalks_preRelation_t k
  haveI : SurjectiveOnStalks (relationHom k).left := SurjectiveOnStalks.of_comp
    (relationHom k).left (prod.fst (X := cover k) (Y := cover k)).left
  apply SurjectiveOnStalks.mono_of_injective
  intro r r' h
  apply preRelation_jointlyInjective k r r'
  · exact congrArg ((prod.fst (X := cover k) (Y := cover k)).left) h
  · exact congrArg ((prod.snd (X := cover k) (Y := cover k)).left) h

set_option backward.isDefEq.respectTransparency false in
/-- The two projections are jointly monic in the slice category. -/
theorem jointlyMono_preRelation (k : Type u) [Field k] :
    JointlyMono₂ (preRelation k).t (preRelation k).s := by
  haveI : Mono (relationHom k).left := mono_relationHom_left k
  haveI : Mono (relationHom k) := Over.mono_of_mono_left _
  constructor
  intro T a b ht hs
  apply (cancel_mono (relationHom k)).mp
  apply prod.hom_ext
  · change a ≫ (relationHom k ≫ prod.fst) = b ≫ (relationHom k ≫ prod.fst) at ht
    simpa only [Category.assoc] using ht
  · change a ≫ (relationHom k ≫ prod.snd) = b ≫ (relationHom k ≫ prod.snd) at hs
    simpa only [Category.assoc] using hs

set_option backward.isDefEq.respectTransparency false in
private theorem jointlyMono_left {S : Scheme.{u}} {R U : Over S}
    (t s : R ⟶ U) [JointlyMono₂ t s] : JointlyMono₂ t.left s.left := by
  constructor
  intro Z f g ht hs
  have hb : g ≫ R.hom = f ≫ R.hom := by
    have h := congrArg (fun z ↦ z ≫ U.hom) ht
    simpa only [Category.assoc, Over.w] using h.symm
  let a : Over.mk (f ≫ R.hom) ⟶ R := Over.homMk f rfl
  let b : Over.mk (f ≫ R.hom) ⟶ R := Over.homMk g hb
  have he : a = b := JointlyMono₂.right_cancellation a b
    (by apply Over.OverMorphism.ext; exact ht)
    (by apply Over.OverMorphism.ext; exact hs)
  exact congrArg Over.Hom.left he

set_option backward.isDefEq.respectTransparency false in
private theorem pointRel_of_openCover {S : Scheme.{u}} {U : Over S}
    (P : Scheme.PreRelation U) [JointlyMono₂ P.t P.s] {T : Over S}
    (𝒰 : T.left.OpenCover) {x y : T ⟶ U}
    (h : ∀ i, P.pointRel (Over.mk (𝒰.f i ≫ T.hom))
      (Over.homMk (𝒰.f i) rfl ≫ x) (Over.homMk (𝒰.f i) rfl ≫ y)) :
    P.pointRel T x y := by
  classical
  letI := jointlyMono_left P.t P.s
  choose r ht hs using h
  have ht' : ∀ i, (r i).left ≫ P.t.left = 𝒰.f i ≫ x.left :=
    fun i ↦ congrArg Over.Hom.left (ht i)
  have hs' : ∀ i, (r i).left ≫ P.s.left = 𝒰.f i ≫ y.left :=
    fun i ↦ congrArg Over.Hom.left (hs i)
  have hc : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (r i).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (r j).left := by
    intro i j
    apply JointlyMono₂.right_cancellation (p₁ := P.t.left) (p₂ := P.s.left)
    · simp only [Category.assoc, ht']
      rw [← Category.assoc, pullback.condition, Category.assoc]
    · simp only [Category.assoc, hs']
      rw [← Category.assoc, pullback.condition, Category.assoc]
  let f := 𝒰.glueMorphisms (fun i ↦ (r i).left) hc
  have hf : ∀ i, 𝒰.f i ≫ f = (r i).left := by
    intro i
    exact 𝒰.ι_glueMorphisms _ hc i
  have hb : f ≫ P.left.hom = T.hom := by
    apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, hf, Over.w]
    rfl
  refine ⟨Over.homMk f hb, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    apply 𝒰.hom_ext
    intro i
    change 𝒰.f i ≫ (f ≫ P.t.left) = 𝒰.f i ≫ x.left
    rw [← Category.assoc, hf, ht']
  · apply Over.OverMorphism.ext
    apply 𝒰.hom_ext
    intro i
    change 𝒰.f i ≫ (f ≫ P.s.left) = 𝒰.f i ≫ y.left
    rw [← Category.assoc, hf, hs']

set_option backward.isDefEq.respectTransparency false in
private theorem relationComponent_lift_of_cover (k : Type u) [Field k]
    {T : Over (base k)} (r : T ⟶ relationOver k) (i : relationIndex) :
    ∃ a : Over.mk (((relationOpenCover k).pullback₁ r.left).f i ≫ T.hom) ⟶
        relationComponent k i,
      a ≫ Sigma.ι (relationComponent k) i =
        Over.homMk (((relationOpenCover k).pullback₁ r.left).f i) rfl ≫ r := by
  have hh := (relationOpenCover k).pullbackHom_map r.left i
  rw [relationOpenCover_f] at hh
  have ha : (relationOpenCover k).pullbackHom r.left i ≫ (relationComponent k i).hom =
      ((relationOpenCover k).pullback₁ r.left).f i ≫ T.hom := by
    rw [← Over.w (Sigma.ι (relationComponent k) i), ← Category.assoc, hh, Category.assoc]
    exact congrArg (fun z ↦ ((relationOpenCover k).pullback₁ r.left).f i ≫ z) (Over.w r)
  exact ⟨Over.homMk _ ha, by apply Over.OverMorphism.ext; exact hh⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relationComponent_comp (k : Type u) [Field k]
    {T : Over (base k)} {i j : relationIndex}
    (a : T ⟶ relationComponent k i) (b : T ⟶ relationComponent k j)
    (h : a ≫ Sigma.ι (relationComponent k) i ≫ (preRelation k).s =
      b ≫ Sigma.ι (relationComponent k) j ≫ (preRelation k).t) :
    ∃ c : T ⟶ relationOver k,
      c ≫ (preRelation k).t = a ≫ Sigma.ι (relationComponent k) i ≫ (preRelation k).t ∧
      c ≫ (preRelation k).s = b ≫ Sigma.ι (relationComponent k) j ≫ (preRelation k).s := by
  cases i with
  | none =>
      refine ⟨b ≫ Sigma.ι (relationComponent k) j, ?_, rfl⟩
      simpa only [Category.assoc, preRelation_s_none, preRelation_t_none,
        Category.comp_id] using h.symm
  | some p =>
      cases j with
      | none =>
          refine ⟨a ≫ Sigma.ι (relationComponent k) (some p), rfl, ?_⟩
          simpa only [Category.assoc, preRelation_s_none, preRelation_t_none,
            Category.comp_id] using h
      | some q =>
          have hab : a = b := by
            apply Over.OverMorphism.ext
            have ha := Over.w a
            have hb := Over.w b
            change a.left ≫ 𝟙 (base k) = T.hom at ha
            change b.left ≫ 𝟙 (base k) = T.hom at hb
            exact (Category.comp_id a.left).symm.trans
              (ha.trans (hb.symm.trans (Category.comp_id b.left)))
          by_cases e : p.1.1 = q.1.2
          · refine ⟨a ≫ immersionOver k p.1.1 ≫ Sigma.ι (relationComponent k) none, ?_, ?_⟩
            · simp [Category.assoc, preRelation_t_none, preRelation_t_some]
            · simp [Category.assoc, preRelation_s_none, preRelation_s_some, hab, e]
          · let pq : offDiagonal := ⟨(p.1.1, q.1.2), e⟩
            refine ⟨a ≫ Sigma.ι (relationComponent k) (some pq), ?_, ?_⟩
            · simp [Category.assoc, preRelation_t_some, pq]
            · simp [Category.assoc, preRelation_s_some, pq, hab]

set_option backward.isDefEq.respectTransparency false in
/-- Composable relation arrows admit a composite with the prescribed endpoints. -/
theorem preRelation_comp_exists (k : Type u) [Field k] {T : Over (base k)}
    (a b : T ⟶ relationOver k)
    (h : a ≫ (preRelation k).s = b ≫ (preRelation k).t) :
    ∃ c : T ⟶ relationOver k,
      c ≫ (preRelation k).t = a ≫ (preRelation k).t ∧
      c ≫ (preRelation k).s = b ≫ (preRelation k).s := by
  letI := jointlyMono_preRelation k
  apply pointRel_of_openCover (preRelation k) ((relationOpenCover k).pullback₁ a.left)
  intro i
  let Ti := Over.mk (((relationOpenCover k).pullback₁ a.left).f i ≫ T.hom)
  let e : Ti ⟶ T := Over.homMk (((relationOpenCover k).pullback₁ a.left).f i) rfl
  obtain ⟨ai, hai⟩ := relationComponent_lift_of_cover k a i
  let bi : Ti ⟶ relationOver k := e ≫ b
  apply pointRel_of_openCover (preRelation k) ((relationOpenCover k).pullback₁ bi.left)
  intro j
  let Tij := Over.mk (((relationOpenCover k).pullback₁ bi.left).f j ≫ Ti.hom)
  let e' : Tij ⟶ Ti := Over.homMk (((relationOpenCover k).pullback₁ bi.left).f j) rfl
  obtain ⟨bj, hbj⟩ := relationComponent_lift_of_cover k bi j
  have hm : (e' ≫ ai) ≫ Sigma.ι (relationComponent k) i ≫ (preRelation k).s =
      bj ≫ Sigma.ι (relationComponent k) j ≫ (preRelation k).t := by
    calc
      (e' ≫ ai) ≫ Sigma.ι (relationComponent k) i ≫ (preRelation k).s =
          e' ≫ e ≫ a ≫ (preRelation k).s := by
            simpa only [Category.assoc] using
              congrArg (fun z ↦ e' ≫ z ≫ (preRelation k).s) hai
      _ = e' ≫ e ≫ b ≫ (preRelation k).t := by rw [h]
      _ = bj ≫ Sigma.ι (relationComponent k) j ≫ (preRelation k).t := by
            simpa only [bi, Category.assoc] using
              (congrArg (fun z ↦ z ≫ (preRelation k).t) hbj).symm
  obtain ⟨c, hct, hcs⟩ := relationComponent_comp k (e' ≫ ai) bj hm
  refine ⟨c, ?_, ?_⟩
  · calc
      c ≫ (preRelation k).t =
          (e' ≫ ai) ≫ Sigma.ι (relationComponent k) i ≫ (preRelation k).t := hct
      _ = e' ≫ (e ≫ (a ≫ (preRelation k).t)) := by
            simpa only [Category.assoc] using
              congrArg (fun z ↦ e' ≫ z ≫ (preRelation k).t) hai
  · calc
      c ≫ (preRelation k).s = bj ≫ Sigma.ι (relationComponent k) j ≫ (preRelation k).s := hcs
      _ = e' ≫ (e ≫ (b ≫ (preRelation k).s)) := by
            simpa only [bi, Category.assoc] using
              congrArg (fun z ↦ z ≫ (preRelation k).s) hbj

/-- The two projections of `j` are étale and `j` is an equivalence relation. -/
instance instIsEtaleEquivalenceRelation_preRelation (k : Type u) [Field k] :
    (preRelation k).IsEtaleEquivalenceRelation := by
  letI := jointlyMono_preRelation k
  obtain ⟨c, hct, hcs⟩ := preRelation_comp_exists k
    (pullback.fst (preRelation k).s (preRelation k).t)
    (pullback.snd (preRelation k).s (preRelation k).t) pullback.condition
  let E : CategoryTheory.EquivalenceRelation (preRelation k).t (preRelation k).s :=
    { right_cancellation := JointlyMono₂.right_cancellation
      r := Sigma.ι (relationComponent k) none
      s := relationInverse k
      c := pullback.cone (preRelation k).s (preRelation k).t
      isLimit := pullback.isLimit (preRelation k).s (preRelation k).t
      t := c
      reflexivity₁ := preRelation_t_none k
      reflexivity₂ := preRelation_s_none k
      symmetry₁ := relationInverse_t k
      symmetry₂ := relationInverse_s k
      transitivity₁ := hct
      transitivity₂ := hcs }
  exact ⟨E.isEquivalenceRelation, etale_preRelation_t k, etale_preRelation_s k⟩

/-- The open point `u_n ∈ |U|` corresponding to the immersion `f_n`. -/
def openPoint (k : Type u) [Field k] (n : ℕ) : (cover k).left :=
  immersion k n (IsLocalRing.closedPoint k)

/-- The point `u_n` lies in the image of `f_n`. -/
theorem openPoint_mem_range_immersion (k : Type u) [Field k] (n : ℕ) :
    openPoint k n ∈ Set.range (immersion k n) := by
  exact ⟨IsLocalRing.closedPoint k, rfl⟩

/-- The ideal of finitely supported sequences in the infinite product. -/
def finiteSupportIdeal (k : Type u) [Field k] : Ideal (ℕ → k) :=
  Ideal.span (Set.range fun n : ℕ ↦ Pi.single n (1 : k))

/-- Membership in the finite-support ideal is finite support of the sequence. -/
theorem finiteSupportIdeal_mem_iff {k : Type u} [Field k] (x : ℕ → k) :
    x ∈ finiteSupportIdeal k ↔ (Function.support x).Finite := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Finsupp.mem_ideal_span_range_iff_exists_finsupp).mp h
    have hs : Function.support (c.sum (fun i a ↦ a * Pi.single i (1 : k))) ⊆
        (c.support : Set ℕ) := by
      intro n hn
      by_contra hnc
      apply hn
      have hsumeq :=
        Finsupp.sum_of_support_subset c (by rfl)
          (fun i a ↦ a * Pi.single i (1 : k)) (by intro i hi; simp)
      rw [hsumeq]
      simp only [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases e : i = n
      · exact False.elim (hnc (e ▸ hi))
      · simp [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm e)]
    rw [← hc]
    exact (Set.Finite.subset c.support.finite_toSet hs)
  · intro hfin
    let s : Finset ℕ := hfin.toFinset
    have hf : ∀ i : ℕ, Pi.single (M := fun _ : ℕ ↦ k) i (x i) ≠ 0 → i ∈ s := by
      intro i hi
      apply hfin.mem_toFinset.mpr
      intro hxi
      apply hi
      simp [hxi]
    let c : ℕ →₀ (ℕ → k) :=
      Finsupp.onFinset s (fun i ↦ Pi.single (M := fun _ : ℕ ↦ k) i (x i)) hf
    have hcs : (c.support : Set ℕ) ⊆ s := by
      intro i hi
      have hsupp : c.support =
          {a ∈ s | Pi.single (M := fun _ : ℕ ↦ k) a (x a) ≠ 0} := by
        dsimp [c]
        exact Finsupp.support_onFinset hf
      rw [hsupp] at hi
      exact (Finset.mem_filter.mp hi).1
    apply (Finsupp.mem_ideal_span_range_iff_exists_finsupp).mpr
    refine ⟨c, ?_⟩
    ext n
    have hsumeq :=
      Finsupp.sum_of_support_subset c hcs
        (fun i a ↦ a * Pi.single i (1 : k)) (by intro i hi; simp)
    rw [hsumeq, Finset.sum_apply]
    by_cases hn : x n = 0
    · have hns : n ∉ s := by
        intro hns
        exact (Function.mem_support.mp (hfin.mem_toFinset.mp hns)) hn
      rw [hn]
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Pi.mul_apply]
      by_cases e : i = n
      · exact False.elim (hns (e ▸ hi))
      · simp [Pi.single_eq_of_ne (Ne.symm e)]
    · have hns : n ∈ s := hfin.mem_toFinset.mpr (Function.mem_support.mpr hn)
      rw [Finset.sum_eq_single n]
      · simp [c, Pi.mul_apply]
      · intro i hi e
        simp [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm e)]
      · intro hne
        exact (hne hns).elim

end AlgebraicGeometry.AlgebraicSpace.InfiniteProduct
