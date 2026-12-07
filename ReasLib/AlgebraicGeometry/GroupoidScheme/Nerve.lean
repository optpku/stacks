module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Degreewise
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Preserves
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Coskeletal
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected

/-!
# Internal nerve of a groupoid scheme

A groupoid scheme `(U, R, s, t, c, e, i)` over `S` determines a 2-truncated simplicial object
in `Over S` with terms `U`, `R`, and `pullback s t`, and the associated simplicial scheme is the
2-coskeleton of that truncation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The recursive n-fold fibre product of `R` over `(s, t)`, together with the
later-first projections onto `R`. -/
def composableWithπ {S : Scheme.{u}} (G : GroupoidScheme S) :
    (n : ℕ) → Σ' (X : Over S), Fin n → (X ⟶ G.R)
  | 0 => ⟨G.U, fun i => nomatch i⟩
  | 1 => ⟨G.R, fun _ => 𝟙 G.R⟩
  | n + 2 =>
      let prev := composableWithπ G (n + 1)
      let rest := prev.2 ⟨0, Nat.succ_pos n⟩ ≫ G.t
      ⟨pullback G.s rest, fun i =>
        if h : i.1 = 0 then pullback.fst G.s rest
        else pullback.snd G.s rest ≫ prev.2 (Fin.subNat 1 i (Nat.pos_of_ne_zero h))⟩

/-- The n-fold fibre product `R ×_{s,U,t} ⋯ ×_{s,U,t} R` with `n` factors, as an object over `S`.
The `0`-fold product is `U` and the `1`-fold product is `R`. -/
def composable {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) : Over S :=
  (composableWithπ G n).1

/-- The later-first family of projections from the n-fold fibre product onto `R`. Index `0` is the
later-most factor. -/
def composableπ {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    Fin n → (composable G n ⟶ G.R) :=
  (composableWithπ G n).2

set_option backward.isDefEq.respectTransparency false in
/-- Adjacent later-first projections of the n-fold fibre product are composable over `(s, t)`. -/
theorem composableπ_adjacent {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin n) :
    composableπ G (n + 1) i.castSucc ≫ G.s =
      composableπ G (n + 1) i.succ ≫ G.t := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change pullback.fst G.s (composableπ G (n + 1) 0 ≫ G.t) ≫ G.s =
          (pullback.snd G.s (composableπ G (n + 1) 0 ≫ G.t) ≫
            composableπ G (n + 1) 0) ≫ G.t
        simpa only [Category.assoc] using
          (pullback.condition (f := G.s) (g := composableπ G (n + 1) 0 ≫ G.t))
      · change (pullback.snd G.s (composableπ G (n + 1) 0 ≫ G.t) ≫
            composableπ G (n + 1) j.castSucc) ≫ G.s =
          (pullback.snd G.s (composableπ G (n + 1) 0 ≫ G.t) ≫
            composableπ G (n + 1) j.succ) ≫ G.t
        simpa only [Category.assoc] using
          congrArg
            (fun f => pullback.snd G.s (composableπ G (n + 1) 0 ≫ G.t) ≫ f)
            (ih j)

/-- The vertices of the n-simplex of composable arrows, numbered from source to target. -/
def composable.vertex {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin (n + 1)) :
    composable G n ⟶ G.U :=
  match n, i with
  | 0, _ => 𝟙 G.U
  | n + 1, i =>
      if (i : ℕ) = n + 1 then
        composableπ G (n + 1) ⟨0, Nat.succ_pos n⟩ ≫ G.t
      else
        composableπ G (n + 1) ⟨n - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le n i)⟩ ≫ G.s

/-- Reconstruct a morphism into the n-fold fibre product from an n-simplex of the point groupoid. -/
def ofComposableArrows {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S} :
    ∀ n, ComposableArrows (G.groupoidPoints T) n → (T ⟶ composable G n)
  | 0, F => F.obj' 0
  | 1, F => (F.map' 0 1).arrow
  | n + 2, F =>
      pullback.lift (F.map' (n + 1) (n + 2)).arrow
        (ofComposableArrows G (n + 1) F.δlast) sorry

/-- Each reverse-indexed arrow has the corresponding consecutive vertices as its endpoints. -/
theorem composable.vertex_endpoints {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) (p : T ⟶ composable G (n + 1)) (i : Fin (n + 1)) :
    (p ≫ composableπ G (n + 1) ⟨n - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le n i)⟩) ≫ G.s =
        p ≫ composable.vertex G (n + 1) i.castSucc ∧
      (p ≫ composableπ G (n + 1) ⟨n - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le n i)⟩) ≫ G.t =
        p ≫ composable.vertex G (n + 1) i.succ := by
  constructor
  · have hi : (i : ℕ) ≠ n + 1 := Nat.ne_of_lt i.is_lt
    simp [composable.vertex, hi, Category.assoc]
  · by_cases hi : (i : ℕ) = n
    · simp [composable.vertex, hi, Category.assoc]
    · let j : Fin n := ⟨n - ((i : ℕ) + 1), by omega⟩
      have he : j.succ = ⟨n - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le n i)⟩ :=
        Fin.ext (by dsimp [j]; omega)
      simp only [composable.vertex, Fin.val_succ, Nat.add_right_cancel_iff, if_neg hi]
      change (p ≫ composableπ G (n + 1) _) ≫ G.t =
        p ≫ (composableπ G (n + 1) j.castSucc ≫ G.s)
      rw [← he, Category.assoc]
      exact congrArg (fun f => p ≫ f) (composableπ_adjacent G n j).symm

/-- Send a morphism into the n-fold fibre product to an n-simplex of the point groupoid. -/
def toComposableArrows {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S} :
    ∀ n, (T ⟶ composable G n) → ComposableArrows (G.groupoidPoints T) n
  | 0, p => mk₀ p
  | 1, p => mk₁ (PointHom.ofArrow p rfl rfl)
  | n + 2, p =>
      mkOfObjOfMapSucc (fun i => p ≫ composable.vertex G (n + 2) i) fun i =>
        PointHom.ofArrow
          (p ≫ composableπ G (n + 2) ⟨n + 1 - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
          (composable.vertex_endpoints G (n + 1) p i).1 (composable.vertex_endpoints G (n + 1) p i).2

set_option backward.isDefEq.respectTransparency false in
/-- Maps into a positive-degree composable product are determined by their arrow projections. -/
theorem composable_hom_ext {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) {p q : T ⟶ composable G (n + 1)}
    (h : ∀ i, p ≫ composableπ G (n + 1) i = q ≫ composableπ G (n + 1) i) : p = q := by
  induction n with
  | zero =>
      have h0 := h 0
      change p ≫ 𝟙 G.R = q ≫ 𝟙 G.R at h0
      exact (Category.comp_id p).symm.trans (h0.trans (Category.comp_id q))
  | succ n ih =>
      apply pullback.hom_ext
      · simpa [composableπ, composableWithπ] using h 0
      · apply ih
        intro i
        have hs := h i.succ
        change p ≫ (pullback.snd _ _ ≫ composableπ G (n + 1) i) =
          q ≫ (pullback.snd _ _ ≫ composableπ G (n + 1) i) at hs
        simpa only [Category.assoc] using hs

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction preserves each reverse-indexed adjacent arrow of a pointwise simplex. -/
theorem ofComposableArrows_projection {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S} (n : ℕ)
    (F : ComposableArrows (G.groupoidPoints T) (n + 1))
    (i : Fin (n + 1)) :
    ofComposableArrows G (n + 1) F ≫ composableπ G (n + 1) i =
      (F.map (homOfLE (Fin.castSucc_le_succ i.rev))).arrow := by
  induction n with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change (F.map' 0 1).arrow ≫ 𝟙 G.R = (F.map' 0 1).arrow
      exact Category.comp_id _
  | succ n ih =>
      have hc : (F.map' (n + 1) (n + 2)).arrow ≫ G.s =
          ofComposableArrows G (n + 1) F.δlast ≫
            ((composableWithπ G (n + 1)).2 0 ≫ G.t) := by
        change (F.map' (n + 1) (n + 2)).arrow ≫ G.s =
          ofComposableArrows G (n + 1) F.δlast ≫ (composableπ G (n + 1) 0 ≫ G.t)
        rw [← Category.assoc, ih F.δlast 0]
        exact (F.map' (n + 1) (n + 2)).source.trans
          (F.δlast.map (homOfLE (Fin.castSucc_le_succ (0 : Fin (n + 1)).rev))).target.symm
      have hrec : ofComposableArrows G (n + 2) F =
          pullback.lift (F.map' (n + 1) (n + 2)).arrow
            (ofComposableArrows G (n + 1) F.δlast) hc := rfl
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hrec, composableπ, composableWithπ]
      · change (pullback.lift _ (ofComposableArrows G (n + 1) F.δlast) hc ≫
          (pullback.snd _ _ ≫ composableπ G (n + 1) j)) = _
        rw [← Category.assoc, pullback.lift_snd]
        let d : Fin (n + 2) → (T ⟶ G.R) :=
          fun k => (F.map (homOfLE (Fin.castSucc_le_succ k))).arrow
        have hd : (F.δlast.map (homOfLE (Fin.castSucc_le_succ j.rev))).arrow =
            d j.rev.castSucc := rfl
        exact (ih F.δlast j).trans (hd.trans (congrArg d (Fin.rev_succ j).symm))


set_option backward.isDefEq.respectTransparency false in
/-- Extraction preserves each reverse-indexed adjacent arrow. -/
theorem toComposableArrows_projection {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) (p : T ⟶ composable G (n + 1)) (i : Fin (n + 1)) :
    ((toComposableArrows G (n + 1) p).map
      (homOfLE (Fin.castSucc_le_succ i.rev))).arrow =
      p ≫ composableπ G (n + 1) i := by
  cases n with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      change p = p ≫ 𝟙 G.R
      exact (Category.comp_id p).symm
  | succ n =>
      change ((toComposableArrows G (n + 2) p).map' (i.rev : ℕ) ((i.rev : ℕ) + 1)).arrow = _
      simp only [toComposableArrows, mkOfObjOfMapSucc_map_succ]
      change p ≫ composableπ G (n + 2) _ = p ≫ composableπ G (n + 2) i
      congr 2
      apply Fin.ext
      dsimp [Fin.rev]
      omega

/-- Reconstruction after extracting the pointwise simplex returns the original morphism. -/
theorem of_toComposableArrows {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) (p : T ⟶ composable G n) :
    ofComposableArrows G n (toComposableArrows G n p) = p := by
  cases n with
  | zero => rfl
  | succ n =>
      apply composable_hom_ext G n
      intro i
      rw [ofComposableArrows_projection, toComposableArrows_projection]

set_option backward.isDefEq.respectTransparency false in
/-- In positive degree, the underlying adjacent arrows determine a simplex of the point groupoid. -/
theorem pointComposableArrows_ext {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) {F H : ComposableArrows (G.groupoidPoints T) (n + 1)}
    (h : ∀ i : Fin (n + 1),
      (F.map (homOfLE (Fin.castSucc_le_succ i.rev))).arrow =
        (H.map (homOfLE (Fin.castSucc_le_succ i.rev))).arrow) : F = H := by
  have hs (i : Fin (n + 1)) :
      (F.map (homOfLE (Fin.castSucc_le_succ i))).arrow =
        (H.map (homOfLE (Fin.castSucc_le_succ i))).arrow := by
    let dF (j : Fin (n + 1)) := (F.map (homOfLE (Fin.castSucc_le_succ j))).arrow
    let dH (j : Fin (n + 1)) := (H.map (homOfLE (Fin.castSucc_le_succ j))).arrow
    exact (congrArg dF (Fin.rev_rev i)).symm.trans
      ((h i.rev).trans (congrArg dH (Fin.rev_rev i)))
  have ho (i : Fin (n + 2)) : F.obj i = H.obj i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (F.map (homOfLE (Fin.castSucc_le_succ (Fin.last n)))).target.symm.trans
        ((congrArg (fun a => a ≫ G.t) (hs (Fin.last n))).trans
          (H.map (homOfLE (Fin.castSucc_le_succ (Fin.last n)))).target)
    · exact (F.map (homOfLE (Fin.castSucc_le_succ j))).source.symm.trans
        ((congrArg (fun a => a ≫ G.s) (hs j)).trans
          (H.map (homOfLE (Fin.castSucc_le_succ j))).source)
  apply ComposableArrows.ext ho
  intro i hi
  apply (conj_eqToHom_iff_heq _ _ (ho _) (ho _)).2
  exact PointHom.hext (ho _) (ho _) (hs ⟨i, hi⟩)

/-- Extracting the pointwise simplex after reconstruction returns the original simplex. -/
theorem to_ofComposableArrows {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    (n : ℕ) (F : ComposableArrows (G.groupoidPoints T) n) :
    toComposableArrows G n (ofComposableArrows G n F) = F := by
  cases n with
  | zero => exact ComposableArrows.ext₀ rfl
  | succ n =>
      apply pointComposableArrows_ext G n
      intro i
      rw [toComposableArrows_projection, ofComposableArrows_projection]

/-- Morphisms into the n-fold fibre product are n-simplices of the point groupoid. -/
def composablePointsEquiv {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (T : Over S) :
    (T ⟶ composable G n) ≃ ComposableArrows (G.groupoidPoints T) n where
  toFun := toComposableArrows G n
  invFun := ofComposableArrows G n
  left_inv := of_toComposableArrows G n
  right_inv := to_ofComposableArrows G n

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction commutes with pullback of points. -/
theorem ofComposableArrows_precomp {S : Scheme.{u}} (G : GroupoidScheme S) {T T' : Over S}
    (p : T' ⟶ T) (n : ℕ) (F : ComposableArrows (G.groupoidPoints T) n) :
    ofComposableArrows G n (F ⋙ G.points.map p.op) = p ≫ ofComposableArrows G n F := by
  cases n with
  | zero => rfl
  | succ n =>
      apply composable_hom_ext G n
      intro i
      rw [ofComposableArrows_projection, Category.assoc, ofComposableArrows_projection]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extraction commutes with pullback of points. -/
theorem toComposableArrows_precomp {S : Scheme.{u}} (G : GroupoidScheme S) {T T' : Over S}
    (p : T' ⟶ T) (n : ℕ) (q : T ⟶ composable G n) :
    toComposableArrows G n (p ≫ q) = toComposableArrows G n q ⋙ G.points.map p.op := by
  apply (composablePointsEquiv G n T').symm.injective
  change ofComposableArrows G n (toComposableArrows G n (p ≫ q)) =
    ofComposableArrows G n (toComposableArrows G n q ⋙ G.points.map p.op)
  rw [of_toComposableArrows, ofComposableArrows_precomp, of_toComposableArrows]

/-- The simplicial operator on n-fold fibre products induced by a morphism of simplices, using the
face orientation (`δ 0 = s` in degree one) via `SimplexCategory.rev`. -/
def simplexMap {S : Scheme.{u}} (G : GroupoidScheme S) {a b : SimplexCategory} (f : a ⟶ b) :
    composable G b.len ⟶ composable G a.len :=
  ofComposableArrows G a.len
    ((nerve (G.groupoidPoints (composable G b.len))).map (op (SimplexCategory.rev.map f))
      (toComposableArrows G b.len (𝟙 (composable G b.len))))

set_option backward.isDefEq.respectTransparency false in
/-- A simplex operator on a morphism is computed by reindexing its pointwise simplex. -/
theorem simplexMap_precomp {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over S}
    {a b : SimplexCategory} (p : T ⟶ composable G b.len) (f : a ⟶ b) :
    p ≫ simplexMap G f = ofComposableArrows G a.len
      ((nerve (G.groupoidPoints T)).map (op (SimplexCategory.rev.map f))
        (toComposableArrows G b.len p)) := by
  unfold simplexMap
  rw [← ofComposableArrows_precomp]
  have h : toComposableArrows G b.len p =
      toComposableArrows G b.len (𝟙 (composable G b.len)) ⋙ G.points.map p.op := by
    simpa using toComposableArrows_precomp G p b.len (𝟙 (composable G b.len))
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity simplex morphism induces the identity on composable arrows. -/
theorem simplexMap_id {S : Scheme.{u}} (G : GroupoidScheme S) (a : SimplexCategory) :
    simplexMap G (𝟙 a) = 𝟙 (composable G a.len) := by
  unfold simplexMap
  rw [CategoryTheory.Functor.map_id]
  change ofComposableArrows G a.len
    ((nerve (G.groupoidPoints (composable G a.len))).map (𝟙 (op a))
      (toComposableArrows G a.len (𝟙 (composable G a.len)))) = _
  rw [CategoryTheory.Functor.map_id]
  exact of_toComposableArrows G a.len (𝟙 (composable G a.len))

set_option backward.isDefEq.respectTransparency false in
/-- Simplex morphism composition acts contravariantly on composable arrows. -/
theorem simplexMap_comp {S : Scheme.{u}} (G : GroupoidScheme S) {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    simplexMap G (f ≫ g) = simplexMap G g ≫ simplexMap G f := by
  rw [simplexMap_precomp]
  unfold simplexMap
  rw [to_ofComposableArrows]
  rw [CategoryTheory.Functor.map_comp]
  apply congrArg (ofComposableArrows G a.len)
  exact (nerve (G.groupoidPoints (composable G c.len))).map_comp_apply
    (SimplexCategory.rev.map g).op (SimplexCategory.rev.map f).op _

set_option backward.isDefEq.respectTransparency false in
/-- A simplex operator copies a projection when its two endpoints remain adjacent. -/
theorem simplexMap_projection_eq {S : Scheme.{u}} (G : GroupoidScheme S) {m n : ℕ}
    (f : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (i : Fin (m + 1)) (k : Fin (n + 1))
    (h₀ : (SimplexCategory.rev.map f).toOrderHom i.rev.castSucc = k.rev.castSucc)
    (h₁ : (SimplexCategory.rev.map f).toOrderHom i.rev.succ = k.rev.succ) :
    simplexMap G f ≫ composableπ G (m + 1) i = composableπ G (n + 1) k := by
  unfold simplexMap
  rw [ofComposableArrows_projection]
  let F := toComposableArrows G (n + 1) (𝟙 (composable G (n + 1)))
  let d (a b : Fin (n + 2)) (h : a ≤ b) := (F.map (homOfLE h)).arrow
  change d ((SimplexCategory.rev.map f).toOrderHom i.rev.castSucc)
    ((SimplexCategory.rev.map f).toOrderHom i.rev.succ) _ = _
  calc
    _ = d k.rev.castSucc k.rev.succ (Fin.castSucc_le_succ k.rev) := by
      congr 1
    _ = _ := by
      simpa only [Category.id_comp] using toComposableArrows_projection G n (𝟙 _) k

set_option backward.isDefEq.respectTransparency false in
/-- A simplex operator composes adjacent factors when its endpoints span two arrows. -/
theorem simplexMap_projection_comp {S : Scheme.{u}} (G : GroupoidScheme S) {m n : ℕ}
    (f : ⦋m + 1⦌ ⟶ ⦋n + 1⦌) (i : Fin (m + 1)) (k : Fin n)
    (h₀ : (SimplexCategory.rev.map f).toOrderHom i.rev.castSucc = k.succ.rev.castSucc)
    (h₁ : (SimplexCategory.rev.map f).toOrderHom i.rev.succ = k.castSucc.rev.succ) :
    simplexMap G f ≫ composableπ G (m + 1) i =
      G.compose (composableπ G (n + 1) k.castSucc) (composableπ G (n + 1) k.succ)
        (composableπ_adjacent G n k) := by
  unfold simplexMap
  rw [ofComposableArrows_projection]
  let F := toComposableArrows G (n + 1) (𝟙 (composable G (n + 1)))
  let d (a b : Fin (n + 2)) (h : a ≤ b) := (F.map (homOfLE h)).arrow
  change d ((SimplexCategory.rev.map f).toOrderHom i.rev.castSucc)
    ((SimplexCategory.rev.map f).toOrderHom i.rev.succ) _ = _
  have hd : d ((SimplexCategory.rev.map f).toOrderHom i.rev.castSucc)
      ((SimplexCategory.rev.map f).toOrderHom i.rev.succ)
        ((SimplexCategory.rev.map f).toOrderHom.monotone (Fin.castSucc_le_succ i.rev)) =
      d k.rev.castSucc.castSucc k.rev.succ.succ
        (le_trans (Fin.castSucc_le_succ k.rev.castSucc) (Fin.castSucc_le_succ k.rev.succ)) := by
    congr 1
    · simpa only [Fin.rev_succ] using h₀
    · simpa only [Fin.rev_castSucc] using h₁
  rw [hd]
  change (F.map (homOfLE (show k.rev.castSucc.castSucc ≤ k.rev.succ.succ from
    le_trans (Fin.castSucc_le_succ k.rev.castSucc) (Fin.castSucc_le_succ k.rev.succ)))).arrow = _
  have hc := congrArg
    (fun q : F.obj k.rev.castSucc.castSucc ⟶ F.obj k.rev.succ.succ => q.arrow)
    (F.map_comp (homOfLE (Fin.castSucc_le_succ k.rev.castSucc))
      (homOfLE (Fin.castSucc_le_succ k.rev.succ)))
  apply hc.trans
  let dSucc (j : Fin (n + 1)) := (F.map (homOfLE (Fin.castSucc_le_succ j))).arrow
  have hl : dSucc k.rev.castSucc = composableπ G (n + 1) k.succ := by
    exact (congrArg dSucc (Fin.rev_succ k)).symm.trans
      ((toComposableArrows_projection G n (𝟙 _) k.succ).trans (Category.id_comp _))
  have hr : dSucc k.rev.succ = composableπ G (n + 1) k.castSucc := by
    exact (congrArg dSucc (Fin.rev_castSucc k)).symm.trans
      ((toComposableArrows_projection G n (𝟙 _) k.castSucc).trans (Category.id_comp _))
  change G.compose (dSucc k.rev.succ) (dSucc k.rev.castSucc) _ = _
  simp only [hl, hr]

/-- The 2-truncated simplicial object over `S` with terms `U`, `R`, and `R ×_{s,U,t} R`. -/
def truncatedNerve {S : Scheme.{u}} (G : GroupoidScheme S) :
    SimplicialObject.Truncated (Over S) 2 where
  obj n := composable G n.unop.obj.len
  map f := simplexMap G f.unop.hom
  map_id n := simplexMap_id G n.unop.obj
  map_comp f g := simplexMap_comp G g.unop.hom f.unop.hom

/-- The simplicial object over the base obtained as the 2-coskeleton of the truncated nerve. -/
def simplicialOver {S : Scheme.{u}} (G : GroupoidScheme S) : SimplicialObject (Over S) :=
  (SimplicialObject.Truncated.cosk 2).obj (truncatedNerve G)

/-- The underlying simplicial scheme of the groupoid nerve over its base. -/
def simplicialScheme {S : Scheme.{u}} (G : GroupoidScheme S) : SimplicialObject Scheme.{u} :=
  simplicialOver G ⋙ Over.forget S

/-- Identity-at-target degeneracy `(e ∘ t, 1) : R ⟶ R ×_{s,U,t} R`. -/
def degeneracy_one_zero {S : Scheme.{u}} (G : GroupoidScheme S) : G.R ⟶ pullback G.s G.t :=
  pullback.lift (G.t ≫ G.e) (𝟙 G.R) (by simp [Category.assoc, G.identity_source])

/-- Identity-at-source degeneracy `(1, e ∘ s) : R ⟶ R ×_{s,U,t} R`. -/
def degeneracy_one_one {S : Scheme.{u}} (G : GroupoidScheme S) : G.R ⟶ pullback G.s G.t :=
  pullback.lift (𝟙 G.R) (G.s ≫ G.e) (by simp [Category.assoc, G.identity_target])

set_option backward.isDefEq.respectTransparency false in
/-- The first degree-one degeneracy inserts the identity at the target. -/
theorem simplexMap_degeneracy_one_zero {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplexMap G (SimplexCategory.σ (0 : Fin 2)) = degeneracy_one_zero G := by
  let F : ComposableArrows (G.groupoidPoints G.R) 2 := (nerve (G.groupoidPoints G.R)).map
    (op (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 2))))
    (toComposableArrows G 1 (𝟙 G.R))
  apply pullback.hom_ext
  · have h : simplexMap G (SimplexCategory.σ (0 : Fin 2)) ≫ pullback.fst G.s G.t =
        (F.map' 1 2).arrow := pullback.lift_fst _ _ _
    trans (F.map' 1 2).arrow
    · exact h
    · change ((𝟙 G.R) ≫ G.t) ≫ G.e = _
      exact (congrArg (fun q => q ≫ G.e) (Category.id_comp G.t)).trans (pullback.lift_fst _ _ _).symm
  · have h : simplexMap G (SimplexCategory.σ (0 : Fin 2)) ≫ pullback.snd G.s G.t =
        (F.map' 0 1).arrow := pullback.lift_snd _ _ _
    trans (F.map' 0 1).arrow
    · exact h
    · change 𝟙 G.R = _
      exact (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The second degree-one degeneracy inserts the identity at the source. -/
theorem simplexMap_degeneracy_one_one {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplexMap G (SimplexCategory.σ (1 : Fin 2)) = degeneracy_one_one G := by
  let F : ComposableArrows (G.groupoidPoints G.R) 2 := (nerve (G.groupoidPoints G.R)).map
    (op (SimplexCategory.rev.map (SimplexCategory.σ (1 : Fin 2))))
    (toComposableArrows G 1 (𝟙 G.R))
  apply pullback.hom_ext
  · have h : simplexMap G (SimplexCategory.σ (1 : Fin 2)) ≫ pullback.fst G.s G.t =
        (F.map' 1 2).arrow := pullback.lift_fst _ _ _
    trans (F.map' 1 2).arrow
    · exact h
    · change 𝟙 G.R = _
      exact (pullback.lift_fst _ _ _).symm
  · have h : simplexMap G (SimplexCategory.σ (1 : Fin 2)) ≫ pullback.snd G.s G.t =
        (F.map' 0 1).arrow := pullback.lift_snd _ _ _
    trans (F.map' 0 1).arrow
    · exact h
    · change ((𝟙 G.R) ≫ G.s) ≫ G.e = _
      exact (congrArg (fun q => q ≫ G.e) (Category.id_comp G.s)).trans (pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The middle degree-two face is composition. -/
theorem simplexMap_face_two_one {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplexMap G (SimplexCategory.δ (1 : Fin 3)) = G.c := by
  let F := toComposableArrows G 2 (𝟙 (composable G 2))
  have h0 : (F.map' 1 2).arrow = pullback.fst G.s G.t := by
    have h := toComposableArrows_projection G 1 (𝟙 (composable G 2)) 0
    change (F.map' 1 2).arrow = (𝟙 (composable G 2)) ≫ pullback.fst G.s G.t at h
    exact h.trans (Category.id_comp _)
  have h1 : (F.map' 0 1).arrow = pullback.snd G.s G.t := by
    have h := toComposableArrows_projection G 1 (𝟙 (composable G 2)) 1
    change (F.map' 0 1).arrow = (𝟙 (composable G 2)) ≫ (pullback.snd G.s G.t ≫ 𝟙 G.R) at h
    simpa only [Category.id_comp, Category.comp_id] using h
  change (F.map' 0 2).arrow = G.c
  rw [F.map'_comp 0 1 2, groupoidPoints_comp_arrow]
  simp only [h0, h1]
  unfold compose
  rw [pullback.lift_fst_snd]
  exact Category.id_comp _

/-- The canonical isomorphism between a low-degree value of the 2-coskeleton and the original
truncated term. -/
def degreewiseCounitIso {S : Scheme.{u}} (G : GroupoidScheme S) {k : ℕ} (hk : k ≤ 2) :
    ((SimplicialObject.Truncated.cosk 2).obj (truncatedNerve G)).obj (op ⦋k⦌) ≅
      (truncatedNerve G).obj (op ⦋k, hk⦌₂) :=
  (SimplicialObject.Truncated.coskeleton.degree.isoLimit (truncatedNerve G) ⦋k⦌).trans
    (SimplicialObject.Truncated.coskeleton.degree.inRange.iso (truncatedNerve G) hk)

set_option backward.isDefEq.respectTransparency false in
/-- The low-degree limit coordinate is the right Kan extension counit. -/
theorem degreewiseCounitIso_hom {S : Scheme.{u}} (G : GroupoidScheme S)
    {k : ℕ} (hk : k ≤ 2) :
    (degreewiseCounitIso G hk).hom =
      ((SimplexCategory.Truncated.inclusion 2).op.rightKanExtensionCounit
        (truncatedNerve G)).app (op ⦋k, hk⦌₂) := by
  change (Functor.RightKanExtension.objIsoLimit (SimplexCategory.Truncated.inclusion 2).op
    (truncatedNerve G) (op ⦋k⦌)).hom ≫
    limit.π (SimplicialObject.Truncated.coskeleton.degree.diagram (truncatedNerve G) ⦋k⦌)
      (StructuredArrow.mk (Y := op ⦋k, hk⦌₂) (𝟙 (op ⦋k⦌))) = _
  rw [Functor.RightKanExtension.objIsoLimit.hom_π]
  exact (congrArg
    (fun q => q ≫ ((SimplexCategory.Truncated.inclusion 2).op.rightKanExtensionCounit
      (truncatedNerve G)).app (op ⦋k, hk⦌₂))
    (((SimplexCategory.Truncated.inclusion 2).op.rightKanExtension
      (truncatedNerve G)).map_id (op ⦋k⦌))).trans (Category.id_comp _)
set_option backward.isDefEq.respectTransparency false in
/-- Low-degree coordinates intertwine coskeleton maps with the truncated nerve. -/
theorem degreewiseCounitIso_map {S : Scheme.{u}} (G : GroupoidScheme S)
    {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (degreewiseCounitIso G hn).inv ≫ (simplicialOver G).map f.op ≫
      (degreewiseCounitIso G hm).hom = simplexMap G f := by
  let φ : op ⦋n, hn⦌₂ ⟶ op ⦋m, hm⦌₂ :=
    (SimplexCategory.Truncated.Hom.tr f hm hn).op
  have h := ((SimplexCategory.Truncated.inclusion 2).op.rightKanExtensionCounit
    (truncatedNerve G)).naturality φ
  change (simplicialOver G).map f.op ≫ _ = _ ≫ simplexMap G f at h
  rw [← degreewiseCounitIso_hom G hm, ← degreewiseCounitIso_hom G hn] at h
  rw [h, Iso.inv_hom_id_assoc]

namespace degreeZero

/-- Degree `0` of the associated simplicial scheme is the object scheme `U`. -/
def iso {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplicialScheme G _⦋0⦌ ≅ G.U.left :=
  (Over.forget S).mapIso (degreewiseCounitIso G (Nat.zero_le 2))

end degreeZero

namespace degreeOne

/-- Degree `1` of the associated simplicial scheme is the arrow scheme `R`. -/
def iso {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplicialScheme G _⦋1⦌ ≅ G.R.left :=
  (Over.forget S).mapIso (degreewiseCounitIso G (by decide : 1 ≤ 2))

end degreeOne

namespace degreeTwo

/-- Degree `2` of the associated simplicial scheme is the fibre product `R ×_{s,U,t} R`. -/
def iso {S : Scheme.{u}} (G : GroupoidScheme S) :
    simplicialScheme G _⦋2⦌ ≅ (pullback G.s G.t).left :=
  (Over.forget S).mapIso (degreewiseCounitIso G (le_rfl : 2 ≤ 2))

end degreeTwo

/-- The matching-diagram value of a structured arrow, as a map out of the n-fold fibre product. -/
def composableMatchingMap {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ)
    (g : SimplicialObject.Truncated.coskeleton.degree.Index 2 ⦋n⦌) :
    composable G n ⟶ (truncatedNerve G).obj g.right :=
  simplexMap G g.hom.unop

/-- The matching cone presenting the n-fold fibre product as a cone over the 2-coskeleton
diagram at `⦋n⦌`. -/
def composableMatchingCone {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    Cone (SimplicialObject.Truncated.coskeleton.degree.diagram (truncatedNerve G) ⦋n⦌) where
  pt := composable G n
  π :=
    { app := fun g => composableMatchingMap G n g
      naturality := by
        intro a b f
        change 𝟙 _ ≫ simplexMap G b.hom.unop =
          simplexMap G a.hom.unop ≫ simplexMap G f.right.unop.hom
        rw [Category.id_comp, ← simplexMap_comp]
        congr 1
        exact (congrArg Quiver.Hom.unop (StructuredArrow.w f)).symm }

/-- Comparison in `Over S` from the explicit n-fold fibre product to the 2-coskeleton. -/
def composableComparisonOver {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    composable G n ⟶
      ((SimplicialObject.Truncated.cosk 2).obj (truncatedNerve G)).obj (op ⦋n⦌) :=
  limit.lift _ (composableMatchingCone G n) ≫
    (SimplicialObject.Truncated.coskeleton.degree.isoLimit (truncatedNerve G) ⦋n⦌).inv

/-- Canonical comparison from the n-fold fibre product of `R` over `(s, t)` to degree `n` of the
associated simplicial scheme. -/
def composableComparison {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    (composable G n).left ⟶ simplicialScheme G _⦋n⦌ :=
  (composableComparisonOver G n).left

/-- The comparison identifying `X_n` with the n-fold fibre product is an isomorphism. -/
theorem composableComparison_isIso {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    IsIso (composableComparison G n) := sorry

/-- Face operators on n-fold fibre products with later-first factor numbering. -/
def composable.face {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin (n + 2)) :
    composable G (n + 1) ⟶ composable G n :=
  simplexMap G (SimplexCategory.δ i)

/-- Degeneracy operators on n-fold fibre products. -/
def composable.degeneracy {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin (n + 1)) :
    composable G n ⟶ composable G (n + 1) :=
  simplexMap G (SimplexCategory.σ i)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit comparison commutes with every simplex operator over the base. -/
theorem composableComparisonOver_naturality {S : Scheme.{u}} (G : GroupoidScheme S)
    {a b : SimplexCategory} (f : a ⟶ b) :
    simplexMap G f ≫ composableComparisonOver G a.len =
      composableComparisonOver G b.len ≫ (simplicialOver G).map f.op := by
  apply (cancel_mono
    (SimplicialObject.Truncated.coskeleton.degree.isoLimit (truncatedNerve G) a).hom).1
  apply limit.hom_ext
  intro g
  dsimp only [composableComparisonOver]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  calc
    _ = limit.lift _ (composableMatchingCone G b.len) ≫
        limit.π _ ((StructuredArrow.map f.op).obj g) := by
      exact (simplexMap_comp G g.hom.unop f).symm.trans
        (limit.lift_π (composableMatchingCone G b.len)
          ((StructuredArrow.map f.op).obj g)).symm
    _ = _ := (congrArg
      (fun q => limit.lift _ (composableMatchingCone G b.len) ≫ q)
      (Functor.RightKanExtension.objIsoLimit.map_π
        (SimplexCategory.Truncated.inclusion 2).op (truncatedNerve G) f.op g)).symm

/-- Face operators on n-fold fibre products are compatible with the comparison to the associated
simplicial scheme. -/
theorem composableComparison_face {S : Scheme.{u}} (G : GroupoidScheme S)
    (n : ℕ) (i : Fin (n + 2)) :
    (composable.face G n i).left ≫ composableComparison G n =
      composableComparison G (n + 1) ≫ (simplicialScheme G).δ i := by
  exact congrArg (fun f => f.left)
    (composableComparisonOver_naturality G (SimplexCategory.δ i))

/-- The associated simplicial scheme is 2-coskeletal, i.e. `X = cosk₂ sk₂ X`. -/
theorem simplicialScheme_isCoskeletal {S : Scheme.{u}} (G : GroupoidScheme S) :
    (simplicialScheme G).IsCoskeletal 2 := by
  let e := CategoryTheory.SimplicialObject.Truncated.coskeleton.comp.iso
    (Over.forget S) 2
  apply CategoryTheory.SimplicialObject.IsCoskeletal.ofIso.explicit
    (X := (SimplicialObject.Truncated.cosk 2).obj (truncatedNerve G ⋙ Over.forget S))
  · infer_instance
  · exact (e.app (truncatedNerve G)).symm

/-- The object scheme is the 0-fold fibre product. -/
theorem composable_zero {S : Scheme.{u}} (G : GroupoidScheme S) : composable G 0 = G.U := rfl

/-- The arrow scheme is the 1-fold fibre product. -/
theorem composable_one {S : Scheme.{u}} (G : GroupoidScheme S) : composable G 1 = G.R := rfl

/-- The 2-fold fibre product is `pullback s t`. -/
theorem composable_two {S : Scheme.{u}} (G : GroupoidScheme S) :
    composable G 2 = pullback G.s G.t := by
  simp [composable, composableWithπ]

/-- After the degree `0`/`1` identifications, the degeneracy `σ 0` is the identity-arrow map `e`. -/
theorem degeneracy_zero_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeZero.iso G).inv ≫ (simplicialScheme G).σ 0 ≫ (degreeOne.iso G).hom = G.e.left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (by decide : 1 ≤ 2) (Nat.zero_le 2) (SimplexCategory.σ (0 : Fin 1))).trans
      (Category.id_comp G.e))

/-- After the degree `1`/`0` identifications, the face `δ 0` is the source map `s`. -/
theorem face_one_zero_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeOne.iso G).inv ≫ (simplicialScheme G).δ 0 ≫ (degreeZero.iso G).hom = G.s.left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (Nat.zero_le 2) (by decide : 1 ≤ 2) (SimplexCategory.δ (0 : Fin 2))).trans
      (Category.id_comp G.s))

/-- After the degree `1`/`0` identifications, the face `δ 1` is the target map `t`. -/
theorem face_one_one_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeOne.iso G).inv ≫ (simplicialScheme G).δ 1 ≫ (degreeZero.iso G).hom = G.t.left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (Nat.zero_le 2) (by decide : 1 ≤ 2) (SimplexCategory.δ (1 : Fin 2))).trans
      (Category.id_comp G.t))

/-- After the degree `1`/`2` identifications, the degeneracy `σ 0` is `(e ∘ t, 1)`. -/
theorem degeneracy_one_zero_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeOne.iso G).inv ≫ (simplicialScheme G).σ 0 ≫ (degreeTwo.iso G).hom =
      (degeneracy_one_zero G).left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (le_rfl : 2 ≤ 2) (by decide : 1 ≤ 2) (SimplexCategory.σ (0 : Fin 2))).trans
      (simplexMap_degeneracy_one_zero G))

/-- After the degree `1`/`2` identifications, the degeneracy `σ 1` is `(1, e ∘ s)`. -/
theorem degeneracy_one_one_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeOne.iso G).inv ≫ (simplicialScheme G).σ 1 ≫ (degreeTwo.iso G).hom =
      (degeneracy_one_one G).left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (le_rfl : 2 ≤ 2) (by decide : 1 ≤ 2) (SimplexCategory.σ (1 : Fin 2))).trans
      (simplexMap_degeneracy_one_one G))

/-- After the degree `2`/`1` identifications, the face `δ 0` is the earlier-arrow projection
`pullback.snd`. -/
theorem face_two_zero_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeTwo.iso G).inv ≫ (simplicialScheme G).δ 0 ≫ (degreeOne.iso G).hom =
      (pullback.snd G.s G.t).left := by
  have hraw : simplexMap G (SimplexCategory.δ (0 : Fin 3)) = pullback.snd G.s G.t := by
    have h := simplexMap_projection_eq G (SimplexCategory.δ (0 : Fin 3))
      (0 : Fin 1) (1 : Fin 2) rfl rfl
    change simplexMap G (SimplexCategory.δ (0 : Fin 3)) ≫ 𝟙 G.R =
      pullback.snd G.s G.t ≫ 𝟙 G.R at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (by decide : 1 ≤ 2) (le_rfl : 2 ≤ 2)
      (SimplexCategory.δ (0 : Fin 3))).trans hraw)

/-- After the degree `2`/`1` identifications, the face `δ 1` is the composition map `c`. -/
theorem face_two_one_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeTwo.iso G).inv ≫ (simplicialScheme G).δ 1 ≫ (degreeOne.iso G).hom = G.c.left := by
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (by decide : 1 ≤ 2) (le_rfl : 2 ≤ 2) (SimplexCategory.δ (1 : Fin 3))).trans
      (simplexMap_face_two_one G))

/-- After the degree `2`/`1` identifications, the face `δ 2` is the later-arrow projection
`pullback.fst`. -/
theorem face_two_two_afterIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    (degreeTwo.iso G).inv ≫ (simplicialScheme G).δ 2 ≫ (degreeOne.iso G).hom =
      (pullback.fst G.s G.t).left := by
  have hraw : simplexMap G (SimplexCategory.δ (2 : Fin 3)) = pullback.fst G.s G.t := by
    have h := simplexMap_projection_eq G (SimplexCategory.δ (2 : Fin 3))
      (0 : Fin 1) (0 : Fin 2) rfl rfl
    change simplexMap G (SimplexCategory.δ (2 : Fin 3)) ≫ 𝟙 G.R =
      pullback.fst G.s G.t at h
    exact (Category.comp_id _).symm.trans h
  exact congrArg (fun f => f.left)
    ((degreewiseCounitIso_map G (by decide : 1 ≤ 2) (le_rfl : 2 ≤ 2)
      (SimplexCategory.δ (2 : Fin 3))).trans hraw)

set_option backward.isDefEq.respectTransparency false in
/-- The zeroth face drops the later-most factor. -/
theorem face_zero_π {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin n) :
    composable.face G n 0 ≫ composableπ G n i = composableπ G (n + 1) i.succ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      apply simplexMap_projection_eq G (SimplexCategory.δ 0) i i.succ
      · simp only [SimplexCategory.rev_map_δ, Fin.rev_zero]
        change (Fin.last (n + 2)).succAbove i.rev.castSucc = i.succ.rev.castSucc
        rw [Fin.succAbove_last, Fin.rev_succ] <;> exact Fin.ext rfl
      · simp only [SimplexCategory.rev_map_δ, Fin.rev_zero]
        change (Fin.last (n + 2)).succAbove i.rev.succ = i.succ.rev.succ
        rw [Fin.succAbove_last, Fin.rev_succ] <;> exact Fin.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- The last face drops the earlier-most factor. -/
theorem face_last_π {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin n) :
    composable.face G n (Fin.last (n + 1)) ≫ composableπ G n i =
      composableπ G (n + 1) i.castSucc := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      apply simplexMap_projection_eq G (SimplexCategory.δ (Fin.last (n + 2))) i i.castSucc
      · simp only [SimplexCategory.rev_map_δ, Fin.rev_last]
        change (0 : Fin (n + 3)).succAbove i.rev.castSucc = i.castSucc.rev.castSucc
        rw [Fin.succAbove_zero, Fin.rev_castSucc] <;> exact Fin.ext rfl
      · simp only [SimplexCategory.rev_map_δ, Fin.rev_last]
        change (0 : Fin (n + 3)).succAbove i.rev.succ = i.castSucc.rev.succ
        rw [Fin.succAbove_zero, Fin.rev_castSucc] <;> exact Fin.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- An interior face copies factors before the composed slot. -/
theorem face_interior_π_lt {S : Scheme.{u}} (G : GroupoidScheme S)
    (n : ℕ) (j : Fin (n + 2)) (k : Fin n)
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n + 1) (hk : (k : ℕ) < (j : ℕ) - 1) :
    composable.face G n j ≫ composableπ G n k =
      composableπ G (n + 1) k.castSucc := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
      apply simplexMap_projection_eq G (SimplexCategory.δ j) k k.castSucc
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.castSucc = k.castSucc.rev.castSucc
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change (j.rev : ℕ) ≤ (k.rev.castSucc.castSucc : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_castSucc] <;> exact Fin.ext rfl
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.succ = k.castSucc.rev.succ
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change (j.rev : ℕ) ≤ (k.rev.succ.castSucc : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_castSucc] <;> exact Fin.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- An interior face composes the two adjacent factors through `G.compose`. -/
theorem face_interior_π_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    (n : ℕ) (j : Fin (n + 2)) (k : Fin n)
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n + 1) (hk : (k : ℕ) = (j : ℕ) - 1) :
    composable.face G n j ≫ composableπ G n k =
      G.compose (composableπ G (n + 1) k.castSucc) (composableπ G (n + 1) k.succ)
        (composableπ_adjacent G n k) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
      apply simplexMap_projection_comp G (SimplexCategory.δ j) k k
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.castSucc = k.succ.rev.castSucc
        rw [Fin.succAbove_of_castSucc_lt _ _ (by
          change (k.rev.castSucc.castSucc : ℕ) < (j.rev : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_succ] <;> exact Fin.ext rfl
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.succ = k.castSucc.rev.succ
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change (j.rev : ℕ) ≤ (k.rev.succ.castSucc : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_castSucc] <;> exact Fin.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- An interior face copies factors after the composed slot, shifting the later-first index. -/
theorem face_interior_π_gt {S : Scheme.{u}} (G : GroupoidScheme S)
    (n : ℕ) (j : Fin (n + 2)) (k : Fin n)
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n + 1) (hk : (j : ℕ) - 1 < (k : ℕ)) :
    composable.face G n j ≫ composableπ G n k =
      composableπ G (n + 1) k.succ := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
      apply simplexMap_projection_eq G (SimplexCategory.δ j) k k.succ
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.castSucc = k.succ.rev.castSucc
        rw [Fin.succAbove_of_castSucc_lt _ _ (by
          change (k.rev.castSucc.castSucc : ℕ) < (j.rev : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_succ] <;> exact Fin.ext rfl
      · simp only [SimplexCategory.rev_map_δ]
        change j.rev.succAbove k.rev.succ = k.succ.rev.succ
        rw [Fin.succAbove_of_castSucc_lt _ _ (by
          change (k.rev.succ.castSucc : ℕ) < (j.rev : ℕ)
          dsimp [Fin.rev]
          omega), Fin.rev_succ] <;> exact Fin.ext rfl

end AlgebraicGeometry.GroupoidScheme
