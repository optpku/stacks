module

public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.KanFibration
public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.Surjective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
@stack 08NZ

# Kan fibrations from simplicial groups

Underlying simplicial sets of simplicial groups are Kan complexes, and epimorphisms of simplicial
groups induce Kan fibrations. Concrete surjectivity statements are exported as companion bridges.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite
open scoped SSet.modelCategoryQuillen

universe u

namespace CategoryTheory.SimplicialObject.Grp

namespace underlying

private theorem face_face (X : SimplicialObject GrpCat.{u}) {n : ℕ}
    (i j : Fin (n + 3)) (h : i < j) (z : X _⦋n + 2⦌) :
    X.δ ⟨i.val, by omega⟩ (X.δ j z) =
      X.δ ⟨j.val - 1, by omega⟩ (X.δ i z) := by
  let a : Fin (n + 2) := ⟨i.val, by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  have hp : j.pred (Fin.ne_zero_of_lt h) =
      (⟨j.val - 1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
  have hh := ConcreteCategory.congr_hom
    (X.δ_comp_δ' (i := a) (j := j) (by simpa only [ha] using h)) z
  simpa only [GrpCat.comp_apply, ha, hp] using hh

private theorem face_degeneracy_lt (X : SimplicialObject GrpCat.{u}) {n : ℕ}
    (i : Fin (n + 3)) (r : Fin (n + 2)) (h : i.val < r.val)
    (z : X _⦋n + 1⦌) :
    X.δ i (X.σ r z) =
      X.σ ⟨r.val - 1, by omega⟩ (X.δ ⟨i.val, by omega⟩ z) := by
  let a : Fin (n + 2) := ⟨i.val, by omega⟩
  let b : Fin (n + 1) := ⟨r.val - 1, by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  have hb : b.succ = r := Fin.ext (by dsimp [b]; omega)
  have hh := ConcreteCategory.congr_hom
    (X.δ_comp_σ_of_le (i := a) (j := b) (by change i.val ≤ r.val - 1; omega)) z
  simpa only [GrpCat.comp_apply, ha, hb] using hh

private theorem face_degeneracy_gt (X : SimplicialObject GrpCat.{u}) {n : ℕ}
    (i : Fin (n + 3)) (r : Fin (n + 2)) (h : r.val + 1 < i.val)
    (z : X _⦋n + 1⦌) :
    X.δ i (X.σ r z) =
      X.σ ⟨r.val, by omega⟩ (X.δ ⟨i.val - 1, by omega⟩ z) := by
  let a : Fin (n + 2) := ⟨i.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨r.val, by omega⟩
  have ha : a.succ = i := Fin.ext (by dsimp [a]; omega)
  have hb : b.castSucc = r := Fin.ext rfl
  have hh := ConcreteCategory.congr_hom
    (X.δ_comp_σ_of_gt (i := a) (j := b) (by change r.val < i.val - 1; omega)) z
  simpa only [GrpCat.comp_apply, ha, hb] using hh

private theorem map_correction {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y)
    {n : ℕ} (j : Fin (n + 2)) (r : Fin (n + 1))
    (x : X _⦋n⦌) (y : Y _⦋n + 1⦌) (z : X _⦋n + 1⦌)
    (hx : f.app _ x = Y.δ j y) (hz : f.app _ z = y) :
    f.app _ (z * X.σ r ((X.δ j z)⁻¹ * x)) = y := by
  have hd := ConcreteCategory.congr_hom (δ_naturality f j) z
  change f.app _ (X.δ j z) = Y.δ j (f.app _ z) at hd
  have hv : f.app _ ((X.δ j z)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, hd, hz, hx, inv_mul_cancel]
  have hs := ConcreteCategory.congr_hom (σ_naturality f r) ((X.δ j z)⁻¹ * x)
  change f.app _ (X.σ r _) = Y.σ r (f.app _ _) at hs
  rw [map_mul, hs, hv, map_one, mul_one, hz]

/-- Moore's two successive face corrections, with the image in the target kept fixed.
The correction factors are those of Stacks 08NZ; their images are trivial as in 08P0. -/
private theorem relative_horn_filler {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y)
    {n : ℕ} (k : Fin (n + 3)) (x : Fin (n + 3) → X _⦋n + 1⦌)
    (hc : ∀ (i j : Fin (n + 3)) (hij : i < j), i ≠ k → j ≠ k →
      X.δ (n := n) ⟨i.val, by omega⟩ (x j) =
        X.δ (n := n) ⟨j.val - 1, by omega⟩ (x i))
    (y : Y _⦋n + 2⦌)
    (hx : ∀ j, j ≠ k → f.app _ (x j) = Y.δ j y)
    (hsurj : Function.Surjective (f.app (op ⦋n + 2⦌))) :
    ∃ z : X _⦋n + 2⦌, f.app _ z = y ∧ ∀ j, j ≠ k → X.δ j z = x j := by
  have lower : ∀ r : ℕ, r ≤ k.val →
      ∃ z : X _⦋n + 2⦌, f.app _ z = y ∧ ∀ i : Fin (n + 3), i.val < r → X.δ i z = x i := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨z, hz⟩ := hsurj y
      exact ⟨z, hz, by intro i hi; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨z, hz, hfaces⟩ := ih (by omega)
      let j : Fin (n + 3) := ⟨r, by omega⟩
      let s : Fin (n + 2) := ⟨r, by omega⟩
      have hj : j ≠ k := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      let v := (X.δ j z)⁻¹ * x j
      refine ⟨z * X.σ s v, map_correction f j s (x j) y z (hx j hj) hz, ?_⟩
      intro i hi
      by_cases hir : i.val < r
      · have hij : i < j := hir
        have hik : i ≠ k := by intro h; have := congrArg Fin.val h; omega
        have hv : X.δ ⟨i.val, by omega⟩ v = 1 := by
          dsimp [v]
          rw [map_mul, map_inv, face_face X i j hij, hfaces i hir, hc i j hij hik hj,
            inv_mul_cancel]
        rw [map_mul, face_degeneracy_lt X i s hir, hv, map_one, mul_one, hfaces i hir]
      · have he : i = s.castSucc := Fin.ext (by dsimp [s]; omega)
        have hs := ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := s)) v
        change X.δ s.castSucc (X.σ s v) = v at hs
        rw [he, map_mul, hs]
        change X.δ j z * ((X.δ j z)⁻¹ * x j) = x j
        simp
  obtain ⟨z₀, hz₀, hlow⟩ := lower k.val le_rfl
  have upper : ∀ t : ℕ, t ≤ n + 2 - k.val →
      ∃ z : X _⦋n + 2⦌, f.app _ z = y ∧
        ∀ i : Fin (n + 3), i.val < k.val ∨ n + 2 - t < i.val → X.δ i z = x i := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨z₀, hz₀, ?_⟩
      intro i hi
      apply hlow i
      omega
    | succ t ih =>
      intro ht
      obtain ⟨z, hz, hfaces⟩ := ih (by omega)
      let j : Fin (n + 3) := ⟨n + 2 - t, by omega⟩
      let s : Fin (n + 2) := ⟨n + 2 - t - 1, by omega⟩
      have hj : j ≠ k := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      let v := (X.δ j z)⁻¹ * x j
      refine ⟨z * X.σ s v, map_correction f j s (x j) y z (hx j hj) hz, ?_⟩
      intro i hi
      by_cases hij : i = j
      · have he : s.succ = j := Fin.ext (by dsimp [s, j]; omega)
        have hs : X.δ j (X.σ s v) = v := by
          rw [← he]
          exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := s)) v
        rw [hij, map_mul, hs]
        simp [v]
      · have hiold : i.val < k.val ∨ n + 2 - t < i.val := by
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          dsimp [j] at hne
          omega
        have hik : i ≠ k := by
          intro h
          have := congrArg Fin.val h
          omega
        rw [map_mul]
        suffices hv : X.δ i (X.σ s v) = 1 by rw [hv, mul_one, hfaces i hiold]
        rcases hiold with hilow | hihigh
        · have hlt : i < j := by change i.val < n + 2 - t; omega
          have hv : X.δ ⟨i.val, by omega⟩ v = 1 := by
            dsimp [v]
            rw [map_mul, map_inv, face_face X i j hlt, hfaces i (Or.inl hilow),
              hc i j hlt hik hj, inv_mul_cancel]
          rw [face_degeneracy_lt X i s (by dsimp [s]; omega), hv, map_one]
        · have hlt : j < i := hihigh
          have hv : X.δ ⟨i.val - 1, by omega⟩ v = 1 := by
            dsimp [v]
            rw [map_mul, map_inv, ← face_face X j i hlt, hfaces i (Or.inr hihigh),
              ← hc j i hlt hj hik, inv_mul_cancel]
          rw [face_degeneracy_gt X i s (by dsimp [s]; omega), hv, map_one]
  obtain ⟨z, hz, hfaces⟩ := upper (n + 2 - k.val) le_rfl
  refine ⟨z, hz, ?_⟩
  intro i hik
  apply hfaces i
  have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem yoneda_face (X : SimplicialObject GrpCat.{u}) {n : ℕ} (j : Fin (n + 2))
    (a : (Δ[n + 1] : SSet) ⟶ (X ⋙ forget GrpCat)) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ a) = X.δ j (SSet.yonedaEquiv a) := by
  change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ a) =
    (X ⋙ forget GrpCat).map (SimplexCategory.δ j).op (SSet.yonedaEquiv a)
  exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) a).symm

set_option backward.isDefEq.respectTransparency false in
private theorem yoneda_comp_forget {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y)
    {n : ℕ} (a : (Δ[n] : SSet) ⟶ (X ⋙ forget GrpCat)) :
    SSet.yonedaEquiv (a ≫ Functor.whiskerRight f (forget GrpCat)) =
      f.app _ (SSet.yonedaEquiv a) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem relative_horn_morphisms {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y)
    (hsurj : ∀ m : SimplexCategoryᵒᵖ, Function.Surjective (f.app m))
    {n : ℕ} {k : Fin (n + 2)}
    (a : ∀ (j : Fin (n + 2)) (_ : j ≠ k), (Δ[n] : SSet) ⟶ (X ⋙ forget GrpCat))
    (ha : SSet.horn.IsCompatible a)
    (b : (Δ[n + 1] : SSet) ⟶ (Y ⋙ forget GrpCat))
    (hab : ∀ j hj, a j hj ≫ Functor.whiskerRight f (forget GrpCat) = SSet.stdSimplex.δ j ≫ b) :
    ∃ φ : (Δ[n + 1] : SSet) ⟶ (X ⋙ forget GrpCat),
      (∀ j hj, SSet.stdSimplex.δ j ≫ φ = a j hj) ∧
        φ ≫ Functor.whiskerRight f (forget GrpCat) = b := by
  classical
  let x : Fin (n + 2) → X _⦋n⦌ := fun j =>
    if hj : j ≠ k then SSet.yonedaEquiv (a j hj) else 1
  let y : Y _⦋n + 1⦌ := SSet.yonedaEquiv b
  have hx : ∀ j, j ≠ k → f.app _ (x j) = Y.δ j y := by
    intro j hj
    have h := congrArg SSet.yonedaEquiv (hab j hj)
    rw [yoneda_comp_forget f, yoneda_face Y] at h
    simpa only [x, dif_pos hj, y] using h
  obtain ⟨z, hz, hfaces⟩ : ∃ z : X _⦋n + 1⦌,
      f.app _ z = y ∧ ∀ j, j ≠ k → X.δ j z = x j := by
    cases n with
    | zero =>
      obtain ⟨z, hz⟩ := hsurj _ y
      let j : Fin 2 := ⟨1 - k.val, by omega⟩
      have hj : j ≠ k := by
        intro h
        have := congrArg Fin.val h
        dsimp [j] at this
        omega
      let v := (X.δ j z)⁻¹ * x j
      refine ⟨z * X.σ 0 v, map_correction f j 0 (x j) y z (hx j hj) hz, ?_⟩
      intro i hi
      have hij : i = j := by
        have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
        apply Fin.ext
        dsimp [j]
        omega
      subst i
      have he : X.δ j (X.σ 0 v) = v := by
        by_cases hj0 : j = 0
        · rw [hj0]
          have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
          simpa only [GrpCat.comp_apply, GrpCat.id_apply, h0] using
            ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (0 : Fin 1))) v
        · have hj1 : j = 1 := by
            have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            apply Fin.ext
            change j.val = 1
            omega
          rw [hj1]
          have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
          simpa only [GrpCat.comp_apply, GrpCat.id_apply, h1] using
            ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (0 : Fin 1))) v
      rw [map_mul, he]
      simp [v]
    | succ n =>
      apply relative_horn_filler f k x ?_ y hx (hsurj _)
      intro i j hij hik hjk
      have h := congrArg SSet.yonedaEquiv (ha i j hik hjk hij)
      rw [yoneda_face X, yoneda_face X] at h
      have hi : i.castPred (Fin.ne_last_of_lt hij) =
          (⟨i.val, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
      have hj : j.pred (Fin.ne_zero_of_lt hij) =
          (⟨j.val - 1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
      simpa only [x, dif_pos hik, dif_pos hjk, hi, hj] using h.symm
  refine ⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩
  · intro j hj
    apply SSet.yonedaEquiv.injective
    rw [yoneda_face X, Equiv.apply_symm_apply]
    simpa only [x, dif_pos hj] using hfaces j hj
  · apply SSet.yonedaEquiv.injective
    rw [yoneda_comp_forget f, Equiv.apply_symm_apply]
    exact hz

private theorem degreewise_surjective_fibration {X Y : SimplicialObject GrpCat.{u}}
    (f : X ⟶ Y) (hsurj : ∀ m : SimplexCategoryᵒᵖ, Function.Surjective (f.app m)) :
    Fibration (Functor.whiskerRight f (forget GrpCat)) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨φ, hφ, hφb⟩ := relative_horn_morphisms f hsurj
    (fun j hj => SSet.horn.ι k j hj ≫ a) (SSet.horn.IsCompatible.of_hom a) b
    (fun j hj => by
      simpa only [Category.assoc, SSet.horn.ι_ι_assoc] using
        congrArg (fun t => SSet.horn.ι k j hj ≫ t) sq.w)
  exact ⟨⟨{
    l := φ
    fac_left := SSet.horn.hom_ext' (by simpa using hφ)
    fac_right := hφb }⟩⟩

/-- 08NZ (Lemma 14.31.6): the underlying simplicial set of a simplicial group is a Kan complex. -/
@[stacks 08NZ "simplicial groups are Kan complexes"]
instance kanComplex (X : SimplicialObject GrpCat.{u}) :
    SSet.KanComplex (X ⋙ forget GrpCat) := by
  let T : SimplicialObject GrpCat.{u} :=
    (Functor.const SimplexCategoryᵒᵖ).obj (GrpCat.of PUnit)
  let p : X ⟶ T :=
    { app := fun _ => GrpCat.ofHom 1
      naturality := by intro i j g; ext x; rfl }
  have hsurj : ∀ m : SimplexCategoryᵒᵖ, Function.Surjective (p.app m) := by
    intro m y
    refine ⟨1, ?_⟩
    change PUnit.unit = y
    exact Subsingleton.elim _ _
  apply SSet.KanComplex.iff.2
  intro n k a ha
  let b : (Δ[n + 1] : SSet) ⟶ (T ⋙ forget GrpCat) :=
    { app := fun _ => ↾fun _ => PUnit.unit
      naturality := by intro i j g; rfl }
  obtain ⟨φ, hφ, _⟩ := relative_horn_morphisms p hsurj a ha b
    (by intro j hj; ext z x; rfl)
  exact ⟨φ, hφ⟩

/-- Degreewise surjectivity characterizes epimorphisms of simplicial groups. -/
@[stacks 08P0 "degreewise-surjective epimorphisms of simplicial groups"]
theorem epi_iff_surjective {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n) := by
  rw [NatTrans.epi_iff_epi_app']
  exact forall_congr' (fun n => GrpCat.epi_iff_surjective (f.app n))

/-- Epimorphisms of simplicial groups lie in the morphism property detected by underlying Kan
fibrations. -/
@[stacks 08P0 "epimorphisms of simplicial groups induce Kan fibrations"]
theorem epimorphisms_le_fibrations :
    MorphismProperty.epimorphisms (SimplicialObject GrpCat.{u}) ≤
      Underlying.fibrations (forget GrpCat) := by
  intro X Y f hf
  change (HomotopicalAlgebra.fibrations SSet) (Functor.whiskerRight f (forget GrpCat))
  exact (HomotopicalAlgebra.fibration_iff _).1
    (degreewise_surjective_fibration f ((epi_iff_surjective f).1 hf))

/-- 08P0 (Lemma 14.31.7), at the categorical owner layer: an epimorphism of simplicial groups
induces a Kan fibration of underlying simplicial sets. -/
@[stacks 08P0 "simplicial-group epimorphisms are underlying Kan fibrations"]
instance fibration {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y) [Epi f] :
    Fibration (Functor.whiskerRight f (forget GrpCat)) := by
  apply (Underlying.fibrations_iff (forget GrpCat) f).mp
  exact epimorphisms_le_fibrations f (by infer_instance)

namespace fibration

/-- 08P0 (Lemma 14.31.7), in concrete form: a degreewise-surjective simplicial-group morphism
induces a Kan fibration of underlying simplicial sets. -/
@[stacks 08P0 "degreewise-surjective simplicial-group Kan fibrations"]
theorem of_surjective {X Y : SimplicialObject GrpCat.{u}} (f : X ⟶ Y)
    (hsurjective : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n)) :
    Fibration (Functor.whiskerRight f (forget GrpCat)) := by
  letI : Epi f := (epi_iff_surjective f).2 hsurjective
  infer_instance

end fibration

end underlying

end CategoryTheory.SimplicialObject.Grp

namespace CategoryTheory.SimplicialObject.AddGrp

namespace underlying

/-- The underlying simplicial set of a simplicial additive group is a Kan complex. -/
@[stacks 08NZ "simplicial additive groups are Kan complexes"]
instance kanComplex (X : SimplicialObject AddGrpCat.{u}) :
    SSet.KanComplex (X ⋙ forget AddGrpCat) := by
  exact Grp.underlying.kanComplex (X ⋙ AddGrpCat.toGrp)

/-- Degreewise surjectivity characterizes epimorphisms of simplicial additive groups. -/
@[stacks 08P0 "degreewise-surjective epimorphisms of simplicial additive groups"]
theorem epi_iff_surjective {X Y : SimplicialObject AddGrpCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n) := by
  rw [NatTrans.epi_iff_epi_app']
  exact forall_congr' (fun n => AddGrpCat.epi_iff_surjective (f.app n))

/-- Epimorphisms of simplicial additive groups induce underlying Kan fibrations. -/
@[stacks 08P0 "epimorphisms of simplicial additive groups induce Kan fibrations"]
theorem epimorphisms_le_fibrations :
    MorphismProperty.epimorphisms (SimplicialObject AddGrpCat.{u}) ≤
      Underlying.fibrations (forget AddGrpCat) := by
  intro X Y f hf
  exact Grp.underlying.epimorphisms_le_fibrations (Functor.whiskerRight f AddGrpCat.toGrp)
    ((Grp.underlying.epi_iff_surjective _).2 ((epi_iff_surjective f).1 hf))

/-- An epimorphism of simplicial additive groups induces a Kan fibration of underlying
simplicial sets. -/
@[stacks 08P0 "simplicial-additive-group epimorphisms are underlying Kan fibrations"]
instance fibration {X Y : SimplicialObject AddGrpCat.{u}} (f : X ⟶ Y) [Epi f] :
    Fibration (Functor.whiskerRight f (forget AddGrpCat)) := by
  apply (Underlying.fibrations_iff (forget AddGrpCat) f).mp
  exact epimorphisms_le_fibrations f (by infer_instance)

namespace fibration

/-- A degreewise-surjective simplicial-additive-group morphism induces a Kan fibration. -/
@[stacks 08P0 "degreewise-surjective simplicial-additive-group Kan fibrations"]
theorem of_surjective {X Y : SimplicialObject AddGrpCat.{u}} (f : X ⟶ Y)
    (hsurjective : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n)) :
    Fibration (Functor.whiskerRight f (forget AddGrpCat)) := by
  letI : Epi f := (epi_iff_surjective f).2 hsurjective
  infer_instance

end fibration

end underlying

end CategoryTheory.SimplicialObject.AddGrp

namespace CategoryTheory.SimplicialObject.CommGrp

namespace underlying

/-- The underlying simplicial set of a simplicial commutative group is a Kan complex. -/
@[stacks 08NZ "simplicial commutative groups are Kan complexes"]
instance kanComplex (X : SimplicialObject CommGrpCat.{u}) :
    SSet.KanComplex (X ⋙ forget CommGrpCat) := by
  exact Grp.underlying.kanComplex (X ⋙ forget₂ CommGrpCat GrpCat)

/-- Degreewise surjectivity characterizes epimorphisms of simplicial commutative groups. -/
@[stacks 08P0 "degreewise-surjective epimorphisms of simplicial commutative groups"]
theorem epi_iff_surjective {X Y : SimplicialObject CommGrpCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n) := by
  letI : HasPushouts CommGrpCat.{u} :=
    Adjunction.hasColimitsOfShape_of_equivalence commGroupAddCommGroupEquivalence.functor
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' (fun n => CommGrpCat.epi_iff_surjective (f.app n))

/-- Epimorphisms of simplicial commutative groups induce underlying Kan fibrations. -/
@[stacks 08P0 "epimorphisms of simplicial commutative groups induce Kan fibrations"]
theorem epimorphisms_le_fibrations :
    MorphismProperty.epimorphisms (SimplicialObject CommGrpCat.{u}) ≤
      Underlying.fibrations (forget CommGrpCat) := by
  intro X Y f hf
  exact Grp.underlying.epimorphisms_le_fibrations
    (Functor.whiskerRight f (forget₂ CommGrpCat GrpCat))
    ((Grp.underlying.epi_iff_surjective _).2 ((epi_iff_surjective f).1 hf))

/-- An epimorphism of simplicial commutative groups induces a Kan fibration of underlying
simplicial sets. -/
@[stacks 08P0 "simplicial-commutative-group epimorphisms are underlying Kan fibrations"]
instance fibration {X Y : SimplicialObject CommGrpCat.{u}} (f : X ⟶ Y) [Epi f] :
    Fibration (Functor.whiskerRight f (forget CommGrpCat)) := by
  apply (Underlying.fibrations_iff (forget CommGrpCat) f).mp
  exact epimorphisms_le_fibrations f (by infer_instance)

namespace fibration

/-- A degreewise-surjective simplicial-commutative-group morphism induces a Kan fibration. -/
@[stacks 08P0 "degreewise-surjective simplicial-commutative-group Kan fibrations"]
theorem of_surjective {X Y : SimplicialObject CommGrpCat.{u}} (f : X ⟶ Y)
    (hsurjective : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n)) :
    Fibration (Functor.whiskerRight f (forget CommGrpCat)) := by
  letI : Epi f := (epi_iff_surjective f).2 hsurjective
  infer_instance

end fibration

end underlying

end CategoryTheory.SimplicialObject.CommGrp

namespace CategoryTheory.SimplicialObject.AddCommGrp

namespace underlying

/-- The underlying simplicial set of a simplicial abelian group is a Kan complex. -/
@[stacks 08NZ "simplicial abelian groups are Kan complexes"]
instance kanComplex (X : SimplicialObject AddCommGrpCat.{u}) :
    SSet.KanComplex (X ⋙ forget AddCommGrpCat) := by
  exact AddGrp.underlying.kanComplex (X ⋙ forget₂ AddCommGrpCat AddGrpCat)

/-- Degreewise surjectivity characterizes epimorphisms of simplicial abelian groups. -/
@[stacks 08P0 "degreewise-surjective epimorphisms of simplicial abelian groups"]
theorem epi_iff_surjective {X Y : SimplicialObject AddCommGrpCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n) := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' (fun n => AddCommGrpCat.epi_iff_surjective (f.app n))

/-- Epimorphisms of simplicial abelian groups lie in the morphism property detected by underlying
Kan fibrations. -/
@[stacks 08P0 "epimorphisms of simplicial abelian groups induce Kan fibrations"]
theorem epimorphisms_le_fibrations :
    MorphismProperty.epimorphisms (SimplicialObject AddCommGrpCat.{u}) ≤
      Underlying.fibrations (forget AddCommGrpCat) := by
  intro X Y f hf
  exact AddGrp.underlying.epimorphisms_le_fibrations
    (Functor.whiskerRight f (forget₂ AddCommGrpCat AddGrpCat))
    ((AddGrp.underlying.epi_iff_surjective _).2 ((epi_iff_surjective f).1 hf))

/-- An epimorphism of simplicial abelian groups induces a Kan fibration of underlying simplicial
sets. -/
@[stacks 08P0 "simplicial-abelian-group epimorphisms are underlying Kan fibrations"]
instance fibration {X Y : SimplicialObject AddCommGrpCat.{u}} (f : X ⟶ Y) [Epi f] :
    Fibration (Functor.whiskerRight f (forget AddCommGrpCat)) := by
  apply (Underlying.fibrations_iff (forget AddCommGrpCat) f).mp
  exact epimorphisms_le_fibrations f (by infer_instance)

namespace fibration

/-- The degreewise-surjective specialization for simplicial abelian groups. -/
@[stacks 08P0 "degreewise-surjective simplicial-abelian-group Kan fibrations"]
theorem of_surjective
    {X Y : SimplicialObject AddCommGrpCat.{u}} (f : X ⟶ Y)
    (hsurjective : ∀ n : SimplexCategoryᵒᵖ, Function.Surjective (f.app n)) :
    Fibration (Functor.whiskerRight f (forget AddCommGrpCat)) := by
  letI : Epi f := (epi_iff_surjective f).2 hsurjective
  infer_instance

end fibration

end underlying

end CategoryTheory.SimplicialObject.AddCommGrp
