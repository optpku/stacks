module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange

/-! # Self fibre powers and pairwise diagonals -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Recursive data for the `n`-fold fibre product of `f : U ⟶ X` over `X`, together with
its structure morphism to `X`. -/
noncomputable def selfFibrePowerData {U X : AlgebraicSpace S} (f : U ⟶ X) :
    ℕ → (W : AlgebraicSpace S) × (W ⟶ X)
  | 0 => ⟨X, 𝟙 X⟩
  | n + 1 =>
    ⟨pullback (selfFibrePowerData f n).2 f,
      pullback.fst (selfFibrePowerData f n).2 f ≫ (selfFibrePowerData f n).2⟩

/-- The `n`-fold fibre product of `f : U ⟶ X` over `X`. The `0`-fold product is `X`
and the successor is the binary pullback of the previous structure morphism along `f`. -/
noncomputable def selfFibrePower {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    AlgebraicSpace S :=
  (selfFibrePowerData f n).1

/-- The structure morphism of the `n`-fold fibre product of `f` over `X`. -/
noncomputable def selfFibrePowerToBase {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePower f n ⟶ X :=
  (selfFibrePowerData f n).2

/-- The `0`-fold fibre product of `f` is the base `X`. -/
theorem selfFibrePower_zero {U X : AlgebraicSpace S} (f : U ⟶ X) :
    selfFibrePower f 0 = X :=
  rfl

/-- The successor fibre product is the binary pullback of the previous structure morphism
along `f`. -/
theorem selfFibrePower_succ {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePower f (n + 1) = pullback (selfFibrePowerToBase f n) f :=
  rfl

/-- The structure morphism of the `0`-fold fibre product is the identity of `X`. -/
theorem selfFibrePowerToBase_zero {U X : AlgebraicSpace S} (f : U ⟶ X) :
    selfFibrePowerToBase f 0 = 𝟙 X :=
  rfl

/-- The structure morphism of a successor fibre product is `pullback.fst ≫` the previous
structure morphism. -/
theorem selfFibrePowerToBase_succ {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    selfFibrePowerToBase f (n + 1) =
      pullback.fst (selfFibrePowerToBase f n) f ≫ selfFibrePowerToBase f n :=
  rfl

/-- The `i`-th projection of the `n`-fold fibre product of `f` onto `U`. -/
noncomputable def selfFibrePowerπ {U X : AlgebraicSpace S} (f : U ⟶ X) :
    (n : ℕ) → Fin n → (selfFibrePower f n ⟶ U)
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    if h : i.val = n then
      pullback.snd (selfFibrePowerToBase f n) f
    else
      pullback.fst (selfFibrePowerToBase f n) f ≫
        selfFibrePowerπ f n ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h⟩

/-- Each projection of the `n`-fold fibre product lies over `X` via `f`. -/
theorem selfFibrePowerπ_comp_toBase {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ)
    (i : Fin n) : selfFibrePowerπ f n i ≫ f = selfFibrePowerToBase f n :=
  by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
        dsimp only [selfFibrePowerπ]
        split_ifs with h
        · exact (pullback.condition (f := selfFibrePowerToBase f n) (g := f)).symm
        · rw [Category.assoc, ih]
          rfl

/-- The universal map into a fibre power induced by morphisms with a common base map. -/
noncomputable def selfFibrePowerLiftData {U X W : AlgebraicSpace S} (f : U ⟶ X)
    (g : W ⟶ X) :
    (n : ℕ) → (πs : Fin n → (W ⟶ U)) → (∀ i, πs i ≫ f = g) →
      Σ' (l : W ⟶ selfFibrePower f n), l ≫ selfFibrePowerToBase f n = g
  | 0, _, _ => ⟨g, Category.comp_id g⟩
  | n + 1, πs, hπ =>
    let prev := selfFibrePowerLiftData f g n (fun i => πs i.castSucc)
      (fun i => hπ i.castSucc)
    let l := pullback.lift prev.1 (πs (Fin.last n))
      (prev.2.trans (hπ (Fin.last n)).symm)
    ⟨l, by
      change (l ≫ pullback.fst (selfFibrePowerToBase f n) f) ≫
        selfFibrePowerToBase f n = g
      rw [pullback.lift_fst]
      exact prev.2⟩

/-- The universal map into a fibre power induced by morphisms with a common base map. -/
noncomputable def selfFibrePowerLift {U X W : AlgebraicSpace S} (f : U ⟶ X) (g : W ⟶ X) :
    (n : ℕ) → (πs : Fin n → (W ⟶ U)) → (∀ i, πs i ≫ f = g) →
      (W ⟶ selfFibrePower f n)
  | n, πs, hπ => (selfFibrePowerLiftData f g n πs hπ).1

/-- The mediating morphism recovers the given projections. -/
theorem selfFibrePowerLift_π {U X W : AlgebraicSpace S} (f : U ⟶ X) (g : W ⟶ X) (n : ℕ)
    (πs : Fin n → (W ⟶ U)) (hπ : ∀ i, πs i ≫ f = g) (i : Fin n) :
    selfFibrePowerLift f g n πs hπ ≫ selfFibrePowerπ f n i = πs i :=
  by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
        dsimp only [selfFibrePowerπ]
        split_ifs with h
        · have hi : i = Fin.last n := Fin.ext h
          subst i
          exact pullback.lift_snd _ _ _
        · rw [← Category.assoc]
          change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
          rw [pullback.lift_fst]
          convert ih (fun k => πs k.castSucc) (fun k => hπ k.castSucc)
            ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h⟩ using 1
          · rfl
          · apply congrArg πs
            apply Fin.ext
            rfl

set_option backward.isDefEq.respectTransparency false in
/-- The universal map into a fibre power recovers the prescribed base map. -/
theorem selfFibrePowerLift_comp_toBase {U X W : AlgebraicSpace S} (f : U ⟶ X)
    (g : W ⟶ X) (n : ℕ) (πs : Fin n → (W ⟶ U)) (hπ : ∀ i, πs i ≫ f = g) :
    selfFibrePowerLift f g n πs hπ ≫ selfFibrePowerToBase f n = g :=
  by
    cases n with
    | zero => exact Category.comp_id g
    | succ n =>
        have h := congrArg (fun t => selfFibrePowerLift f g (n + 1) πs hπ ≫ t)
          (pullback.condition (f := selfFibrePowerToBase f n) (g := f))
        change _ = g
        calc
          _ = (selfFibrePowerLift f g (n + 1) πs hπ ≫
              pullback.snd (selfFibrePowerToBase f n) f) ≫ f := by
            simpa only [selfFibrePowerToBase_succ, Category.assoc] using h
          _ = g := by
            change (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ f = g
            rw [pullback.lift_snd, hπ]

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms into a fibre power are determined by their base map and projections. -/
theorem selfFibrePower_hom_ext {U X W : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ)
    {a b : W ⟶ selfFibrePower f n}
    (hbase : a ≫ selfFibrePowerToBase f n = b ≫ selfFibrePowerToBase f n)
    (hπ : ∀ i, a ≫ selfFibrePowerπ f n i = b ≫ selfFibrePowerπ f n i) : a = b := by
  induction n with
  | zero =>
      change a ≫ 𝟙 X = b ≫ 𝟙 X at hbase
      exact (Category.comp_id a).symm.trans (hbase.trans (Category.comp_id b))
  | succ n ih =>
      apply pullback.hom_ext (f := selfFibrePowerToBase f n) (g := f)
      · apply ih
        · simpa only [selfFibrePowerToBase_succ, Category.assoc] using hbase
        · intro i
          simpa only [selfFibrePowerπ, Fin.val_castSucc,
            dif_neg (Nat.ne_of_lt i.isLt), Category.assoc] using hπ i.castSucc
      · simpa only [selfFibrePowerπ, Fin.val_last, ↓reduceDIte] using hπ (Fin.last n)

/-- The permutation automorphism of the `n`-fold fibre product of `f` induced by
`σ : Equiv.Perm (Fin n)`, uniquely determined by permuting the projections. -/
noncomputable def selfFibrePowerPerm {U X : AlgebraicSpace S} (f : U ⟶ X) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (selfFibrePower f n) where
  toFun σ :=
    { hom := selfFibrePowerLift f (selfFibrePowerToBase f n) n
        (fun i => selfFibrePowerπ f n (σ.symm i))
        (fun i => selfFibrePowerπ_comp_toBase f n (σ.symm i))
      inv := selfFibrePowerLift f (selfFibrePowerToBase f n) n
        (fun i => selfFibrePowerπ f n (σ i))
        (fun i => selfFibrePowerπ_comp_toBase f n (σ i))
      hom_inv_id := by
        apply selfFibrePower_hom_ext f n
        · simp only [Category.assoc, selfFibrePowerLift_comp_toBase, Category.id_comp]
        · intro i
          simp only [Category.assoc, selfFibrePowerLift_π, Equiv.symm_apply_apply,
            Category.id_comp]
      inv_hom_id := by
        apply selfFibrePower_hom_ext f n
        · simp only [Category.assoc, selfFibrePowerLift_comp_toBase, Category.id_comp]
        · intro i
          simp only [Category.assoc, selfFibrePowerLift_π, Equiv.apply_symm_apply,
            Category.id_comp] }
  map_one' := by
    apply Aut.ext
    apply selfFibrePower_hom_ext f n
    · change selfFibrePowerLift f _ n _ _ ≫ selfFibrePowerToBase f n =
        (𝟙 _) ≫ selfFibrePowerToBase f n
      rw [selfFibrePowerLift_comp_toBase, Category.id_comp]
    · intro i
      change selfFibrePowerLift f _ n _ _ ≫ selfFibrePowerπ f n i =
        (𝟙 _) ≫ selfFibrePowerπ f n i
      rw [selfFibrePowerLift_π, Category.id_comp]
      rfl
  map_mul' σ τ := by
    apply Aut.ext
    change selfFibrePowerLift f _ n _ _ =
      selfFibrePowerLift f _ n _ _ ≫ selfFibrePowerLift f _ n _ _
    apply selfFibrePower_hom_ext f n
    · simp only [Category.assoc, selfFibrePowerLift_comp_toBase]
    · intro i
      simp only [Category.assoc, selfFibrePowerLift_π]
      rfl

/-- Permuting factors sends the `i`-th projection to the `σ.symm i`-th projection. -/
theorem selfFibrePowerPerm_π {U X : AlgebraicSpace S} (f : U ⟶ X) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (selfFibrePowerPerm f n σ).hom ≫ selfFibrePowerπ f n i =
      selfFibrePowerπ f n (σ.symm i) :=
  selfFibrePowerLift_π f _ n _ _ i

/-- The comparison morphism from the `n`-fold fibre product to `U ×_X U` determined by
the pair of projections `π_i` and `π_j`. -/
noncomputable def pairwiseComparison {U X : AlgebraicSpace S} (f : U ⟶ X) {n : ℕ}
    (i j : Fin n) : selfFibrePower f n ⟶ pullback f f :=
  pullback.lift (selfFibrePowerπ f n i) (selfFibrePowerπ f n j)
    ((selfFibrePowerπ_comp_toBase f n i).trans (selfFibrePowerπ_comp_toBase f n j).symm)

/-- The pairwise diagonal `Δ_{ij}` in the `n`-fold fibre product of `f`, as the pullback
of the relative diagonal along the comparison morphism of `π_i` and `π_j`. -/
noncomputable def pairwiseDiagonal {U X : AlgebraicSpace S} (f : U ⟶ X) {n : ℕ}
    (i j : Fin n) : AlgebraicSpace S :=
  pullback (pairwiseComparison f i j) (pullback.diagonal f)

/-- The inclusion of the pairwise diagonal `Δ_{ij}` into the `n`-fold fibre product. -/
noncomputable def pairwiseDiagonalι {U X : AlgebraicSpace S} (f : U ⟶ X) {n : ℕ}
    (i j : Fin n) : pairwiseDiagonal f i j ⟶ selfFibrePower f n :=
  pullback.fst (pairwiseComparison f i j) (pullback.diagonal f)

/-- The inclusion of a pairwise diagonal is the first projection of the pullback of the
relative diagonal. -/
theorem pairwiseDiagonalι_eq {U X : AlgebraicSpace S} (f : U ⟶ X) {n : ℕ} (i j : Fin n) :
    pairwiseDiagonalι f i j =
      pullback.fst (pairwiseComparison f i j) (pullback.diagonal f) :=
  rfl

/-- If `f` is separated, each pairwise diagonal inclusion is a closed immersion. -/
instance instIsClosedImmersion_pairwiseDiagonalι {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Separated f] {n : ℕ} (i j : Fin n) :
    IsClosedImmersion (pairwiseDiagonalι f i j) :=
  by
    exact MorphismProperty.pullback_fst _ _
      (inferInstance : IsClosedImmersion (pullback.diagonal f))

/-- If `f` is étale, the structure morphism of each self fibre power is étale. -/
instance instEtale_selfFibrePowerToBase {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    (n : ℕ) : Etale (selfFibrePowerToBase f n) :=
  by
    induction n with
    | zero => exact Etale.id
    | succ n ih =>
        letI := ih
        change Etale (pullback.fst (selfFibrePowerToBase f n) f ≫ selfFibrePowerToBase f n)
        infer_instance

end AlgebraicGeometry.AlgebraicSpace
