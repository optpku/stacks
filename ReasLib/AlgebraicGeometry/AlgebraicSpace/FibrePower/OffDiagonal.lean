module

public import Mathlib.Algebra.Group.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FibrePower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.FiniteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.ComplementLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Openness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-! # Off-diagonal fibre products and their permutation actions -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The open complement of the pairwise diagonal `Δ_{ij}` inside the `n`-fold fibre
product of `f`. -/
noncomputable def pairwiseDiagonalComplement {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] {n : ℕ} (i j : Fin n) : OpenSubspace (selfFibrePower f n) :=
  closedImmersionComplementSubspace (pairwiseDiagonalι f i j)

/-- Pairwise diagonal complements, reindexed by strictly ordered pairs `j < i`. -/
noncomputable def pairwiseDiagonalComplementFamily {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Separated f] (n : ℕ) (i : Fin n) (j : Fin i.val) :
    OpenSubspace (selfFibrePower f n) :=
  pairwiseDiagonalComplement f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i

/-- The open subspace of the `n`-fold fibre product of `f` obtained by deleting all
pairwise diagonals. -/
noncomputable def offDiagonalSubspace {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) : OpenSubspace (selfFibrePower f n) :=
  OpenSubspace.infFamily n (pairwiseDiagonalComplementFamily f n)

/-- The algebraic space `W` obtained from the `n`-fold fibre product of `f` by deleting
all pairwise diagonals. -/
noncomputable def offDiagonal {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f] (n : ℕ) :
    AlgebraicSpace S :=
  (offDiagonalSubspace f n).X

/-- The open inclusion of the off-diagonal locus into the `n`-fold fibre product. -/
noncomputable def offDiagonalι {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f] (n : ℕ) :
    offDiagonal f n ⟶ selfFibrePower f n :=
  (offDiagonalSubspace f n).ι

/-- The structure morphism `W ⟶ X` of the off-diagonal locus. -/
noncomputable def offDiagonalToBase {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) : offDiagonal f n ⟶ X :=
  offDiagonalι f n ≫ selfFibrePowerToBase f n

/-- The off-diagonal inclusion is the inclusion of the folded open subspace. -/
theorem offDiagonalι_eq {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f] (n : ℕ) :
    offDiagonalι f n = (offDiagonalSubspace f n).ι :=
  rfl

/-- The structure morphism of the off-diagonal locus is the composite of the open
inclusion with the fibre-power structure morphism. -/
theorem offDiagonalToBase_eq {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f] (n : ℕ) :
    offDiagonalToBase f n = offDiagonalι f n ≫ selfFibrePowerToBase f n :=
  rfl

/-- The off-diagonal inclusion is an open immersion. -/
instance instIsOpenImmersion_offDiagonalι {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) : IsOpenImmersion (offDiagonalι f n) :=
  (offDiagonalSubspace f n).isOpenImmersion

/-- If `f` is étale and separated, the structure morphism of the off-diagonal locus is
étale. -/
instance instEtale_offDiagonalToBase {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    [Separated f] (n : ℕ) : Etale (offDiagonalToBase f n) := by
  letI : Etale (offDiagonalι f n) := Etale.ofIsOpenImmersion
  exact Etale.etale_comp (offDiagonalι f n) (selfFibrePowerToBase f n)

/-- The off-diagonal inclusion is étale. -/
instance instEtale_offDiagonalι {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) : Etale (offDiagonalι f n) :=
  Etale.ofIsOpenImmersion

/-- If `f` is étale and separated, the off-diagonal inclusion is a closed immersion. -/
public instance instIsClosedImmersion_offDiagonalι {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Separated f] (n : ℕ) : IsClosedImmersion (offDiagonalι f n) :=
  by
    have complement_closed (i : Fin n) (j : Fin i.val) :
        IsClosedImmersion
          (pairwiseDiagonalComplement f
            ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i).ι := by
      let d := pairwiseDiagonalι f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i
      letI : Unramified f := inferInstance
      letI : IsOpenImmersion (pullback.diagonal f) := inferInstance
      letI : IsOpenImmersion d := by
        dsimp [d, pairwiseDiagonalι]
        exact MorphismProperty.pullback_fst _ _
          (inferInstance : IsOpenImmersion (pullback.diagonal f))
      letI : Etale d := Etale.ofIsOpenImmersion
      apply IsImmersion.of_isClosed_range_points
        (closedImmersionComplementι d)
      change IsClosed (pointsImage (closedImmersionComplementι d))
      rw [closedImmersionComplement_range d]
      exact (Etale.isOpenMap d).isOpen_range.isClosed_compl
    have inf_closed {F : AlgebraicSpace S} (U V : OpenSubspace F)
        [IsClosedImmersion U.ι] [IsClosedImmersion V.ι] :
        IsClosedImmersion (U.inf V).ι := by
      rw [OpenSubspace.inf_ι_fst]
      change IsClosedImmersion (pullback.fst U.ι V.ι ≫ U.ι)
      letI : IsClosedImmersion (pullback.fst U.ι V.ι) :=
        MorphismProperty.pullback_fst _ _ (inferInstance : IsClosedImmersion V.ι)
      infer_instance
    have infLast_closed {F : AlgebraicSpace S} :
        ∀ (m : ℕ) (V : Fin m → OpenSubspace F) (acc : OpenSubspace F),
          IsClosedImmersion acc.ι → (∀ j, IsClosedImmersion (V j).ι) →
            IsClosedImmersion (OpenSubspace.infLast m V acc).ι := by
      intro m
      induction m with
      | zero =>
          intro V acc hacc hV
          simpa [OpenSubspace.infLast] using hacc
      | succ m ihm =>
          intro V acc hacc hV
          change IsClosedImmersion
            ((OpenSubspace.infLast m (fun j => V j.castSucc) acc).inf
              (V (Fin.last m))).ι
          letI : IsClosedImmersion
              (OpenSubspace.infLast m (fun j => V j.castSucc) acc).ι :=
            ihm (fun j => V j.castSucc) acc hacc (fun j => hV j.castSucc)
          letI : IsClosedImmersion (V (Fin.last m)).ι := hV (Fin.last m)
          apply inf_closed
    have infFamily_closed {F : AlgebraicSpace S} :
        ∀ (m : ℕ)
          (V : (i : Fin m) → (j : Fin i.val) → OpenSubspace F),
          (∀ i j, IsClosedImmersion (V i j).ι) →
          IsClosedImmersion (OpenSubspace.infFamily m V).ι := by
      intro m
      induction m with
      | zero =>
          intro V hV
          change IsClosedImmersion (𝟙 F)
          infer_instance
      | succ m ihm =>
          intro V hV
          change IsClosedImmersion
            (OpenSubspace.infLast m (fun j => V (Fin.last m) j)
              (OpenSubspace.infFamily m (fun i j => V i.castSucc j))).ι
          apply infLast_closed
          · exact ihm (fun i j => V i.castSucc j) (fun i j => hV i.castSucc j)
          · intro j
            exact hV (Fin.last m) j
    apply infFamily_closed n (pairwiseDiagonalComplementFamily f n)
    intro i j
    exact complement_closed i j

/-- A map into the `n`-fold fibre product misses every pairwise diagonal. -/
def missesPairwiseDiagonals {T U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    {n : ℕ} (h : T ⟶ selfFibrePower f n) : Prop :=
  ∀ (i : Fin n) (j : Fin i.val) (V : (Over S)ᵒᵖ) (t : T.functorOfPoints.obj V),
    missesClosedImage (pairwiseDiagonalι f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i)
      (h.app V t)

/-- Missing pairwise diagonals is the pointwise missing-closed-image condition on every
strictly ordered pair. -/
theorem missesPairwiseDiagonals_iff {T U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] {n : ℕ} (h : T ⟶ selfFibrePower f n) :
    missesPairwiseDiagonals f h ↔
      ∀ (i : Fin n) (j : Fin i.val) (V : (Over S)ᵒᵖ) (t : T.functorOfPoints.obj V),
        missesClosedImage (pairwiseDiagonalι f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i)
          (h.app V t) :=
  Iff.rfl

/-- A map into the `n`-fold fibre product that misses every pairwise diagonal lifts to
the off-diagonal locus. -/
noncomputable def offDiagonalLift {T U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) (h : T ⟶ selfFibrePower f n) (h_miss : missesPairwiseDiagonals f h) :
    T ⟶ offDiagonal f n :=
  OpenSubspace.infFamilyLift n (pairwiseDiagonalComplementFamily f n) h (fun i j =>
    closedImmersionComplementLift
      (pairwiseDiagonalι f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i) h fun V t =>
      h_miss i j V t)
    (fun i j => closedImmersionComplementLift_comp
      (pairwiseDiagonalι f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ i) h
      (fun V t => h_miss i j V t))

/-- The lift to the off-diagonal locus composes to the original map into the fibre
product. -/
theorem offDiagonalLift_comp {T U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) (h : T ⟶ selfFibrePower f n) (h_miss : missesPairwiseDiagonals f h) :
    offDiagonalLift f n h h_miss ≫ offDiagonalι f n = h := by
  exact OpenSubspace.infFamilyLift_comp n (pairwiseDiagonalComplementFamily f n) h _ _

/-- Permuting the factors of the fibre product preserves the off-diagonal locus. -/
theorem offDiagonalPerm_missesPairwiseDiagonals {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    missesPairwiseDiagonals f (offDiagonalι f n ≫ (selfFibrePowerPerm f n σ).hom) :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The permutation automorphism of the off-diagonal locus induced by permuting the
factors of the ambient fibre product. The inverse is the same mediating morphism at
`σ⁻¹`. -/
noncomputable def offDiagonalPerm {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) : Equiv.Perm (Fin n) →* Aut (offDiagonal f n) where
  toFun σ :=
    { hom :=
        offDiagonalLift f n (offDiagonalι f n ≫ (selfFibrePowerPerm f n σ).hom)
          (offDiagonalPerm_missesPairwiseDiagonals f n σ)
      inv :=
        offDiagonalLift f n (offDiagonalι f n ≫ (selfFibrePowerPerm f n σ⁻¹).hom)
          (offDiagonalPerm_missesPairwiseDiagonals f n σ⁻¹)
      hom_inv_id := by
        apply (cancel_mono (offDiagonalι f n)).1
        simp only [Category.assoc, offDiagonalLift_comp, Category.id_comp]
        rw [← Category.assoc, offDiagonalLift_comp, Category.assoc, map_inv]
        change offDiagonalι f n ≫
          ((selfFibrePowerPerm f n σ).hom ≫ (selfFibrePowerPerm f n σ).inv) = _
        exact (congrArg (fun k => offDiagonalι f n ≫ k)
          (selfFibrePowerPerm f n σ).hom_inv_id).trans (Category.comp_id _)
      inv_hom_id := by
        apply (cancel_mono (offDiagonalι f n)).1
        simp only [Category.assoc, offDiagonalLift_comp, Category.id_comp]
        rw [← Category.assoc, offDiagonalLift_comp, Category.assoc, map_inv]
        change offDiagonalι f n ≫
          ((selfFibrePowerPerm f n σ).inv ≫ (selfFibrePowerPerm f n σ).hom) = _
        exact (congrArg (fun k => offDiagonalι f n ≫ k)
          (selfFibrePowerPerm f n σ).inv_hom_id).trans (Category.comp_id _) }
  map_one' := by
    apply Aut.ext
    apply (cancel_mono (offDiagonalι f n)).1
    simp only [offDiagonalLift_comp, map_one]
    change offDiagonalι f n ≫ 𝟙 _ = 𝟙 _ ≫ offDiagonalι f n
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_mul' σ τ := by
    apply Aut.ext
    apply (cancel_mono (offDiagonalι f n)).1
    change offDiagonalLift f n _ _ ≫ offDiagonalι f n =
      (offDiagonalLift f n _ _ ≫ offDiagonalLift f n _ _) ≫ offDiagonalι f n
    simp only [Category.assoc, offDiagonalLift_comp]
    rw [← Category.assoc, offDiagonalLift_comp, Category.assoc, map_mul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The permutation action on the off-diagonal locus lies over `X`. -/
theorem offDiagonalPerm_comp_toBase {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (offDiagonalPerm f n σ).hom ≫ offDiagonalToBase f n = offDiagonalToBase f n := by
  change offDiagonalLift f n _ _ ≫
    (offDiagonalι f n ≫ selfFibrePowerToBase f n) = _
  rw [← Category.assoc, offDiagonalLift_comp, Category.assoc]
  congr 1
  exact selfFibrePowerLift_comp_toBase f (selfFibrePowerToBase f n) n _ _

/-- The off-diagonal permutation action, with `S_n` lifted to the universe of `S`. -/
noncomputable def offDiagonalPermLift {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) :
    ULift.{u} (Equiv.Perm (Fin n)) →* Aut (offDiagonal f n) :=
  (offDiagonalPerm f n).comp
    (MulEquiv.ulift (α := Equiv.Perm (Fin n))).toMonoidHom

/-- `offDiagonalPermLift` evaluates as `offDiagonalPerm` on the underlying permutation. -/
theorem offDiagonalPermLift_apply {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) (σ : ULift.{u} (Equiv.Perm (Fin n))) :
    offDiagonalPermLift f n σ = offDiagonalPerm f n σ.down :=
  rfl

/-- Automorphisms coming from the permutation action on the off-diagonal locus are
étale. -/
instance instEtale_offDiagonalPerm {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Etale ((offDiagonalPerm f n σ).hom) :=
  Etale.of_isIso _

set_option backward.isDefEq.respectTransparency false in
/-- The one-fold off-diagonal fibre product is isomorphic to its domain. -/
noncomputable def offDiagonal_one {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f] :
    offDiagonal f 1 ≅ U where
  hom := offDiagonalι f 1 ≫ pullback.snd (selfFibrePowerToBase f 0) f
  inv := offDiagonalLift f 1 (pullback.lift f (𝟙 U) (by
    change f ≫ 𝟙 X = 𝟙 U ≫ f
    simp only [Category.comp_id, Category.id_comp])) (by
      intro i j
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact Fin.elim0 j)
  hom_inv_id := by
    apply (cancel_mono (offDiagonalι f 1)).1
    simp only [Category.assoc, offDiagonalLift_comp, Category.id_comp]
    change offDiagonalι f 1 ≫
      pullback.snd (𝟙 X) f ≫
        pullback.lift (f := 𝟙 X) (g := f) f (𝟙 U) _ = offDiagonalι f 1
    apply pullback.hom_ext (f := 𝟙 X) (g := f)
    · simp only [Category.assoc, pullback.lift_fst]
      simpa only [Category.comp_id, Category.assoc] using
        congrArg (fun k => offDiagonalι f 1 ≫ k)
          (pullback.condition (f := 𝟙 X) (g := f)).symm
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  inv_hom_id := by
    rw [← Category.assoc, offDiagonalLift_comp]
    exact pullback.lift_snd _ _ _

/-- The permutation action on the off-diagonal fibre product of a surjective étale
separated morphism is free. -/
instance instIsFree_offDiagonalPerm {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    [Surjective f] [Separated f] (p : ℕ) :
    IsFree (offDiagonalPermLift f (p + 1)) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace
