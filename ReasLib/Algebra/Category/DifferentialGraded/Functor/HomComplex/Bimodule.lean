module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Diagonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism

/-!
# Cross-Hom Differential Graded Bimodules

The enriched Hom complex from `K` to `L` carries commuting actions by the endomorphism
DG algebras of `L` and `K`, through postcomposition and precomposition respectively.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedCategory.HomComplex

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

private theorem cast_homComponent (K L : C) {i j : ℤ} (h : i = j)
    (e : (K ⟶[i] L) = (K ⟶[j] L))
    (f : K ⟶[i] L) : cast e f = castHom h f := by
  cases h
  rfl

private theorem endomorphism_d_apply (K : C) (i : ℤ) (a : K ⟶[i] K) :
    (endomorphismDGA K).d i a = D.d i a := by
  change ((homComplex K K).d i (i + 1)).hom a = _
  rw [homComplex_d]
  rfl

/-- Graded precomposition of an element of `homComplex K L` by an endomorphism of `K`. -/
def rightMulValue (K L : C) (p i : ℤ) (f : K ⟶[p] L) (a : K ⟶[i] K) :
    K ⟶[p + i] L :=
  castHom (add_comm i p) (D.comp f a)

/-- Graded precomposition as a bilinear right action of `endomorphismDGA K`. -/
def rightMul (K L : C) (p i : ℤ) :
    homComponent K L p →ₗ[R] homComponent K K i →ₗ[R] homComponent K L (p + i) where
  toFun f :=
    { toFun := rightMulValue K L p i f
      map_add' := by
        intro a b
        dsimp [rightMulValue]
        rw [D.comp_add_right, castHom_add]
      map_smul' := by
        intro r a
        dsimp [rightMulValue]
        rw [D.comp_smul_right, castHom_smul] }
  map_add' := by
    intro f g
    ext a
    dsimp [rightMulValue]
    rw [D.comp_add_left, castHom_add]
  map_smul' := by
    intro r f
    ext a
    dsimp [rightMulValue]
    rw [D.comp_smul_left, castHom_smul]

theorem rightMul_smul_one (K L : C) (r : R) (p : ℤ) (f : homComponent K L p) :
    rightMul K L p 0 f (r • (endomorphismDGA K).one) =
      cast (DifferentialGradedModule.zeroActionTarget p) (r • f) := by
  change castHom (add_comm 0 p) (D.comp f (r • D.id K)) = _
  rw [cast_homComponent K L (show p = p + 0 by omega)]
  rw [D.comp_smul_right, castHom_smul]
  have h := congrArg
    (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (show p = p + 0 by omega))
    (D.comp_id_hom f)
  simpa only [castHom_trans, castHom_smul] using
    congrArg (fun g ↦ r • g) h

/-- The enriched Hom complex `homComplex K L` as a right DG module over
`endomorphismDGA K`, with action by graded precomposition. -/
def rightModule (K L : C) :
    DifferentialGradedModule.{u, w} (endomorphismDGA K) where
  X := homComponent K L
  d := homDifferential K L
  smul := rightMul K L
  d_sq := by
    intro n f
    change D.d (n + 1) (D.d n f) = 0
    exact D.d_sq n f
  smul_one := by
    intro r p f
    exact rightMul_smul_one K L r p f
  smul_mul := by
    intro p i j f a b
    rw [cast_homComponent K L (add_assoc p i j)]
    change castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm (i + j) p)
        (D.comp f (castHom (β := fun n : ℤ ↦ K ⟶[n] K) (add_comm j i)
          (D.comp a b))) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_assoc p i j)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm j (p + i))
          (D.comp (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm i p)
            (D.comp f a)) b))
    simpa only [← comp_castHom_right,
      ← comp_castHom_left, castHom_trans] using
      congrArg (castHom (β := fun n : ℤ ↦ K ⟶[n] L)
        (show j + (i + p) = p + (i + j) by omega))
        (D.comp_assoc f a b)
  comm_d := by
    intro p i f a
    rw [cast_homComponent K L (show (p + 1) + i = p + i + 1 by omega),
      cast_homComponent K L (show p + (i + 1) = p + i + 1 by omega)]
    change D.d (p + i)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm i p) (D.comp f a)) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L)
        (show (p + 1) + i = p + i + 1 by omega)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm i (p + 1))
          (D.comp (D.d p f) a)) +
      (p.negOnePow : R) •
        castHom (β := fun n : ℤ ↦ K ⟶[n] L)
          (show p + (i + 1) = p + i + 1 by omega)
          (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm (i + 1) p)
            (D.comp f ((endomorphismDGA K).d i a)))
    rw [endomorphism_d_apply]
    simp only [d_castHom, D.d_comp,
      castHom_add, castHom_smul, castHom_trans]

/-- Forgetting the precomposition action recovers the enriched Hom complex. -/
theorem rightModule_toCochainComplex (K L : C) :
    (rightModule K L).toCochainComplex = homComplex K L := by
  let hX : (rightModule K L).toCochainComplex.X = (homComplex K L).X := by
    funext n
    rfl
  apply HomologicalComplex.ext hX
  intro i j hij
  change i + 1 = j at hij
  subst j
  dsimp [DifferentialGradedModule.toCochainComplex, hX]
  rfl

/-- The right action on `rightModule K L` is graded precomposition. -/
theorem rightModule_smul (K L : C) (p i : ℤ)
    (f : (rightModule K L).X p) (a : (endomorphismDGA K).X i) :
    (rightModule K L).smul p i f a = rightMulValue K L p i f a := rfl

/-- Graded postcomposition of an element of `homComplex K L` by an endomorphism of `L`. -/
def leftMulValue (K L : C) (i p : ℤ) (a : L ⟶[i] L) (f : K ⟶[p] L) :
    K ⟶[i + p] L :=
  castHom (add_comm p i) (D.comp a f)

/-- Graded postcomposition as a bilinear left action of `endomorphismDGA L`. -/
def leftMul (K L : C) (i p : ℤ) :
    homComponent L L i →ₗ[R] homComponent K L p →ₗ[R] homComponent K L (i + p) where
  toFun a :=
    { toFun := leftMulValue K L i p a
      map_add' := by
        intro f g
        dsimp [leftMulValue]
        rw [D.comp_add_right, castHom_add]
      map_smul' := by
        intro r f
        dsimp [leftMulValue]
        rw [D.comp_smul_right, castHom_smul] }
  map_add' := by
    intro a b
    ext f
    dsimp [leftMulValue]
    rw [D.comp_add_left, castHom_add]
  map_smul' := by
    intro r a
    ext f
    dsimp [leftMulValue]
    rw [D.comp_smul_left, castHom_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The compatible left action of `endomorphismDGA L` on `rightModule K L`, given by
graded postcomposition. -/
def leftAction (K L : C) :
    DifferentialGradedBimodule.LeftAction (endomorphismDGA L) (rightModule K L) where
  leftMul := leftMul K L
  left_assoc := by
    intro i j p a b f
    erw [cast_homComponent K L (add_assoc i j p).symm]
    change castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p (i + j))
        (D.comp (castHom (β := fun n : ℤ ↦ L ⟶[n] L) (add_comm j i)
          (D.comp a b)) f) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_assoc i j p).symm
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm (j + p) i)
          (D.comp a (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p j)
            (D.comp b f))))
    simpa only [← comp_castHom_left,
      ← comp_castHom_right, castHom_trans] using
      (congrArg (castHom (β := fun n : ℤ ↦ K ⟶[n] L)
        (show p + (j + i) = (i + j) + p by omega))
        (D.comp_assoc a b f)).symm
  one_left := by
    intro p f
    erw [cast_homComponent K L (zero_add p).symm]
    change castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p 0)
        (D.comp (D.id L) f) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L) (zero_add p).symm f
    simpa only [castHom_trans] using
      congrArg (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (zero_add p).symm)
        (D.id_comp_hom f)
  comm_right := by
    intro i p j a f b
    erw [cast_homComponent K L (add_assoc i p j)]
    change castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_assoc i p j)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm j (i + p))
          (D.comp (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p i)
            (D.comp a f)) b)) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm (p + j) i)
        (D.comp a (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm j p)
          (D.comp f b)))
    simpa only [← comp_castHom_left,
      ← comp_castHom_right, castHom_trans] using
      (congrArg (castHom (β := fun n : ℤ ↦ K ⟶[n] L)
        (show j + (p + i) = i + (p + j) by omega))
        (D.comp_assoc a f b)).symm
  d_leftMul := by
    intro i p a f
    erw [cast_homComponent K L (CochainDGAlgebra.leftLeibnizIndex i p),
      cast_homComponent K L (CochainDGAlgebra.rightLeibnizIndex i p)]
    change D.d (i + p)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p i) (D.comp a f)) =
      castHom (β := fun n : ℤ ↦ K ⟶[n] L) (CochainDGAlgebra.leftLeibnizIndex i p)
        (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm p (i + 1))
          (D.comp ((endomorphismDGA L).d i a) f)) +
      (i.negOnePow : R) •
        castHom (β := fun n : ℤ ↦ K ⟶[n] L) (CochainDGAlgebra.rightLeibnizIndex i p)
          (castHom (β := fun n : ℤ ↦ K ⟶[n] L) (add_comm (p + 1) i)
            (D.comp a (D.d p f)))
    rw [endomorphism_d_apply]
    simp only [d_castHom, D.d_comp,
      castHom_add, castHom_smul, castHom_trans]

/-- The cross-Hom complex from `K` to `L`, as a DG bimodule with left
`endomorphismDGA L`-action and right `endomorphismDGA K`-action. -/
def bimodule (K L : C) :
    DifferentialGradedBimodule.{u, w, w, w} (endomorphismDGA L) (endomorphismDGA K) :=
  (leftAction K L).toBimodule

/-- Degree `n` of the cross-Hom bimodule is the degree-`n` homogeneous morphism module
from `K` to `L`. -/
theorem bimodule_X (K L : C) (n : ℤ) :
    (bimodule K L).X n = homComponent K L n := rfl

/-- The left action on the cross-Hom bimodule is graded postcomposition. -/
theorem bimodule_leftMul (K L : C) (i p : ℤ)
    (a : (endomorphismDGA L).X i) (f : (bimodule K L).X p) :
    (bimodule K L).leftMul i p a f = leftMulValue K L i p a f := by
  have hh : ∀ {M N : LeftDifferentialGradedModule.{u, w} (endomorphismDGA L)},
      M = N → HEq M.smul N.smul := by
    intro M N h
    cases h
    rfl
  have h := eq_of_heq (hh
    (M := (leftAction K L).toBimodule.toLeftModule)
    (N := (leftAction K L).toLeftModule)
    ((leftAction K L).toBimodule_toLeftModule))
  exact congrArg (fun m ↦ m i p a f) h

/-- The right action on the cross-Hom bimodule is graded precomposition. -/
theorem bimodule_rightMul (K L : C) (p i : ℤ)
    (f : (bimodule K L).X p) (a : (endomorphismDGA K).X i) :
    (bimodule K L).rightMul p i f a = rightMulValue K L p i f a := by
  have hh : ∀ {M N : DifferentialGradedModule.{u, w} (endomorphismDGA K)},
      M = N → HEq M.smul N.smul := by
    intro M N h
    cases h
    rfl
  have h := eq_of_heq (hh
    (M := (leftAction K L).toBimodule.toRightModule) (N := rightModule K L)
    ((leftAction K L).toBimodule_toRightModule))
  exact congrArg (fun m ↦ m p i f a) h

/-- The self-Hom bimodule agrees with the diagonal bimodule of the endomorphism DGA. -/
theorem bimodule_self (K : C) :
    bimodule K K = DifferentialGradedBimodule.diagonal (endomorphismDGA K) := by
  have pack : ∀ {M N : DifferentialGradedModule.{u, w} (endomorphismDGA K)}
      (rho : DifferentialGradedBimodule.LeftAction (endomorphismDGA K) M)
      (sigma : DifferentialGradedBimodule.LeftAction (endomorphismDGA K) N),
      M.X = N.X → HEq M.d N.d → HEq M.smul N.smul →
        HEq rho.leftMul sigma.leftMul → rho.toBimodule = sigma.toBimodule := by
    intro M N rho sigma hX hd hs hl
    cases M
    cases N
    cases hX
    cases (eq_of_heq hd)
    cases (eq_of_heq hs)
    have h : rho = sigma := by
      cases rho
      cases sigma
      cases (eq_of_heq hl)
      rfl
    cases h
    rfl
  apply pack (leftAction K K)
    (DifferentialGradedBimodule.ChangeOfRings.extensionAction
      (CochainDGAlgebra.Hom.id (endomorphismDGA K))) rfl
  · apply heq_of_eq
    funext n
    apply LinearMap.ext
    intro a
    exact (endomorphism_d_apply K n a).symm
  · rfl
  · rfl

end DifferentialGradedCategory.HomComplex
